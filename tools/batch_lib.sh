#!/usr/bin/env bash
# Shared by the batch job's two inputs: [batch] pull requests (tools/batch_pr.sh) and submissions received by the site
# (tools/site_batch.sh). Sourced, never run. The functions read the caller's globals at call time: WS (the checkout of
# main), REPO, BC (work dir), G (git -C "$WS"), BATCH_PUSH_GAP/BATCH_PUSH_STAMP (landing gap).

# Every open batch's files, for the filing order between batches: "<path> <number> <author> <opened>" lines in $2, from the
# queue file $1 ("<number> <author> <opened>" lines). Time-boxed (BATCH_MAP_SECONDS, 240): which heads exist comes from
# one ls-remote, only heads not already in this checkout (from earlier passes) are fetched, in chunks, until the budget is
# spent. Batches that cannot land are listed in $2.nohead: no head on GitHub, or a head that shares no history with
# main (an orphan commit: tools/batch_pr.sh never lands it); batches with a head that could not be read in time (not
# fetched, a git timeout or error) in $2.missing; the map covers the others. $2.partial exists when the time budget or a
# failed fetch left heads unfetched (the map is partial this pass, not just one batch unreadable). Returns 1 only when
# nothing could be read; then the batches go ahead without this check (logged), as they do for the batches not covered.
# Each head's file list is kept in $WS/.git/oma-open-map/<sha> once read (a head's own files do not change with main:
# a new push is a new sha), so a later pass, or the site's lane on the same runner, reads only the heads it has not seen;
# reading the heads not yet kept has its own budget (BATCH_MAP_DIFF_SECONDS, 600) after the fetches. BATCH_MAP_KEEP
# (batch-pr.yml: /mnt/oma/open-map) puts that store outside the checkout, where the workflow restores it at the job's
# start and saves it at its end (actions/cache), so a new job starts with the file lists every earlier job read (the
# shared open-batch map) instead of reading ~4,000 heads again: a head whose entry is still right (_open_map_valid:
# whole, and main has not taken any of its commits since) is not fetched at all. The store is a cache only: an entry
# that is missing, damaged or out of date is read again from the head, as before. A head whose files
# cannot be read (a git timeout or error) is "not read" ($2.missing), never a failure of the whole map.
# Order: the batches whose description lists no files ($1.paths, from list_open_batches) are fetched and read first:
# while unread, such a batch holds every later site receipt (tools/site_batch.sh), one that lists its files only those.
# $3 (optional, the site's claim): a file of paths ("<path>" lines) the caller needs: a batch whose description lists
# one of them is read first too, with those that list none (the only batches that can hold the caller's files while
# unread), so a claim's own batches are not left unread behind ~4,000 others when the budget runs out. The others
# follow, in their listed order, as before; without $3, the order is as before.
build_open_paths() {
  local queue=$1 out=$2 nums=() refs=() n a c mb sha ref chunk=() deadline left rc kept files diff_deadline i t step order
  local -A unread=()
  [[ -r $queue ]] || { echo "open batches map: the list $queue cannot be read" >&2; return 1; }
  : > "$out" && : > "$out.missing" && : > "$out.nohead" && rm -f "$out.partial" ||
    { echo "open batches map: cannot write $out" >&2; return 1; }
  while read -r n a c; do [[ $n =~ ^[1-9][0-9]*$ ]] && { nums+=("$n"); refs+=("refs/pull/$n/head"); }; done < "$queue"
  (( ${#nums[@]} )) || return 0
  # the heads, in parts of BATCH_MAP_LS_CHUNK refs, each tried twice: one ls-remote of ~3,000 refs can pass 2 minutes
  # under load, and it voided the whole map (3 Dec). A part still not read leaves its batches "not read" (missing,
  # the map partial); the rest of the map stands.
  step=${BATCH_MAP_LS_CHUNK:-400}; [[ $step =~ ^[1-9][0-9]*$ ]] || step=400
  : > "$out.heads" || return 1
  for (( i = 0; i < ${#refs[@]}; i += step )); do
    for t in 1 2; do
      timeout "${BATCH_MAP_LS_SECONDS:-120}" git -C "$WS" ls-remote origin "${refs[@]:i:step}" > "$out.heads.part" && break
      rm -f "$out.heads.part"; (( t < 2 )) && sleep "${BATCH_MAP_RETRY_SLEEP:-10}"
    done
    if [[ -f $out.heads.part ]]; then cat "$out.heads.part" >> "$out.heads" || return 1; rm -f "$out.heads.part"
    else
      echo "open batches map: the heads of $(( ${#refs[@]} - i < step ? ${#refs[@]} - i : step )) batches could not be listed (2 tries): not read this pass" >&2
      for n in "${nums[@]:i:step}"; do unread[$n]=1; done; : > "$out.partial"
    fi
  done
  # main, tried 3 times (one slow answer from GitHub must not void the whole map), fetched after the heads: a head
  # pushed onto a newer main while they were listed then has its merge-base on the main read here
  for t in 1 2 3; do
    timeout "${BATCH_MAP_MAIN_SECONDS:-120}" git -C "$WS" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" && break
    (( t < 3 )) || { echo "open batches map: main could not be fetched (3 tries)" >&2; return 1; }
    sleep "${BATCH_MAP_RETRY_SLEEP:-10}"
  done
  kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map}; mkdir -p "$kept" || { echo "open batches map: cannot create $kept" >&2; return 1; }
  # the commit graph makes the checks and each merge-base below quick on this long history (written once, then kept up
  # to date)
  git -C "$WS" config fetch.writeCommitGraph true
  [[ -f $WS/.git/objects/info/commit-graph || -d $WS/.git/objects/info/commit-graphs ]] ||
    timeout 300 git -C "$WS" commit-graph write --reachable --split 2>/dev/null || true
  # the kept entries of the listed heads that are still right (_open_map_valid), and the heads listed when the list is
  # complete (prune_open_map keeps only those)
  local -A good=()
  local checked=""
  while IFS= read -r sha; do
    if [[ $sha =~ ^[0-9a-f]{40}$ ]]; then good[$sha]=1; elif [[ $sha == ok ]]; then checked=1; fi
  done < <(_open_map_valid "$kept" "$out.heads")
  if [[ -n $checked ]]; then   # (an entry of a listed head that is not right goes now: read again below, written anew)
    while IFS= read -r sha; do
      if [[ -z ${good[$sha]:-} && -e $kept/$sha ]]; then rm -f -- "$kept/$sha"; fi
    done < <(awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u)
  else good=(); echo "open batches map: the kept file lists could not be checked: none used this pass" >&2; fi
  (( ${#unread[@]} )) || { awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$out.heads" | sort -u > "$kept/.live.tmp" && mv -f "$kept/.live.tmp" "$kept/.live"; } 2>/dev/null || true
  deadline=$(( $(date +%s) + ${BATCH_MAP_SECONDS:-240} ))
  order=$queue
  if [[ -s $queue.paths ]]; then   # the batches that list no files (or a file in $3) first, each group in its listed order
    # (the batches read later: those that list files, none of them one the caller needs)
    awk -F'\t' 'FILENAME == ARGV[1] { if (NF) need[$0] = 1; next } { t[$1] = 1; if ($2 in need) first[$1] = 1 }
      END { for (n in t) if (!(n in first)) print n }' "${3:-/dev/null}" "$queue.paths" > "$out.later" || return 1
    awk -F'\t' 'FILENAME == ARGV[1] { t[$1] = 1; next }
      { n = $2; sub(/^refs\/pull\//, "", n); sub(/\/head$/, "", n); print ((n in t) ? 1 : 0) "\t" FNR "\t" $0 }' \
      "$out.later" "$out.heads" | sort -t$'\t' -k1,1n -k2,2n | cut -f3- > "$out.heads.t" && mv -f "$out.heads.t" "$out.heads" || return 1
    awk 'FILENAME == ARGV[1] { split($0, f, "\t"); t[f[1]] = 1; next } { print (($1 in t) ? 1 : 0) "\t" FNR "\t" $0 }' \
      "$out.later" "$queue" | sort -t$'\t' -k1,1n -k2,2n | cut -f3- > "$out.order" || return 1
    order=$out.order
  fi
  # Local checks only from here: in this partial clone a missing object is otherwise fetched on demand, one at a time.
  local GIT_NO_LAZY_FETCH=1; export GIT_NO_LAZY_FETCH
  # fetch what this checkout does not have yet, 50 heads at a time, while the budget lasts (a head whose files are kept
  # needs no fetch: its entry is read below)
  while read -r sha ref; do
    n=${ref#refs/pull/}; n=${n%/head}
    [[ -n ${good[$sha]:-} ]] && continue
    # GIT_NO_LAZY_FETCH: $WS is a partial clone, where a missing object makes git fetch it from origin one by one, with
    # no time limit (37 silent minutes on 1 Dec, ~950 heads); a head not here is fetched below, in chunks, under the budget
    if GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$sha^{commit}" 2>/dev/null; then git -C "$WS" update-ref "refs/batch/open/$n" "$sha"; continue; fi
    chunk+=("+$ref:refs/batch/open/$n")
    if (( ${#chunk[@]} >= 50 )); then
      left=$(( deadline - $(date +%s) )); (( left > 10 )) || { : > "$out.partial"; break; }
      timeout "$left" git -C "$WS" fetch -q --no-tags origin "${chunk[@]}" 2>/dev/null || : > "$out.partial"
      chunk=()
    fi
  done < "$out.heads"
  left=$(( deadline - $(date +%s) ))
  if (( ${#chunk[@]} )); then
    if (( left > 10 )); then timeout "$left" git -C "$WS" fetch -q --no-tags origin "${chunk[@]}" 2>/dev/null || : > "$out.partial"
    else : > "$out.partial"; fi
  fi
  local used=0 fresh=0
  diff_deadline=$(( $(date +%s) + ${BATCH_MAP_DIFF_SECONDS:-600} ))
  while read -r n a c; do
    [[ $n =~ ^[1-9][0-9]*$ ]] || continue
    if [[ -n ${unread[$n]:-} ]]; then echo "$n" >> "$out.missing"; continue; fi   # its head could not be listed
    sha=$(awk -v r="refs/pull/$n/head" '$2 == r { print $1; exit }' "$out.heads")
    if [[ -z $sha ]]; then echo "$n" >> "$out.nohead"; continue; fi   # no head on GitHub: it cannot land
    if [[ -n ${good[$sha]:-} ]]; then   # read before (this job or an earlier one) and still right: its files, as then
      awk -v n="$n" -v a="$a" -v c="${c:-}" 'FNR > 2 && $0 != "oma-open-map end" { print $0 "\t" n "\t" a "\t" c }' "$kept/$sha" >> "$out" || return 1
      used=$(( used + 1 )); continue
    fi
    if (( $(date +%s) > diff_deadline )); then echo "$n" >> "$out.missing"; : > "$out.partial"; continue; fi   # out of time: not covered
    if ! GIT_NO_LAZY_FETCH=1 git -C "$WS" cat-file -e "$sha^{commit}" 2>/dev/null; then echo "$n" >> "$out.missing"; continue; fi
    # (merge-base exits 1 when the head shares no history with main: such a batch can never land, so it holds nothing;
    # a timeout or another error is "not read")
    mb=$(GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" merge-base refs/batch/main "$sha"); rc=$?
    # (exit 1 means unrelated histories only in a full clone: in a shallow one the shared history may simply be cut
    # off, so it is "not read", never "cannot land")
    if (( rc == 1 )) && [[ $(git -C "$WS" rev-parse --is-shallow-repository 2>/dev/null) == false ]]; then echo "$n" >> "$out.nohead"; continue; fi
    if (( rc != 0 )); then echo "$n" >> "$out.missing"; continue; fi
    # (a diff that fails or times out: this batch is not read, as above; the rest of the map stands)
    files=$(GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" diff --name-only --no-renames "$mb" "$sha") || { echo "$n" >> "$out.missing"; continue; }
    # kept (_open_map_entry): with the merge-base and the head's root commits, so a later read can tell whether main has
    # taken any of the head's commits since (the list would then be wrong)
    _open_map_entry "$kept" "$sha" "$mb" "$files" && fresh=$(( fresh + 1 ))
    [[ -z $files ]] || awk -v n="$n" -v a="$a" -v c="${c:-}" 'NF { print $0 "\t" n "\t" a "\t" c }' <<< "$files" >> "$out" || return 1
  done < "$order"
  echo "open batches map: $used heads from the kept file lists, $fresh read now" >&2
  [[ -s $out.missing ]] && echo "open batches with a head not in the map this pass (not fetched in time): $(wc -l < "$out.missing")" >&2
  [[ -s $out.nohead ]] && echo "open batches with no head on GitHub, or a head sharing no history with main (cannot land, not mapped): $(wc -l < "$out.nohead")" >&2
  unset GIT_NO_LAZY_FETCH
  return 0
}

# The kept file lists (BATCH_MAP_KEEP, the shared open-batch map): "<kept>/<head sha>" files of the form
#   oma-open-map 3 <merge-base> <R> <P>
#   roots <sha> ...             (R shas: the head's root commits, those of <merge-base>..<head> none of whose parents
#                                is in that range: every commit of the head descends from one, so main has taken one
#                                of the head's commits only if it has taken one of these)
#   <path>                      (P lines: the files the head changes against the merge-base, git diff --name-only)
#   oma-open-map end
# Written to a temporary file and renamed. The counts make a cut-off or damaged entry show (_open_map_valid). Bounded
# (BATCH_MAP_KEEP_MAX_PATHS, 1 MB, 1,000 roots), so no one batch can make the map too big to save.
_open_map_entry() {  # $1 kept dir, $2 head, $3 merge-base, $4 files (lines)
  local roots np nr t
  [[ $2 =~ ^[0-9a-f]{40}$ && $3 =~ ^[0-9a-f]{40}$ ]] || return 1
  roots=$(set -o pipefail; GIT_NO_LAZY_FETCH=1 timeout 60 git -C "$WS" rev-list --parents "$3..$2" |
    awk '{ c[$1] = 1; line[NR] = $0 } END { for (i = 1; i <= NR; i++) { n = split(line[i], f, " "); r = 1; for (j = 2; j <= n; j++) if (f[j] in c) r = 0; if (r) print f[1] } }') || return 1
  nr=$(grep -c . <<< "$roots"); np=$(grep -c . <<< "$4")
  (( nr > 0 || np == 0 )) || return 1   # (no commit of its own: the head is on main, and changes nothing)
  # (a head beyond BATCH_MAP_KEEP_MAX_PATHS paths (20,000), 1 MB of paths or 1,000 roots is not kept: read each time)
  (( np <= ${BATCH_MAP_KEEP_MAX_PATHS:-20000} && nr <= 1000 && ${#4} <= 1000000 )) || return 1
  t=$(mktemp "$1/.entry.XXXXXX" 2>/dev/null) || return 1
  { printf 'oma-open-map 3 %s %s %s\nroots%s\n' "$3" "$nr" "$np" "$( [[ -z $roots ]] || printf ' %s' $roots)"
    [[ -z $4 ]] || printf '%s\n' "$4"
    printf 'oma-open-map end\n'; } > "$t" && mv -f "$t" "$1/$2" || { rm -f "$t"; return 1; }
}
# The heads of $2 ("<sha> <ref>" lines) whose entry in $1 can be used, one sha a line: the entry is whole (its header,
# its counts of roots and paths, its last line) and main as fetched (refs/batch/main) has its merge-base but none of
# the head's root commits (then main has none of the head's commits: the list is the one git diff would give now).
# Any other entry is read again from the head. Batched: one awk over all entries, one git cat-file, one update-ref, one
# for-each-ref --merged, each with a time limit; if any step fails, no entry is used (all are read from the heads) and
# the last line "ok" is missing.
_open_map_valid() {
  local kept=$1 heads=$2 f ok=1
  f=$(mktemp -d) || return 0
  ( set -o pipefail
    awk '$1 ~ /^[0-9a-f]{40}$/ { print $1 }' "$heads" | sort -u |
      while IFS= read -r h; do if [[ -f $kept/$h && -r $kept/$h && ! -L $kept/$h ]]; then printf '%s\0' "$kept/$h" || exit 1; fi; done > "$f/list" || exit 1
    [[ -s $f/list ]] || { : > "$f/good"; exit 0; }
    # "<head> <merge-base> <root> ..." for each whole entry
    xargs -0 -r awk '
      function done_() { if (cur != "" && ok && nlines == np + 3 && last == "oma-open-map end") print cur, mb, roots }
      FNR == 1 { done_(); cur = FILENAME; sub(/.*\//, "", cur); nlines = 1; last = ""
        ok = (NF == 5 && $1 == "oma-open-map" && $2 == "3" && $3 ~ /^[0-9a-f]{40}$/ && $4 ~ /^[0-9]+$/ && $5 ~ /^[0-9]+$/)
        mb = $3; nr = $4 + 0; np = $5 + 0; roots = ""; next }
      { nlines++; last = $0 }
      FNR == 2 { if ($1 != "roots" || NF != nr + 1) ok = 0; for (i = 2; i <= NF; i++) { if ($i !~ /^[0-9a-f]{40}$/) ok = 0; roots = roots " " $i } next }
      FNR > 2 && FNR <= np + 2 { if ($0 == "" || index($0, "\t")) ok = 0 }
      END { done_() }' < "$f/list" > "$f/e" || exit 1
    [[ -s $f/e ]] || { : > "$f/good"; exit 0; }
    # the merge-bases and roots that are here, then which of them main has (one temporary ref each)
    awk '{ for (i = 2; i <= NF; i++) print $i }' "$f/e" | sort -u |
      GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" cat-file --batch-check='%(objectname) %(objecttype)' > "$f/types" || exit 1
    (( $(wc -l < "$f/types") == $(awk '{ for (i = 2; i <= NF; i++) print $i }' "$f/e" | sort -u | wc -l) )) || exit 1
    awk '$2 == "commit" { print "update refs/batch/omv/" $1 " " $1 }' "$f/types" > "$f/refs" || exit 1
    : > "$f/merged"
    if [[ -s $f/refs ]]; then
      GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" update-ref --stdin < "$f/refs" || exit 1
      GIT_NO_LAZY_FETCH=1 timeout 300 git -C "$WS" for-each-ref --merged=refs/batch/main --format='%(objectname)' refs/batch/omv/ > "$f/merged"; rc=$?
      sed 's/^update /delete /; s/ [0-9a-f]*$//' "$f/refs" | GIT_NO_LAZY_FETCH=1 timeout 120 git -C "$WS" update-ref --stdin || true
      (( rc == 0 )) || exit 1
    fi
    awk 'FILENAME == ARGV[1] { m[$1] = 1; next }
      { if (!($2 in m)) next; for (i = 3; i <= NF; i++) if ($i in m) next; print $1 }' "$f/merged" "$f/e" > "$f/good" || exit 1
  ) 2>/dev/null || ok=0
  git -C "$WS" for-each-ref --format='delete %(refname)' refs/batch/omv/ 2>/dev/null | git -C "$WS" update-ref --stdin 2>/dev/null
  # (the last line "ok" says the check ran to the end; without it the caller uses no entry and deletes none)
  if (( ok )) && [[ -f $f/good ]]; then cat "$f/good"; echo ok; fi
  rm -rf "$f"
  return 0
}

# The kept file lists, before the workflow saves them: only the entries of the heads in the last complete list
# (<kept>/.live, written by build_open_paths) stay, and nothing else (temporary files, links, directories). Prints
# "<entries> <live heads> <live heads with an entry>" (the workflow saves the map only when it covers most of them).
prune_open_map() {
  local kept=${BATCH_MAP_KEEP:-$WS/.git/oma-open-map} x entries=0 live=0 covered=0
  [[ -d $kept ]] || { echo "0 0 0"; return 0; }
  [[ -s $kept/.live && -f $kept/.live && ! -L $kept/.live ]] || rm -rf -- "$kept/.live"
  find "$kept" -mindepth 1 -maxdepth 1 -printf '%f\n' 2>/dev/null | while IFS= read -r x; do
    if [[ $x == .live ]]; then continue
    elif [[ ! $x =~ ^[0-9a-f]{40}$ || ! -f $kept/$x || -L $kept/$x ]]; then rm -rf -- "${kept:?}/$x"
    elif [[ -f $kept/.live ]] && ! grep -qxF -- "$x" "$kept/.live"; then rm -f -- "$kept/$x"; fi
  done
  entries=$(find "$kept" -maxdepth 1 -type f -regextype posix-extended -regex '.*/[0-9a-f]{40}' 2>/dev/null | wc -l)
  if [[ -f $kept/.live ]]; then
    live=$(sort -u "$kept/.live" | grep -cE '^[0-9a-f]{40}$')
    covered=$(sort -u "$kept/.live" | while IFS= read -r x; do if [[ -f $kept/$x ]]; then echo; fi; done | wc -l)
  fi
  echo "$entries $live $covered"
}

# $1 file: "<number> <author> <opened>" of EVERY open batch, oldest first; $1.paths: "<number>\t<path>" for the files
# each batch's description lists in its file table (tools/oma.sh writes one: "| `proofs/x.lean` | ... |"), none for a
# batch without one. The author's word only (the map, read from the head, is the truth): used to tell which receipts an
# unread batch may hold back. Returns 1, both files empty, when the list is
# not complete (a search failed after its retries, BATCH_LIST_SECONDS ran out, a window made no progress): no part of
# it can be trusted then (a batch reopened behind the windows is only found at the end).
# GitHub's search returns at most 1,000 results per query (page 11 is an error), and offset pages over a set that changes
# while it is read skip items. So each request is its own window, opened at the last opening time seen
# (created:>=<that time>, sorted by opening, oldest first, page 1): a batch opened in that same second comes again and
# is skipped. A batch reopened, retitled or retargeted to main behind the window while the list is read would be
# missed: each of those changes its update time, so at the end the batches updated since the list began are read (in
# windows of their update time, as above: updated:>=<last update time seen>) and the ones not yet listed are added.
# Search allows 30 requests a minute: requests are spaced by BATCH_LIST_GAP
# (2 s), and a failed one is retried after 1, 2, 3 minutes (BATCH_LIST_RETRY_SLEEP, 60 s), GitHub's advice for a
# rate limit with no reset time given.
list_open_batches() {
  local out=$1 since="" got q last count n a c u rest deadline windows=0 began ulast fail="" fresh
  local -A seen=()
  : > "$out" && : > "$out.paths" || return 1
  deadline=$(( $(date +%s) + ${BATCH_LIST_SECONDS:-900} ))
  began=$(date -u -d "@$(( $(date +%s) - 120 ))" +%Y-%m-%dT%H:%M:%SZ) || return 1
  _lob_search() {  # $1 query, $2 sort -> got: "<number> <author> <opened>" (a batch), then "P <number> <path>" for each
                   # file its description lists, or "- <opened>" lines; sort updated: each line starts with the update time
    local tries=0 pre=""
    [[ $2 == updated ]] && pre='\($u) '
    until got=$(timeout 60 gh api -X GET search/issues -f q="$1" -f sort="$2" -f order=asc -f per_page=100 -f page=1 \
        --jq 'if .incomplete_results then error("incomplete search")
          else (.items[] | .number as $n | .updated_at as $u | if (.title | test("^\\s*\\[batch\\]"; "i"))
            then ("'"$pre"'\($n) \(.user.login) \(.created_at)",
              ([(.body // "") | scan("\\| `((?:proofs|reductions|statements)/[A-Za-z0-9_.\\x27-]+\\.lean)` \\|") | .[0]] | unique[] | "'"$pre"'P \($n) \(.)"))
            else "'"$pre"'- \(.created_at)" end) end'); do
      (( ++tries < 4 )) && (( $(date +%s) + tries * ${BATCH_LIST_RETRY_SLEEP:-60} < deadline )) || return 1
      sleep $(( tries * ${BATCH_LIST_RETRY_SLEEP:-60} ))
    done
  }
  _lob_take() {  # got -> new batches appended to $out (their listed files to $out.paths); count, last (the last opening
                 # time on the page)
    count=0; last=""; fresh=""
    while read -r n a c rest; do
      [[ -n $n ]] || continue
      if [[ $n == P ]]; then [[ -n $fresh && $a == "$fresh" ]] && { printf '%s\t%s\n' "$a" "$c" >> "$out.paths" || return 1; }; continue; fi
      count=$(( count + 1 )); fresh=""
      if [[ $n == - ]]; then last=$a; continue; fi
      last=$c
      [[ $n =~ ^[1-9][0-9]*$ && -z ${seen[$n]:-} ]] || continue
      seen[$n]=1; fresh=$n; printf '%s %s %s\n' "$n" "$a" "$c${rest:+ $rest}" >> "$out" || return 1
    done <<< "$got"
  }
  while :; do
    if (( ++windows > ${BATCH_LIST_WINDOWS:-500} )); then fail="over ${BATCH_LIST_WINDOWS:-500} search windows"; break; fi
    q="repo:$REPO is:pr is:open base:main in:title \"[batch]\""; [[ -z $since ]] || q="$q created:>=$since"
    _lob_search "$q" created || { fail="the search failed 4 times"; break; }
    _lob_take || return 1
    (( count >= 100 )) || break   # a short page: the end
    # a full page: the next window starts at its last opening time, which must have moved on (else over 100 pull
    # requests opened in one second would keep it in place)
    if [[ ! $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]]; then fail="unreadable opening time '$last'"; break; fi
    if [[ $last == "$since" ]]; then fail="over 100 pull requests opened at $last"; break; fi
    if (( $(date +%s) >= deadline )); then fail="out of time (BATCH_LIST_SECONDS)"; break; fi
    since=$last
    sleep "${BATCH_LIST_GAP:-2}"
  done
  if [[ -z $fail ]]; then
    # the batches updated since the list began (reopened, retitled, retargeted behind the window): any not listed yet.
    # In windows of their update time, which only moves forward: one updated again while this is read comes later.
    ulast=$began
    while :; do
      if (( ++windows > ${BATCH_LIST_WINDOWS:-500} )); then fail="over ${BATCH_LIST_WINDOWS:-500} search windows"; break; fi
      sleep "${BATCH_LIST_GAP:-2}"
      _lob_search "repo:$REPO is:pr is:open base:main in:title \"[batch]\" updated:>=$ulast" updated ||
        { fail="the search of updated batches failed 4 times"; break; }
      count=0; last=""; fresh=""
      while read -r u n a c rest; do
        [[ -n $u ]] || continue
        if [[ $n == P ]]; then [[ -n $fresh && $a == "$fresh" ]] && { printf '%s\t%s\n' "$a" "$c" >> "$out.paths" || return 1; }; continue; fi
        count=$(( count + 1 )); last=$u; fresh=""
        [[ $n =~ ^[1-9][0-9]*$ && -z ${seen[$n]:-} ]] || continue
        seen[$n]=1; fresh=$n; printf '%s %s %s\n' "$n" "$a" "$c${rest:+ $rest}" >> "$out" || return 1
      done <<< "$got"
      (( count >= 100 )) || break
      if [[ ! $last =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ || $last == "$ulast" ]]; then
        fail="the updated batches could not be read past $last"; break
      fi
      if (( $(date +%s) >= deadline )); then fail="out of time (BATCH_LIST_SECONDS)"; break; fi
      ulast=$last
    done
  fi
  if [[ -n $fail ]]; then : > "$out"; : > "$out.paths"; echo "open batches: $fail: list not complete" >&2; return 1; fi
  sort -s -k3,3 "$out" > "$out.t" && mv -f "$out.t" "$out"   # oldest first (a batch added at the end in its place)
}

gap_wait_for() {  # $1 main as fetched: seconds before a landing may push (BATCH_PUSH_GAP after the last batch landing,
                  # this job's or another's: the last batch commit on main)
  local last on w
  [[ ${BATCH_PUSH_GAP:-0} =~ ^[1-9][0-9]*$ ]] || { echo 0; return; }
  last=$(head -c 20 "${BATCH_PUSH_STAMP:-/dev/null}" 2>/dev/null); [[ $last =~ ^[0-9]+$ ]] || last=0
  on=$(git -C "$WS" log -1 --first-parent --since=1.hour.ago --format=%ct -E --grep='^\[(batch|site)\] ' "$1" 2>/dev/null)
  [[ $on =~ ^[0-9]+$ ]] && (( on > last )) && last=$on
  w=$(( last + BATCH_PUSH_GAP - $(date +%s) )); (( w <= BATCH_PUSH_GAP )) || w=$BATCH_PUSH_GAP; (( w > 0 )) || w=0
  echo "$w"
}

# The ids flagged in the review files the merger reads (tools/flagged_hold.sh) at commit $1, one per line, in a file
# (cached per commit). Fails when a review file is in that tree but cannot be read: the batch job's blob-less clone reads
# file contents from GitHub, which fails under load, and an unreadable file must never count as "nothing flagged".
flags_of() {
  local c out src entry json
  c=$("${G[@]}" rev-parse -q --verify "$1^{commit}") || return 1
  out="$BC/flags.$c"
  [[ -f $out ]] && { printf '%s\n' "$out"; return 0; }
  : > "$out.tmp" || return 1
  for src in content/open_review.json content/community_review.json; do
    entry=$("${G[@]}" ls-tree "$c" -- "$src") || { rm -f "$out.tmp"; return 1; }
    [[ -n $entry ]] || continue   # not in that tree: nothing flagged there
    json=$("${G[@]}" cat-file blob "$(awk '{ print $3 }' <<< "$entry")") || { rm -f "$out.tmp"; return 1; }
    jq -r '(.flagged // {}) | if type == "object" then keys[] else error("flagged is not an object") end' <<< "$json" >> "$out.tmp" ||
      { rm -f "$out.tmp"; return 1; }
  done
  mv -f "$out.tmp" "$out" && printf '%s\n' "$out"
}

flagged_on() {  # $1 commit, $2 statement id: 0 flagged, 1 not flagged, 2 unknown (the review files could not be read)
  local f
  f=$(flags_of "$1") || return 2
  grep -qxF -- "$2" "$f" && return 0
  return 1
}

prerequisite_of() {  # the statement or reduction a submission is checked against (none for a statement)
  local p=$1 id target
  id=$(basename "$p" .lean)
  case "$p" in
    statements/*) return 1 ;;
    reductions/*)
      target=${id%.R*}
      if [[ $target =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$target"; fi ;;
    proofs/*)
      if [[ $id =~ ^(.+\.R[0-9]+)\.H[0-9]+$ ]]; then printf 'reductions/%s.lean\n' "${BASH_REMATCH[1]}"
      else printf 'statements/%s.lean\n' "$id"; fi ;;
  esac
}

root_of() { local id=$1; while [[ $id =~ ^(.+)\.R[0-9]+(\.H[0-9]+)?$ ]]; do id=${BASH_REMATCH[1]}; done; printf '%s\n' "$id"; }

md_cell() {  # text safe in a table cell: no line break, pipe, backtick, mention or HTML
  printf '%s' "$1" | tr '\n\r' '  ' | sed -e 's/\\/\\\\/g' -e 's/|/\\|/g' -e "s/\`/'/g" -e 's/@/\&#64;/g' -e 's/</\&lt;/g' -e 's/>/\&gt;/g'
}

# CHECK_MEM_ALONE (default 13G): the memory cap of a check the runner runs alone (a second try, alone), where
# CHECK_MEM (6G) is the cap of checks that share it. check-proof.yml checks one file on the same 16 GB runner uncapped,
# so a proof that needs 6-13 GB is accepted there and must not fail here every time it is checked again alone.
# A value that is not a size systemd takes (as CHECK_MEM, tools/batch_check.sh sandbox()) is taken as 13G; without a
# valid CHECK_MEM (no cap) none is set.
# (tools/batch_check.sh has its own copy: it stands alone.)
alone_mem() { local m=${CHECK_MEM_ALONE:-13G}
  [[ ${CHECK_MEM:-} =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || { echo ""; return; }
  [[ $m =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || m=13G; echo "$m"; }
