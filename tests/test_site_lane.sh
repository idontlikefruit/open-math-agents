#!/usr/bin/env bash
# tools/site_lane.sh (batch-pr.yml's "site-<n>" jobs) against a mock site (tests/mock_site.py) and a stub
# tools/site_batch.sh: claims back to back while the queue is long, each with the lane's list of open batches, the loop's
# deadline rule and landing gap; nothing claimed while the queue is short, and the lane stops after a while; a claim
# with nothing to check is followed by the next at once, up to a bound; receipt numbers reused stop the lane with an
# error annotation; why the lane stopped is written to SITE_LANE_END_FILE. The workflow runs each lane as a run of its
# own (input lane, its own concurrency group): the loop's shard 0 starts the lanes, a lane whose time ran out starts its
# next run, and the loop's restart does not count the lanes' runs (the steps' scripts run against a stub gh).
# Run: bash tests/test_site_lane.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
PORT=$((20000 + RANDOM % 20000))
export MOCK_SITE="$fx/site"; mkdir -p "$MOCK_SITE"
python3 -I "$here/tests/mock_site.py" "$PORT" & MOCK=$!
trap 'kill $MOCK 2>/dev/null; rm -rf "$fx"' EXIT
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0
for i in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && break; sleep 0.2; done
echo true > "$MOCK_SITE/live"

mkdir -p "$fx/bin" "$fx/repo/tools" "$fx/ws"
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *" search/issues "* ]]; then echo x >> "$fx/searches"; jq -r "\${!#}" "$fx/search.json"; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# one open batch, opened long ago, listing its file
cat > "$fx/search.json" <<'EOF'
{"total_count": 1, "incomplete_results": false, "items": [{"number": 7, "title": "[batch] 1 files", "user": {"login": "bob"},
 "created_at": "2026-11-01T00:00:00Z", "updated_at": "2026-11-01T00:00:00Z", "body": "| `proofs/x.lean` | x |"}]}
EOF
cp "$here/tools/site_lane.sh" "$here/tools/batch_lib.sh" "$fx/repo/tools/"
# the stub claim: records what it was given, then behaves as $fx/mode says (exit code, landed count)
cat > "$fx/repo/tools/site_batch.sh" <<EOF
#!/usr/bin/env bash
n=\$(( \$(cat "$fx/calls" 2>/dev/null || echo 0) + 1 )); echo "\$n" > "$fx/calls"
printf '%s %s %s %s %s\n' "\${SITE_DEADLINE:-none}" "\${SITE_OPEN_QUEUE_AT:-none}" "\${BATCH_PUSH_GAP:-none}" "\${BC}" \
  "\$( [[ -r \${SITE_OPEN_QUEUE:-/none} ]] && cat "\$SITE_OPEN_QUEUE" "\$SITE_OPEN_QUEUE.paths" | tr '\n\t' '  ' )" >> "$fx/given"
read -r rc landed < "$fx/mode"
case \$rc in
  5) echo "the site's receipt numbers are reused (its database restored?): receipt 3 landed on main as x; nothing lands until it is put right" >&2 ;;
  empty) echo "00:00:00 the site's queue is empty" >&2; rc=0 ;;
  *) echo "00:00:00 claim c1\$n: 4 files, \$landed landed" >&2 ;;
esac
exit \$rc
EOF
lane() { rm -f "$fx/calls" "$fx/given" "$fx/searches" "$fx/why"; RC=0
  WS="$fx/ws" BC="$fx/bc" SITE_LANE_IDLE_SECONDS=1 SITE_LANE_ERROR_SECONDS=0 SITE_LANE_END_FILE="$fx/why" "$@" \
    bash "$fx/repo/tools/site_lane.sh" > "$fx/out" 2> "$fx/err" || RC=$?; }
calls() { cat "$fx/calls" 2>/dev/null || echo 0; }
why() { cat "$fx/why" 2>/dev/null || echo none; }

# 1. A long queue: claims back to back for the lane's time, each with the lane's list of open batches (listed once,
# not for every claim), the deadline after the lane's end (SITE_DEADLINE_AFTER_LOOP) and the landing gap.
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"; echo "0 2" > "$fx/mode"
t0=$(date +%s)
lane env SITE_LANE_SECONDS=3
(( RC == 0 )) || fail "the lane's exit: $RC ($(tail -3 "$fx/err"))"
(( $(calls) >= 3 )) || fail "claims back to back: $(calls) claims in 3 s"
[[ $(wc -l < "$fx/searches" 2>/dev/null) == 2 ]] || fail "the open batches listed once (two searches: by opening, then updated) for $(calls) claims: $(wc -l < "$fx/searches" 2>/dev/null) searches"
read -r d at gap bc listed < "$fx/given"
[[ $d =~ ^[0-9]+$ ]] && (( d - t0 >= 4200 && d - t0 <= 4210 )) || fail "the claim's deadline: $d (lane started $t0)"
[[ $at =~ ^[0-9]+$ ]] && (( at >= t0 && at <= t0 + 3 )) || fail "the list's time handed to the claim: $at"
[[ $gap == 150 ]] || fail "the landing gap: $gap"
[[ $bc == "$fx/bc.site" ]] || fail "the claim's work directory: $bc"
[[ $listed == *"7 bob 2026-11-01T00:00:00Z"*"proofs/x.lean"* ]] || fail "the list handed to the claim: $listed"
grep -q "site lane: $(calls) claims, $(( 2 * $(calls) )) files landed" "$fx/err" || fail "the lane's summary: $(tail -1 "$fx/err")"
[[ $(why) == time ]] || fail "why the lane stopped, its time out: $(why)"

# 2. A short queue: nothing claimed; the lane looks again, then stops once it has stayed short for the idle limit.
echo '{"queued": 10}' > "$MOCK_SITE/counts.json"
lane env SITE_LANE_SECONDS=30 SITE_LANE_MIN_QUEUED=500 SITE_LANE_IDLE_EXIT_MINUTES=0
(( RC == 0 && $(calls) == 0 )) || fail "a short queue: rc $RC, $(calls) claims"
grep -q "under 500 receipts for 0 minutes (10 now): the lane stops" "$fx/err" || fail "a short queue stops the lane: $(tail -2 "$fx/err")"
[[ $(why) == short ]] || fail "why the lane stopped, a short queue: $(why)"
# the queue's length unreadable (an older site): counted as long
rm -f "$MOCK_SITE/counts.json"
lane env SITE_LANE_SECONDS=2 SITE_LANE_IDLE_EXIT_MINUTES=0
(( $(calls) >= 1 )) || fail "the queue's length unreadable: no claim"
echo '{"queued": 12000}' > "$MOCK_SITE/counts.json"

# 3. Receipt numbers reused (exit 5): an error annotation on the run, and no further claim.
echo "5 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=30
(( RC == 0 && $(calls) == 1 )) || fail "receipt numbers reused: rc $RC, $(calls) claims"
grep -q '^::error title=Site queue halted::site_batch.sh: .*receipt numbers are reused' "$fx/out" || fail "no error annotation: $(cat "$fx/out")"
[[ $(why) == halted ]] || fail "why the lane stopped, receipt numbers reused: $(why)"

# 4. Nothing reached a check (exit 6): the next claim at once, SITE_LANE_EMPTY_CLAIMS in a row, then a pause.
echo "6 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_EMPTY_CLAIMS=3 SITE_LANE_IDLE_SECONDS=3
(( $(calls) == 3 )) || fail "claims with nothing to check: $(calls) before the pause (want 3)"
grep -q "3 claims in a row with nothing to check" "$fx/err" || fail "the pause after empty claims: $(tail -2 "$fx/err")"
# a queue with nothing claimable: a pause after the claim
echo "empty 0" > "$fx/mode"
lane env SITE_LANE_SECONDS=2 SITE_LANE_IDLE_SECONDS=3
(( $(calls) == 1 )) || fail "an empty claim: $(calls) claims (want 1, then the pause)"
[[ $(why) == time ]] || fail "why the lane stopped after a pause: $(why)"
# without SITE_LANE_END_FILE nothing is written (and the lane is as before)
lane env -u SITE_LANE_END_FILE SITE_LANE_SECONDS=1
(( RC == 0 )) && [[ $(why) == none ]] || fail "no SITE_LANE_END_FILE: rc $RC, $(why)"

# 5. The workflow: each lane is a run of its own (input lane: matrix [lane], group batch-pr-<lane>, named "batch-pr site
# lane <lane>"); the loop's matrix is the six shards; a maintainer's run is one job in the group batch-pr, as before.
mkdir -p "$fx/wf"
python3 -I - "$here/.github/workflows/batch-pr.yml" "$fx/wf" <<'EOF' || fail "batch-pr.yml"
import sys, yaml
w = yaml.safe_load(open(sys.argv[1]))
assert w["concurrency"] == {"group": "${{ inputs.lane && format('batch-pr-{0}', inputs.lane) || 'batch-pr' }}", "cancel-in-progress": False}, w["concurrency"]
assert w["run-name"] == "${{ inputs.lane && format('batch-pr site lane {0}', inputs.lane) || github.workflow }}", w["run-name"]
assert "lane" in w[True]["workflow_dispatch"]["inputs"]   # "on" reads as True
job = w["jobs"]["batch"]
assert job["env"]["SITE_LANES"] == "site-0 site-1"
m = job["strategy"]["matrix"]["shard"]
assert "inputs.lane && format('[{0}]', toJSON(inputs.lane))" in m and "'[0]'" in m and "'[0, 1, 2, 3, 4, 5]'" in m and "site-" not in m, m
steps = {s.get("name"): s for s in job["steps"]}
names = [s.get("name") or s.get("uses") for s in job["steps"]]
assert names[:3] == ["The site lane asked for", "Start the site lanes", "actions/checkout@v4"], names
check, start = steps["The site lane asked for"], steps["Start the site lanes"]
assert check["if"] == "${{ inputs.lane }}"
assert start["if"] == "${{ matrix.shard == 0 && !inputs.lane && !inputs.pr && !inputs.dry_run && !inputs.credit_only && !inputs.site_release }}"
assert start["continue-on-error"] is True and start["timeout-minutes"] <= 3
work = steps["Check and land the batch"]
assert work["env"]["SHARD"] == "${{ matrix.shard }}"
run = work["run"]
assert run.index("CREDIT_ONLY == 1") < run.index("$SHARD == site-*") < run.index("BATCH_SHARDS=6"), run
assert 'SITE_LANE_MINUTES=200 SITE_LANE_END_FILE="$RUNNER_TEMP/lane-end" bash tools/site_lane.sh' in run
nxt, again = steps["Start the next loop"], steps["Start this lane again"]
assert "!inputs.lane && !startsWith(format('{0}', matrix.shard), 'site-')" in nxt["if"]
assert "inputs.lane && startsWith(format('{0}', matrix.shard), 'site-')" in again["if"] and "!cancelled()" in again["if"]
assert again["env"]["LANE"] == "${{ matrix.shard }}"
# the step scripts, for the stub gh below
sub = lambda r: r.replace("${{ github.repository }}", "o/r").replace("${{ github.run_id }}", "9")
for n, f in ((check, "check"), (start, "start"), (nxt, "next"), (again, "again")):
    assert "${{" not in sub(n["run"]), n["run"]
    open(f"{sys.argv[2]}/{f}.sh", "w").write(sub(n["run"]))
EOF
# a stub gh: "run list" answers the runs in $fx/runs.json through the step's --jq filter; "workflow run" is recorded
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
if [[ \$1 == run && \$2 == list ]]; then [[ -r "$fx/runs.json" ]] || exit 1; jq -r "\${!#}" "$fx/runs.json"; exit \$?; fi
if [[ \$1 == workflow && \$2 == run ]]; then echo "\$*" >> "$fx/dispatched"; exit 0; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
runs() { printf '[%s]\n' "$(IFS=,; echo "$*")" > "$fx/runs.json"; }
run() { printf '{"databaseId": %s, "status": "%s", "displayTitle": "%s"}' "$1" "$2" "$3"; }
step() { local f=$1; shift; rm -f "$fx/dispatched"; RC=0   # as Actions runs a step: bash -e
  env RUNNER_TEMP="$fx/rt" SITE_LANES="site-0 site-1" "$@" bash -e "$fx/wf/$f.sh" > "$fx/out" 2>&1 || RC=$?; }
dispatched() { cat "$fx/dispatched" 2>/dev/null; }
mkdir -p "$fx/rt"
# the lane asked for: site-0 or site-1 alone
step check LANE=site-1 OTHER=; (( RC == 0 )) || fail "lane site-1 refused: $(cat "$fx/out")"
for bad in site-2 SITE-0 "site-0 site-1" site- ""; do
  step check LANE="$bad" OTHER=; (( RC != 0 )) && grep -q '^::error' "$fx/out" || fail "lane '$bad' accepted: $(cat "$fx/out")"
done
step check LANE=site-0 OTHER=1; (( RC != 0 )) || fail "a lane with a pull request's number accepted"
# shard 0 starts the lanes that have no run queued or running (completed runs and the loop's own runs do not count)
runs "$(run 1 in_progress 'batch-pr site lane site-1')" "$(run 2 completed 'batch-pr site lane site-0')" "$(run 3 in_progress batch-pr)"
step start
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0" ]] || fail "lanes started: rc $RC, $(dispatched) ($(cat "$fx/out"))"
runs "$(run 1 queued 'batch-pr site lane site-1')" "$(run 2 pending 'batch-pr site lane site-0')"
step start; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "lanes already queued started again: $(dispatched)"
rm -f "$fx/runs.json"   # the runs cannot be listed: nothing started, and the shard goes on
step start; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the runs unreadable: rc $RC, $(dispatched)"
# the loop's restart does not count the lanes' runs (a lane may run for hours beside the loop)
echo $(( $(date +%s) - 3600 )) > "$fx/rt/work-start"; date +%s > "$fx/rt/job-start"
runs "$(run 9 in_progress batch-pr)" "$(run 1 in_progress 'batch-pr site lane site-0')" "$(run 2 pending 'batch-pr site lane site-1')"
step next PR=
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main" ]] || fail "the loop not restarted beside a lane: $(dispatched) ($(cat "$fx/out"))"
runs "$(run 9 in_progress batch-pr)" "$(run 1 in_progress 'batch-pr site lane site-0')" "$(run 4 queued batch-pr)"
step next PR=; [[ -z $(dispatched) ]] || fail "the loop restarted while another loop run is queued: $(dispatched)"
# a lane whose time ran out starts its next run, unless one of the same lane is queued or running
echo time > "$fx/rt/lane-end"
runs "$(run 9 in_progress 'batch-pr site lane site-0')" "$(run 1 in_progress 'batch-pr site lane site-1')" "$(run 3 queued batch-pr)"
step again LANE=site-0
(( RC == 0 )) && [[ $(dispatched) == "workflow run batch-pr.yml -R o/r --ref main -f lane=site-0" ]] || fail "the lane's next run: $(dispatched) ($(cat "$fx/out"))"
runs "$(run 9 in_progress 'batch-pr site lane site-0')" "$(run 5 pending 'batch-pr site lane site-0')"
step again LANE=site-0; (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the lane's next run already queued, started again: $(dispatched)"
runs "$(run 9 in_progress 'batch-pr site lane site-0')"   # nothing else: only the reason holds the next run back
for w in short halted; do
  echo "$w" > "$fx/rt/lane-end"; step again LANE=site-0
  (( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the lane restarted after '$w': rc $RC, $(dispatched)"
done
rm -f "$fx/rt/lane-end"; step again LANE=site-0
(( RC == 0 )) && [[ -z $(dispatched) ]] || fail "the lane restarted with no reason written: rc $RC, $(dispatched) ($(cat "$fx/out"))"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane: all checks passed"
