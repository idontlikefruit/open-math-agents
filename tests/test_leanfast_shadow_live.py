#!/usr/bin/env python3
"""tools/leanfast_shadow_live.py: helpers, and whole runs against a stub leanfast server and a scratch git repo."""
import http.server, importlib.util, json, os, pathlib, subprocess, sys, tempfile, threading, urllib.parse

ROOT = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location("live", ROOT / "tools/leanfast_shadow_live.py")
live = importlib.util.module_from_spec(spec); spec.loader.exec_module(live)

# helpers
assert live.is_candidate("proofs/a.lean") and live.is_candidate("statements/x/y.lean") and live.is_candidate("reductions/r.lean")
assert not live.is_candidate("tools/a.lean") and not live.is_candidate("proofs/a.md") and not live.is_candidate("proofs/../x.lean")
assert live.gateway_path_ok("proofs/Erdos1.foo_bar.R1.H2.lean") and live.gateway_path_ok("x.lean")
assert not live.gateway_path_ok("statements/a/b.lean") and not live.gateway_path_ok("proofs/a b.lean") and not live.gateway_path_ok("proofs/.lean")
items, dropped = live.merge_backlog([{"key": "a"}, {"key": "b", "attempts": 2}], [{"key": "b", "v": 1}, {"key": "c"}], limit=2)
assert [i["key"] for i in items] == ["b", "c"] and [i["key"] for i in dropped] == ["a"] and items[0] == {"key": "b", "v": 1, "attempts": 2}
assert live.classify("accepted", "rejected") == "accepted->rejected" and live.classify("accepted", "fault") == "accepted->fault"
assert live.classify("rejected", None) == "rejected->fault"
assert live.cancelled({"verdict": None, "reason": "cancelled", "state": "cancelled"}) and live.cancelled({"verdict": None, "reason": "cancelled"})
assert not live.cancelled({"verdict": "fault", "reason": "timeout", "state": "failed"})
s = live.add_summary({}, [{"official": "accepted", "leanfast": "accepted"}, {"official": "accepted", "leanfast": "rejected", "path": "p"}],
                     [{"key": "x", "why": "w"}], {"when": "t0"}, {"cursor": "c"})
assert s["matrix"] == {"accepted->accepted": 1, "accepted->rejected": 1} and s["false_reject_rate"] == 0.5 and s["skipped_total"] == 1
assert s["cursor_resets"] == [{"cursor": "c"}]
assert s["false_rejects"][0]["path"] == "p" and s["since"] == "t0" and len(s["runs"]) == 1
s2 = live.add_summary(s, [{"official": "accepted", "leanfast": "accepted"}], [], {"when": "t1"})
assert s2["matrix"]["accepted->accepted"] == 2 and s2["since"] == "t0" and len(s2["runs"]) == 2 and s2["skipped_total"] == 1
print("helpers ok")

# stub server: rejects files containing "BAD", never answers files containing "SLOW"; mode "busy" = something queued, "full" = 429
class Stub(http.server.BaseHTTPRequestHandler):
    mode, batches, deleted, sigs, queued, lost_mode, limit, fail_delete = "ok", [], [], set(), 0, "", 120, False
    mine = None  # this key's own queued jobs, like the gateway's per-key "queued" (None: field left out)

    def log_message(self, *a):
        pass

    def reply(self, code, obj):
        b = json.dumps(obj).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b)))
        self.end_headers(); self.wfile.write(b)

    def sig_once(self):  # like the gateway: a signature is good once
        s = self.headers["X-LF-Signature"]
        assert s not in Stub.sigs, "replayed signature"
        Stub.sigs.add(s)

    def do_GET(self):
        assert self.headers["X-LF-Key"] == "k"
        self.sig_once()
        u = urllib.parse.urlsplit(self.path)
        if u.path == "/v1/capacity":
            q = 3 if Stub.mode == "busy" else Stub.queued
            cap = {"queued_all": q, "running": 1, "room": 2 if Stub.mode == "room2" else max(0, Stub.limit - q)}
            return self.reply(200, cap if Stub.mine is None else {**cap, "queued": Stub.mine})
        bid = u.path.split("/")[3]
        b = Stub.batches[int(bid)]
        if Stub.mode == "cancel":
            evs = [{"type": "job.failed", "data": {"id": f["id"], "path": f["path"], "state": "cancelled",
                    "result": {"verdict": None, "reason": "cancelled"}}} for f in b["files"]]
            return self.reply(200, {"events": evs, "next_after": len(evs), "batch_done": True})
        if Stub.mode == "noshadowfault":
            evs = [{"type": "job.failed", "data": {"id": f["id"], "path": f["path"], "state": "failed",
                    "result": {"verdict": "fault", "reason": "timeout"}}} for f in b["files"]]
            return self.reply(200, {"events": evs, "next_after": len(evs), "batch_done": True})
        evs = [{"type": "job.done", "data": {"id": f["id"], "path": f["path"], "state": "done",
                "result": {"verdict": "rejected" if "BAD" in f["content"] else "accepted", "reason": "", "elapsed_ms": 1000, "log": "err",
                           **({} if Stub.mode == "noshadow" else {"shadow": True, "parity": "shadow"})}}}
               for f in b["files"] if "SLOW" not in f["content"]]
        done = all("SLOW" not in f["content"] for f in b["files"])
        self.reply(200, {"events": evs, "next_after": len(evs), "batch_done": done})

    def do_POST(self):
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        self.sig_once()
        if any("REFUSE" in f["path"] for f in body["files"]):
            return self.reply(400, {"error": "bad path"})
        if Stub.mode == "full":
            return self.reply(429, {"error": "queue full"})
        if Stub.mode == "lost":
            tags = [b["client_batch_id"] for b in Stub.batches]
            if body["client_batch_id"] in tags:  # the repeated id: the batch it already made
                return self.reply(200, {"batch_id": str(tags.index(body["client_batch_id"])), "jobs": [], "duplicate": True})
            if Stub.lost_mode in ("late", "late-alone"):  # the first try never made it (others queued meanwhile, or not)
                Stub.queued = 5 if Stub.lost_mode == "late" else 0
                Stub.lost_mode += "2"
                return self.reply(502, {"error": "bad gateway"})
            Stub.batches.append(body)
            if Stub.lost_mode in ("late2", "late-alone2"):  # the retry makes it now
                Stub.queued += len(body["files"])
                if Stub.mine is not None:
                    Stub.mine = len(body["files"])
                return self.reply(202, {"batch_id": str(len(Stub.batches) - 1), "jobs": []})
            Stub.queued = len(body["files"])  # made, but the answer is lost
            return self.reply(502, {"error": "bad gateway"})
        if Stub.mode == "auth":
            return self.reply(401, {"error": "bad signature"})
        assert body["client_batch_id"].startswith("shadow-") and body["lease_s"] == 600 and body["order"] > 10 ** 15
        assert body["skip_checks"] == ["shortest"]
        if Stub.mode == "notshadowkey":
            return self.reply(400, {"error": "skip_checks: only for a shadow key"})
        if any("skip_checks" in f["path"] for f in body["files"]):  # a per-file 400 quoting a path: not a key refusal
            return self.reply(400, {"error": "path \"" + body["files"][0]["path"] + "\": bad"})
        assert all(f["path"].startswith(("proofs/", "statements/", "reductions/")) for f in body["files"])
        Stub.batches.append(body)
        self.reply(202, {"batch_id": str(len(Stub.batches) - 1), "jobs": []})

    def do_DELETE(self):
        self.sig_once()
        if Stub.fail_delete:
            return self.reply(503, {"error": "unavailable"})
        Stub.deleted.append(self.path); self.reply(200, {})


srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Stub)
threading.Thread(target=srv.serve_forever, daemon=True).start()
tmp = pathlib.Path(tempfile.mkdtemp())
main, state, out = tmp / "main", tmp / "state", tmp / "out"
for d in (main, state):
    d.mkdir()


def g(*a):
    subprocess.run(["git", "-C", str(main), *a], check=True, capture_output=True)


def commit(files, msg):
    for p, c in files.items():
        (main / p).parent.mkdir(parents=True, exist_ok=True); (main / p).write_text(c)
    g("add", "-A"); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", msg)


g("init", "-q"); commit({"README.md": "x"}, "base")
commit({"proofs/a.lean": "ok a", "proofs/b.lean": "BAD b", "tools/x.lean": "not sent", "statements/s.lean": "ok s"}, "land")
env = dict(os.environ, LEANFAST_URL=f"http://127.0.0.1:{srv.server_address[1]}", LEANFAST_KEY_ID="k", LEANFAST_SECRET="00" * 32,
           MAIN_DIR=str(main), STATE_DIR=str(state), OUT_DIR=str(out), RUN_ID="7", RUN_ATTEMPT="1", WAIT_S="20")


def run(mode="ok", **kw):
    Stub.mode = mode
    r = subprocess.run([sys.executable, "-I", str(ROOT / "tools/leanfast_shadow_live.py")], env={**env, **kw}, capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
    # publish: what the workflow does (state/summary replaced, rows appended)
    (state / "live").mkdir(exist_ok=True)
    for f in (out / "live").iterdir():
        if f.name.startswith("rows-"):
            with open(state / "live" / f.name, "a") as w:
                w.write(f.read_text())
        else:
            (state / "live" / f.name).write_text(f.read_text())
    return r, json.loads((state / "live/state.json").read_text()), json.loads((state / "live/summary.json").read_text())


# 1. first run: no cursor -> starts FIRST_SINCE_H back (both commits are recent: base is the root, so all 3 files are new)
r, st, sm = run(FIRST_SINCE_H="1000")
assert st["cursor"] == subprocess.run(["git", "-C", str(main), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
assert sm["matrix"] == {"accepted->accepted": 2, "accepted->rejected": 1}, sm
assert sm["false_rejects"][0]["path"] == "proofs/b.lean" and sm["false_rejects"][0]["log"] == "err"
assert "leanfast false reject" in r.stderr and "proofs/b.lean" in r.stderr and st["backlog"] == []
assert "ok a" not in json.dumps(sm) and "ok a" not in json.dumps(st)
rows = [json.loads(l) for l in next((state / "live").glob("rows-*")).read_text().splitlines()]
assert len(rows) == 3 and all("content" not in x for x in rows) and all(len(x["sha256"]) == 64 for x in rows)
print("run 1 ok")

# 2. nothing new -> nothing sent
n = len(Stub.batches); r, st, sm = run()
assert len(Stub.batches) == n and sm["matrix"]["accepted->accepted"] == 2 and len(sm["runs"]) == 2
print("run 2 ok")

# 3. server busy -> nothing sent, new files kept in the backlog; then a 429 keeps them too; then they go
commit({"proofs/c.lean": "ok c"}, "land c")
r, st, sm = run("busy")
assert len(Stub.batches) == n and [b["key"] for b in st["backlog"]] == ["pos:proofs/c.lean"] and "server busy" in r.stdout
r, st, sm = run("full")
assert len(Stub.batches) == n and len(st["backlog"]) == 1 and "HTTP 429" in r.stdout
r, st, sm = run()
assert len(Stub.batches) == n + 1 and st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == 3
print("run 3 ok")

# 4. a file with no answer within the wait budget: batch cancelled, reported pending, back in the backlog
commit({"proofs/d.lean": "SLOW d", "proofs/e.lean": "ok e"}, "land d e")
r, st, sm = run(WAIT_S="3")
assert Stub.deleted and [b["key"] for b in st["backlog"]] == ["pos:proofs/d.lean"] and sm["matrix"]["accepted->accepted"] == 4
assert "accepted->pending" not in sm["matrix"]
print("run 4 ok")

# 5. batches of BATCH files, at most MAX_FILES per run, the rest waits
commit({f"proofs/m{i}.lean": f"ok {i}" for i in range(7)}, "many")
(main / "proofs/d.lean").write_text("ok d now"); g("add", "-A"); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "d")
n = len(Stub.batches); r, st, sm = run(BATCH="3", MAX_FILES="5")
assert len(Stub.batches) == n + 2 and [len(b["files"]) for b in Stub.batches[n:]] == [3, 2] and len(st["backlog"]) == 3
assert Stub.batches[n]["files"][0]["path"] == "proofs/d.lean"  # backlog first
print("run 5 ok")

# 6. room: at most the server's free room per batch
n = len(Stub.batches); r, st, sm = run("room2", BATCH="50", MAX_FILES="200")
assert [len(b["files"]) for b in Stub.batches[n:]] == [2, 1] and st["backlog"] == []
print("run 6 ok")

# 7. a cancelled job (lease expired) is not counted and goes back to the backlog
commit({"proofs/f.lean": "ok f"}, "land f")
before = dict(sm["matrix"]); r, st, sm = run("cancel")
assert sm["matrix"] == before and [b["key"] for b in st["backlog"]] == ["pos:proofs/f.lean"]
r, st, sm = run()
assert st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == before["accepted->accepted"] + 1
print("run 7 ok")

# 8. a file the server refuses (HTTP 400) is isolated and skipped; the rest of its batch goes through
commit({"proofs/REFUSE.lean": "ok r", "proofs/g.lean": "ok g"}, "land r g")
before = dict(sm["matrix"]); r, st, sm = run()
assert st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == before["accepted->accepted"] + 1
assert sm["skipped"][-1]["path"] == "proofs/REFUSE.lean" and "skipped" in r.stderr
print("run 8 ok")

# 9. a file deleted from main while in the backlog is dropped; a lost cursor is an error annotation, recorded
commit({"proofs/h.lean": "ok h"}, "land h")
r, st, sm = run("busy")
assert [b["key"] for b in st["backlog"]] == ["pos:proofs/h.lean"]
(main / "proofs/h.lean").unlink(); g("add", "-A"); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "rm h")
r, st, sm = run()
assert st["backlog"] == [] and "not on main any more" in r.stdout
s0 = json.loads((state / "live/state.json").read_text()); s0["cursor"] = "0" * 40; (state / "live/state.json").write_text(json.dumps(s0))
r, st, sm = run(FIRST_SINCE_H="1000")
assert "::error" in r.stderr and sm["cursor_resets"][-1]["cursor"] == "0" * 40
print("run 9 ok")

# 10. a 401 (not a file problem) stops the run and keeps the files; a non-UTF-8 file name is recorded, not a crash
commit({"proofs/i.lean": "ok i"}, "land i")
(main / "proofs").joinpath(b"bad\xff.lean".decode("utf-8", "surrogateescape")).write_text("ok")
g("add", "-A"); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "bad name")
r, st, sm = run("auth")
assert [b["key"] for b in st["backlog"]] == ["pos:proofs/i.lean"] and "HTTP 401" in r.stdout
assert sm["skipped"][-1]["why"] == "file name is not UTF-8"
r, st, sm = run()
assert st["backlog"] == []
print("run 10 ok")

# 11. a submit committed but answered 502: retried with the same client_batch_id although its own jobs are queued
commit({"proofs/j.lean": "ok j", "proofs/k.lean": "ok k"}, "land j k")
n = len(Stub.batches); before = sm["matrix"]["accepted->accepted"]
r, st, sm = run("lost", RUN_ID="11")
Stub.queued = 0
assert len(Stub.batches) == n + 1 and st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == before + 2, r.stdout
print("run 11 ok")

# 11b. the lost batch fills the whole queue (room 0): still recovered as a duplicate
commit({"proofs/l.lean": "ok l", "proofs/m.lean": "ok m"}, "land l m")
Stub.limit = 2; before = sm["matrix"]["accepted->accepted"]
r, st, sm = run("lost", RUN_ID="12")
Stub.queued, Stub.limit = 0, 120
assert st["backlog"] == [] and sm["matrix"]["accepted->accepted"] == before + 2, r.stdout
# 11c. the first try never made it, someone else's jobs queued meanwhile: the retry's new batch is cancelled, files kept
commit({"proofs/n.lean": "ok n"}, "land n")
Stub.lost_mode, Stub.mine = "late", 0; nd = len(Stub.deleted)  # per-key count given: others = queued_all - mine
r, st, sm = run("lost", RUN_ID="13")
Stub.queued, Stub.lost_mode, Stub.mine = 0, "", None
assert [b["key"] for b in st["backlog"]] == ["pos:proofs/n.lean"] and len(Stub.deleted) == nd + 1 and "cancelled" in r.stdout, r.stdout
r, st, sm = run()
assert st["backlog"] == []
# 11d. the first try never made it, nobody else queued, the retry's batch alone fills the queue: kept and answered
commit({"proofs/o.lean": "ok o", "proofs/p.lean": "ok p"}, "land o p")
Stub.lost_mode, Stub.limit, Stub.mine = "late-alone", 2, 0; nd = len(Stub.deleted); before = sm["matrix"]["accepted->accepted"]
r, st, sm = run("lost", RUN_ID="14")
Stub.queued, Stub.lost_mode, Stub.limit, Stub.mine = 0, "", 120, None
assert st["backlog"] == [] and len(Stub.deleted) == nd and sm["matrix"]["accepted->accepted"] == before + 2, r.stdout
print("run 11b/c/d ok")

# 11e. a cancel that fails is kept in the state and done by the next run
commit({"proofs/q.lean": "SLOW q"}, "land q")
Stub.fail_delete = True
r, st, sm = run(WAIT_S="3", RUN_ID="15")
assert len(st["orphans"]) == 1 and "kept to retry" in r.stdout
Stub.fail_delete = False; nd = len(Stub.deleted)
r, st, sm = run("busy", RUN_ID="16")
assert st["orphans"] == [] and len(Stub.deleted) == nd + 1, (st["orphans"], Stub.deleted[-3:], nd, r.stdout)
(main / "proofs/q.lean").write_text("ok q"); g("add", "-A"); g("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "q")
r, st, sm = run(RUN_ID="17")
assert st["backlog"] == []
print("run 11e ok")

# 12. a key that is not a shadow key (400 skip_checks) or an answer without parity "shadow": error, files kept, nothing counted
commit({"proofs/r2.lean": "ok r2"}, "land r2")
before = dict(sm["matrix"])
r, st, sm = run("notshadowkey", RUN_ID="20")
assert [b["key"] for b in st["backlog"]] == ["pos:proofs/r2.lean"] and "not a shadow key" in r.stderr and sm["matrix"] == before
assert "not a shadow key" in (out / "FATAL").read_text()
(out / "FATAL").unlink()
r, st, sm = run("noshadow", RUN_ID="21")
assert [b["key"] for b in st["backlog"]] == ["pos:proofs/r2.lean"] and "parity" in r.stderr and sm["matrix"] == before
assert (out / "FATAL").exists(); (out / "FATAL").unlink()
# a fault the gateway wrote itself (no parity): retried with an attempt counted, not fatal
r, st, sm = run("noshadowfault", RUN_ID="21b")
assert st["backlog"][0]["attempts"] == 1 and not (out / "FATAL").exists() and sm["matrix"] == before
r, st, sm = run(RUN_ID="22")
assert st["backlog"] == [] and not (out / "FATAL").exists()
print("run 12 ok")

# 12b. a per-file 400 whose path contains "skip_checks" is a refused file (halved, skipped), not a key refusal
commit({"proofs/skip_checks_x.lean": "ok"}, "land sc")
r, st, sm = run(RUN_ID="23")
assert st["backlog"] == [] and sm["skipped"][-1]["path"] == "proofs/skip_checks_x.lean" and not (out / "FATAL").exists()
print("run 12b ok")

# 13. a broken state file stops the run instead of starting over
(state / "live/state.json").write_text("{broken")
r0 = subprocess.run([sys.executable, "-I", str(ROOT / "tools/leanfast_shadow_live.py")], env=env, capture_output=True, text=True)
assert r0.returncode != 0
srv.shutdown()
print("all ok")
