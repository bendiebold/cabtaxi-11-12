"""cab12q.py : read-only questions about the Cabtaxi(12) run on volume cab12 (app cab12q).

Nothing here changes the run.  The only files written are small summaries under /v/s12/ctl/ and, by the write test,
test files under /v/bench/ that the test removes again.
  parts_summary()        every part of every split row: how many are there, records written, time
  jobs_summary(k)        the finished whole jobs and merged rows of jobs k*1000 .. k*1000+999
  du(sub)                number of files and bytes under /v/s12/<sub>
Every function has restrict_modal_access=True and returns something small.
"""
import modal

app = modal.App("cab12q")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
vol = modal.Volume.from_name("cab12")
V = "/v"
RUN = "s12"
RR = V + "/" + RUN
SRCDIR = V + "/src3"
PLAN = "plan12_v3.bin"
EST = "plan12_v3_est.bin"


def _plan():
    import struct, os
    b = open(os.path.join(SRCDIR, PLAN), "rb").read()
    n = len(b) // 40
    return [struct.unpack_from("<5q", b, 40 * i) for i in range(n)]


def _est():
    import struct, os
    b = open(os.path.join(SRCDIR, EST), "rb").read()
    return struct.unpack("<%df" % (len(b) // 4), b)


def _load(path):
    import json
    try:
        with open(path) as f:
            return json.load(f)
    except Exception as e:
        return {"_error": repr(e)[:200], "_path": path}


def _write_json(path, obj):
    import json, os
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp%d" % os.getpid()
    with open(tmp, "w") as f:
        json.dump(obj, f)
    os.replace(tmp, path)


def _q(a, f):
    return a[min(len(a) - 1, int(f * len(a)))] if a else None


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def parts_summary():
    import os, time
    from concurrent.futures import ThreadPoolExecutor
    t0 = time.time()
    try:
        vol.reload()
    except Exception:
        pass
    rows = _plan()
    pd = RR + "/parts"
    paths = []
    for d in sorted(os.listdir(pd)) if os.path.isdir(pd) else []:
        for f in os.listdir(os.path.join(pd, d)):
            if f.endswith(".json"):
                paths.append(os.path.join(pd, d, f))
    with ThreadPoolExecutor(64) as ex:
        S = list(ex.map(_load, paths))
    bad = [s for s in S if "_error" in s]
    S = [s for s in S if "_error" not in s]
    by = {}
    for s in S:
        v = by.setdefault(s["i"], {"done": 0, "records": 0, "user_s": 0.0, "wall_max": 0.0, "user_max": 0.0, "points": 0, "rec_max": 0})
        v["done"] += 1
        v["records"] += s["records"]
        v["user_s"] += s["user_s"]
        v["user_max"] = max(v["user_max"], s["user_s"])
        v["wall_max"] = max(v["wall_max"], s["wall_s"])
        v["points"] += int(s["counters"]["points"])
        v["rec_max"] = max(v["rec_max"], s["records"])
    table = []
    for i in sorted(by):
        v = by[i]
        merged = os.path.exists("%s/st/%03d/%06d.json" % (RR, i // 1000, i))
        table.append([i, rows[i][0], rows[i][2], rows[i][4], v["done"], v["records"], round(v["user_s"], 1), round(v["user_max"], 1), round(v["wall_max"], 1), v["points"], v["rec_max"], merged])
    u = sorted(s["user_s"] for s in S)
    w = sorted(s["wall_s"] for s in S)
    r = sorted(s["records"] for s in S)
    nsplit = sum(1 for x in rows if x[4] > 1)
    nparts = sum(x[4] for x in rows if x[4] > 1)
    out = {"time": time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()), "split_rows": nsplit, "parts": nparts, "parts_done": len(S), "bad_files": len(bad),
           "rows_started": len(by), "rows_all_parts": sum(1 for t in table if t[4] == t[3]), "rows_merged": sum(1 for t in table if t[11]),
           "records_written": sum(r), "tb_written": round(sum(r) * 24 / 1e12, 3), "user_hours": round(sum(u) / 3600, 1),
           "points": sum(t[9] for t in table),
           "user_s": [u[0], _q(u, .5), _q(u, .9), _q(u, .99), u[-1]] if u else [],
           "wall_s": [w[0], _q(w, .5), _q(w, .9), _q(w, .99), w[-1]] if w else [],
           "records_per_part": [r[0], _q(r, .5), _q(r, .9), _q(r, .99), r[-1]] if r else [],
           "top_rows_by_records": [t[:7] + [t[10]] for t in sorted(table, key=lambda t: -t[5])[:20]],
           "longest_parts": sorted([[s["i"], s["p"], s["user_s"], s["wall_s"], s["records"]] for s in S], key=lambda x: -x[2])[:10],
           "largest_parts": sorted([[s["i"], s["p"], s["records"], s["user_s"], s["wall_s"]] for s in S], key=lambda x: -x[2])[:10],
           "seconds": round(time.time() - t0, 1)}
    _write_json(RR + "/ctl/parts_summary.json", {"summary": out, "columns": ["job", "A", "d", "parts", "done", "records_written", "user_s", "user_max", "wall_max", "points", "rec_max", "merged"],
                                                 "rows": table, "bad": bad[:50]})
    vol.commit()
    return out


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=3600, max_containers=60, scaledown_window=5, restrict_modal_access=True)
def jobs_summary(k):
    """Finished jobs of one thousand: counts, records, time against the plan, by kind (whole job or merged row)."""
    import os, time
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    k = int(k)
    rows = _plan()
    est = _est()
    n = len(rows)
    lo, hi = 1000 * k, min(n, 1000 * k + 1000)
    d = "%s/st/%03d" % (RR, k)
    names = [f for f in os.listdir(d) if f.endswith(".json")] if os.path.isdir(d) else []
    with ThreadPoolExecutor(64) as ex:
        S = list(ex.map(_load, [os.path.join(d, f) for f in names]))
    bad = [s for s in S if "_error" in s]
    S = [s for s in S if "_error" not in s]
    whole = [s for s in S if s["parts"] < 2]
    mer = [s for s in S if s["parts"] > 1]
    ratio = sorted((s["user_s"] / est[s["i"]]) for s in whole if est[s["i"]] >= 60)
    us = sorted(s["user_s"] for s in whole)
    ws = sorted(s["wall_s"] for s in whole)
    out = {"k": k, "jobs": hi - lo, "split_rows": sum(1 for i in range(lo, hi) if rows[i][4] > 1), "done": len(S), "bad_files": len(bad),
           "whole_done": len(whole), "merged_done": len(mer),
           "records_whole": sum(s["records"] for s in whole), "records_merged": sum(s["records"] for s in mer),
           "part_records_merged": sum(s.get("part_records", 0) for s in mer),
           "user_s_whole": round(sum(us), 1), "est_s_whole": round(sum(est[s["i"]] for s in whole), 1),
           "user_s_merged": round(sum(s["user_s"] + s.get("merge_user_s", 0.0) for s in mer), 1),
           "est_s_all": round(sum(est[lo:hi]), 1), "est_s_split": round(sum(est[i] for i in range(lo, hi) if rows[i][4] > 1), 1),
           "points_whole": sum(int(s["counters"]["points"]) for s in whole), "points_merged": sum(int(s["counters"]["points"]) for s in mer),
           "raw_pairs": sum(int(s["counters"]["raw_pairs"]) for s in S),
           "ratio": [ratio[0], _q(ratio, .1), _q(ratio, .5), _q(ratio, .9), _q(ratio, .99), ratio[-1]] if ratio else [],
           "user_max": us[-1] if us else 0, "wall_max": ws[-1] if ws else 0,
           "A_lo": rows[lo][0], "A_hi": rows[hi - 1][1],
           "t_last": max([s.get("t_end", 0) for s in S] or [0]),
           "long": sorted([[s["i"], s["job"][0], s["job"][2], s["job"][3], round(s["user_s"]), round(est[s["i"]]), s["records"]] for s in whole], key=lambda x: -x[4])[:5]}
    return out


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=3600, max_containers=60, scaledown_window=5, restrict_modal_access=True)
def du(sub):
    """Files and bytes under /v/s12/<sub> (one level of folders is walked with threads)."""
    import os
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    root = os.path.join(RR, sub) if sub else RR

    def one(d):
        n = b = 0
        for dp, dn, fn in os.walk(d):
            for f in fn:
                try:
                    b += os.path.getsize(os.path.join(dp, f))
                    n += 1
                except OSError:
                    pass
        return n, b

    if not os.path.isdir(root):
        return {"sub": sub, "files": 0, "bytes": 0, "missing": True}
    subs = [os.path.join(root, x) for x in os.listdir(root)]
    dirs = [x for x in subs if os.path.isdir(x)]
    files = [x for x in subs if not os.path.isdir(x)]
    with ThreadPoolExecutor(32) as ex:
        R = list(ex.map(one, dirs))
    n = sum(r[0] for r in R) + len(files)
    b = sum(r[1] for r in R) + sum(os.path.getsize(x) for x in files)
    return {"sub": sub, "files": n, "bytes": b, "tb": round(b / 1e12, 3), "folders": len(dirs)}


def _stat_bad(path):
    """None when the status file parses as JSON; else [path, size, age in seconds, how many of its first bytes are zero]."""
    import json, os, time
    try:
        with open(path, "rb") as f:
            b = f.read()
        json.loads(b)
        return None
    except Exception:
        try:
            st = os.stat(path)
            size, age = st.st_size, round(time.time() - st.st_mtime)
        except OSError:
            size, age = -1, -1
        z = 0
        try:
            z = sum(1 for c in b[:4096] if c == 0)
        except Exception:
            pass
        return [path[len(RR) + 1:], size, age, z]


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=3600, max_containers=60, scaledown_window=5, restrict_modal_access=True)
def bad_status(what):
    """Status files that do not parse.  what = "parts" (every part of every split row) or a number k (st/KKK)."""
    import os, time
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    paths = []
    if what == "parts":
        pd = RR + "/parts"
        for d in sorted(os.listdir(pd)) if os.path.isdir(pd) else []:
            paths += [os.path.join(pd, d, f) for f in os.listdir(os.path.join(pd, d)) if f.endswith(".json")]
    else:
        d = "%s/st/%03d" % (RR, int(what))
        paths = [os.path.join(d, f) for f in os.listdir(d) if f.endswith(".json")] if os.path.isdir(d) else []
    with ThreadPoolExecutor(64) as ex:
        R = [r for r in ex.map(_stat_bad, paths) if r]
    return {"what": what, "files": len(paths), "bad": R[:400], "nbad": len(R), "time": time.strftime("%H:%M:%S", time.gmtime())}


def _part_state(args):
    """[ok, records, age_s] of one part: status parses and names this part, record file has the size the status says."""
    import json, os, time
    i, p = args
    st = "%s/parts/%06d/p%04d.json" % (RR, i, p)
    rc = "%s/parts/%06d/p%04d.bin" % (RR, i, p)
    try:
        with open(st, "rb") as f:
            r = json.loads(f.read())
        if r["i"] != i or r["p"] != p:
            return [False, 0, 0, "status names another part"]
        age = time.time() - os.stat(st).st_mtime
        size = os.path.getsize(rc) if r["records"] else 0
        if size != 24 * r["records"]:
            return [False, r["records"], age, "record file has %d bytes, status says %d records" % (size, r["records"])]
        return [True, r["records"], age, ""]
    except FileNotFoundError:
        return [False, 0, 0, "missing"]
    except Exception as e:
        return [False, 0, 0, "unreadable: " + repr(e)[:80]]


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def rows_ready(min_age=600):
    """Split rows that can be merged now: every part status parses, every record file has its size, the newest part is older
    than min_age seconds, the row is not merged and is not in ctl/merges_spawned.json."""
    import os, json, time
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    rows = _plan()
    sp = RR + "/ctl/merges_spawned.json"
    spawned = set(json.load(open(sp))) if os.path.exists(sp) else set()
    split = [i for i, r in enumerate(rows) if r[4] > 1]
    cand = [i for i in split if i not in spawned and not os.path.exists("%s/st/%03d/%06d.json" % (RR, i // 1000, i))]
    specs = [(i, p) for i in cand for p in range(rows[i][4])]
    with ThreadPoolExecutor(64) as ex:
        S = list(ex.map(_part_state, specs))
    by = {}
    for (i, p), s in zip(specs, S):
        by.setdefault(i, []).append((p, s))
    ready, waiting, trouble = [], [], []
    for i in cand:
        ps = by[i]
        bad = [(p, s[3]) for p, s in ps if not s[0]]
        if not bad:
            if min(s[2] for p, s in ps) >= min_age:
                ready.append(i)
            else:
                waiting.append([i, "young"])
        else:
            miss = [p for p, w in bad if w == "missing"]
            other = [[p, w] for p, w in bad if w != "missing"]
            if other:
                trouble.append([i, other[:5], len(miss)])
            else:
                waiting.append([i, len(miss)])
    return {"time": time.strftime("%H:%M:%S", time.gmtime()), "split": len(split), "spawned": len(spawned), "candidates": len(cand),
            "ready": ready, "waiting": waiting, "trouble": trouble}


def _first_rec(i):
    import os, json, struct
    st = "%s/st/%03d/%06d.json" % (RR, i // 1000, i)
    try:
        with open(st, "rb") as f:
            r = json.loads(f.read())
    except FileNotFoundError:
        return [i, "not merged"]
    except Exception:
        return [i, "status unreadable"]
    if not r["records"]:
        return [i, "ok"]
    sizes = 0
    for j in range(r["files"]):
        sizes += os.path.getsize("%s/rec/%03d/%06d.%03d.bin" % (RR, i // 1000, i, j))
    with open("%s/rec/%03d/%06d.000.bin" % (RR, i // 1000, i), "rb") as f:
        lo, hi, s1, s2 = struct.unpack("<QQII", f.read(24))
    if lo == 0 and hi == 0:
        return [i, "ZERO FIRST RECORD"]
    if sizes != 24 * r["records"]:
        return [i, "size %d for %d records" % (sizes, r["records"])]
    return [i, "ok"]


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def merged_first():
    """Every merged split row: the files have the size the status says and the first record is not a zero record."""
    import time
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    rows = _plan()
    split = [i for i, r in enumerate(rows) if r[4] > 1]
    with ThreadPoolExecutor(64) as ex:
        R = list(ex.map(_first_rec, split))
    return {"time": time.strftime("%H:%M:%S", time.gmtime()), "split": len(split), "ok": sum(1 for r in R if r[1] == "ok"),
            "not_merged": sum(1 for r in R if r[1] == "not merged"), "other": [r for r in R if r[1] not in ("ok", "not merged")][:100]}


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=8192, timeout=1800, restrict_modal_access=True)
def iobench(row=991, seconds=20):
    """How fast the volume is read: many files in turn with different read sizes, and whole files in parallel threads."""
    import os, time, glob
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    files = sorted(glob.glob("%s/parts/%06d/p*.bin" % (RR, int(row))))
    out = {"files": len(files), "gb": round(sum(os.path.getsize(f) for f in files) / 1e9, 1)}
    pos = 0                                                   # every test reads a fresh stretch of the files
    for mb in (1, 4, 16, 64):
        fs = [open(f, "rb", buffering=0) for f in files]
        for f in fs:
            f.seek(pos)
        t0 = time.time()
        got = 0
        k = 0
        while time.time() - t0 < seconds:
            b = fs[k % len(fs)].read(mb << 20)
            got += len(b)
            k += 1
            if not b and k > 10 * len(fs):
                break
        dt = time.time() - t0
        out["turns_%dMB" % mb] = {"mb_per_s": round(got / 1e6 / dt, 1), "reads": k, "ms_per_read": round(1000 * dt / max(1, k), 1)}
        for f in fs:
            f.close()
        pos += (mb << 20) * (k // len(fs) + 2)
    # whole stretches of single files in parallel threads

    def rd(a):
        f, start, size = a
        n = 0
        with open(f, "rb", buffering=0) as h:
            h.seek(start)
            while n < size:
                b = h.read(min(16 << 20, size - n))
                if not b:
                    break
                n += len(b)
        return n

    for th in (1, 8, 32):
        t0 = time.time()
        with ThreadPoolExecutor(th) as ex:
            got = sum(ex.map(rd, [(f, pos, 256 << 20) for f in files[:max(th, 8)]]))
        dt = time.time() - t0
        out["threads_%d" % th] = {"mb_per_s": round(got / 1e6 / dt, 1), "gb": round(got / 1e9, 2)}
        pos += 256 << 20
    return out


@app.function(image=image, cpu=1.0, memory=1024, timeout=300, restrict_modal_access=True)
def pyinfo():
    """What the image has: Python, numpy, gcc, static libc."""
    import sys, subprocess, os
    out = {"python": sys.version.split()[0]}
    try:
        import numpy
        out["numpy"] = numpy.__version__
    except Exception as e:
        out["numpy"] = "no: " + repr(e)[:80]
    out["gcc"] = subprocess.run(["gcc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
    out["libc_a"] = [p for p in ("/usr/lib/x86_64-linux-gnu/libc.a", "/usr/lib/x86_64-linux-gnu/libm.a") if os.path.exists(p)]
    out["nofile"] = subprocess.run("ulimit -n; ulimit -Hn; df -h /tmp | tail -1; nproc", shell=True, capture_output=True, text=True).stdout.split("\n")[:4]
    return out


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=8192, timeout=1800, restrict_modal_access=True)
def copybench(folder, tests):
    """Copies files of a folder of the volume to local disk with different numbers of threads and read sizes.
    tests = [[threads, read_mb, n_files], ...]; every test takes the next n_files files of the folder, so nothing is read twice."""
    import os, time, shutil
    from concurrent.futures import ThreadPoolExecutor
    try:
        vol.reload()
    except Exception:
        pass
    d = os.path.join(V, folder)
    files = sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith(".bin"))
    out = {"folder": folder, "files": len(files), "tests": []}
    k = 0
    for th, mb, nf in tests:
        mine = files[k:k + nf]
        k += nf
        if len(mine) < nf:
            break
        os.makedirs("/tmp/cb", exist_ok=True)

        def cp(src):
            n = 0
            with open(src, "rb", buffering=0) as f, open("/tmp/cb/" + os.path.basename(src), "wb", buffering=0) as g:
                while True:
                    b = f.read(mb << 20)
                    if not b:
                        break
                    g.write(b)
                    n += len(b)
            return n

        t0 = time.time()
        with ThreadPoolExecutor(th) as ex:
            got = sum(ex.map(cp, mine))
        dt = time.time() - t0
        out["tests"].append({"threads": th, "read_mb": mb, "files": nf, "gb": round(got / 1e9, 2), "seconds": round(dt, 1), "mb_per_s": round(got / 1e6 / dt, 1)})
        shutil.rmtree("/tmp/cb", ignore_errors=True)
    return out


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=1800, max_containers=400, restrict_modal_access=True)
def readbench(spec):
    """spec = [folder, threads, seconds, skip, read_mb, start_at]: reads the .bin files of a folder (from file number `skip` on) with
    `threads` threads for about `seconds` and throws the data away.  start_at (unix time, or 0): all containers of a test wait until
    then, so they read at the same time.  Returns the megabytes read and the rate."""
    import os, time, threading
    folder, th, seconds, skip, mb, start_at = spec[0], int(spec[1]), float(spec[2]), int(spec[3]), int(spec[4]), float(spec[5])
    try:
        vol.reload()
    except Exception:
        pass
    d = os.path.join(V, folder)
    files = sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith(".bin"))[skip:]
    if start_at:
        time.sleep(max(0.0, start_at - time.time()))
    lock = threading.Lock()
    state = {"next": 0, "bytes": 0, "files": 0}
    t0 = time.time()

    def work():
        while time.time() - t0 < seconds:
            with lock:
                k = state["next"]
                state["next"] += 1
            if k >= len(files):
                return
            n = 0
            with open(files[k], "rb", buffering=0) as f:
                while time.time() - t0 < seconds:
                    b = f.read(mb << 20)
                    if not b:
                        break
                    n += len(b)
            with lock:
                state["bytes"] += n
                state["files"] += 1

    ts = [threading.Thread(target=work) for _ in range(th)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    dt = time.time() - t0
    return {"folder": folder, "skip": skip, "threads": th, "mb": round(state["bytes"] / 1e6, 1), "seconds": round(dt, 1), "mb_per_s": round(state["bytes"] / 1e6 / dt, 1),
            "files": state["files"], "started": round(t0, 1), "ran_out": state["next"] >= len(files)}


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=1800, max_containers=400, restrict_modal_access=True)
def writebench(spec):
    """spec = [name, id, seconds, file_mb, start_at]: writes files of file_mb megabytes of varied data into /v/bench/<name>/<id>/ for about
    `seconds`, commits, and reports the rate with the commit counted.  It then removes its own files and commits again."""
    import os, time, shutil, struct
    name, ident, seconds, file_mb, start_at = str(spec[0]), int(spec[1]), float(spec[2]), int(spec[3]), float(spec[4])
    if not name.isalnum():
        raise RuntimeError("bad name")
    d = "%s/bench/%s/%05d" % (V, name, ident)
    os.makedirs(d, exist_ok=True)
    block = bytearray(os.urandom(1 << 20))
    if start_at:
        time.sleep(max(0.0, start_at - time.time()))
    t0 = time.time()
    k = 0
    total = 0
    while time.time() - t0 < seconds:
        with open("%s/f%04d.bin" % (d, k), "wb", buffering=0) as g:
            for i in range(file_mb):
                struct.pack_into("<QQQ", block, 0, ident, k, i)      # every megabyte differs
                g.write(block)
                total += len(block)
        k += 1
    t_write = time.time() - t0
    vol.commit()
    t_all = time.time() - t0
    shutil.rmtree(d, ignore_errors=True)
    res = {"id": ident, "files": k, "mb": round(total / 1e6, 1), "write_s": round(t_write, 1), "with_commit_s": round(t_all, 1),
           "mb_per_s_buffered": round(total / 1e6 / t_write, 1), "mb_per_s": round(total / 1e6 / t_all, 1), "started": round(t0, 1)}
    import json
    os.makedirs("%s/bench/%s/res" % (V, name), exist_ok=True)
    with open("%s/bench/%s/res/%05d.json" % (V, name, ident), "w") as g:
        json.dump(res, g)
    vol.commit()
    return res


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=2048, timeout=600, restrict_modal_access=True)
def benchres(name):
    """The results the write test left in /v/bench/<name>/res, added up; and what is left in /v/bench/<name> beside them."""
    import os, json
    try:
        vol.reload()
    except Exception:
        pass
    d = "%s/bench/%s" % (V, name)
    R = []
    for f in sorted(os.listdir(d + "/res")) if os.path.isdir(d + "/res") else []:
        try:
            R.append(json.load(open("%s/res/%s" % (d, f))))
        except Exception:
            pass
    left = [x for x in os.listdir(d) if x != "res"] if os.path.isdir(d) else []
    left_files = sum(len(os.listdir("%s/%s" % (d, x))) for x in left)
    if not R:
        return {"name": name, "results": 0, "folders_left": len(left), "files_left": left_files}
    rate = sorted(r["mb_per_s"] for r in R)
    return {"name": name, "results": len(R), "mb": round(sum(r["mb"] for r in R), 1), "sum_mb_per_s": round(sum(rate), 1), "sum_mb_per_s_buffered": round(sum(r["mb_per_s_buffered"] for r in R), 1),
            "rate_min_med_max": [rate[0], rate[len(rate) // 2], rate[-1]], "with_commit_s_max": max(r["with_commit_s"] for r in R),
            "with_commit_s_med": sorted(r["with_commit_s"] for r in R)[len(R) // 2], "start_spread_s": round(max(r["started"] for r in R) - min(r["started"] for r in R), 1),
            "folders_left": len(left), "files_left": left_files}


@app.function(image=image, volumes={V: vol}, cpu=2.0, memory=4096, timeout=3600, max_containers=400, restrict_modal_access=True)
def writebench2(spec):
    """spec = [name, id, total_mb, chunk_mb, file_mb, start_at]: writes total_mb megabytes of varied data as files of file_mb megabytes into
    /v/bench/<name>/<id>/ and commits after every chunk_mb megabytes (chunk_mb = 0: one commit at the end).  Reports the time of every
    chunk (writing, commit) and the overall rate; then removes its own files, commits, and keeps the result in /v/bench/<name>/res/."""
    import os, time, shutil, struct, json
    name, ident, total_mb, chunk_mb, file_mb, start_at = str(spec[0]), int(spec[1]), int(spec[2]), int(spec[3]), int(spec[4]), float(spec[5])
    if not name.isalnum():
        raise RuntimeError("bad name")
    d = "%s/bench/%s/%05d" % (V, name, ident)
    os.makedirs(d, exist_ok=True)
    import random
    rng = random.Random(1000003 * ident + 17)
    tg = time.time()
    for i in range(200):
        rng.randbytes(1 << 20)
    gen_rate = 200 / (time.time() - tg)                     # megabytes of fresh random data a second, without writing
    if start_at:
        time.sleep(max(0.0, start_at - time.time()))
    t0 = time.time()
    k = done = since = 0
    chunks = []
    tw = time.time()
    while done < total_mb:
        with open("%s/f%04d.bin" % (d, k), "wb", buffering=0) as g:
            for i in range(file_mb):
                g.write(rng.randbytes(1 << 20))             # every megabyte is new data: nothing repeats, nothing to share
        k += 1
        done += file_mb
        since += file_mb
        if (chunk_mb and since >= chunk_mb) or done >= total_mb:
            t1 = time.time()
            vol.commit()
            t2 = time.time()
            chunks.append([since, round(t1 - tw, 1), round(t2 - t1, 1)])
            since = 0
            tw = time.time()
    t_all = time.time() - t0
    shutil.rmtree(d, ignore_errors=True)
    res = {"id": ident, "files": k, "mb": done, "chunk_mb": chunk_mb, "seconds": round(t_all, 1), "mb_per_s": round(done / t_all, 1), "chunks": chunks[:40], "started": round(t0, 1),
           "gen_mb_per_s": round(gen_rate, 1),
           "mb_per_s_buffered": 0, "with_commit_s": round(t_all, 1), "write_s": round(sum(c[1] for c in chunks), 1)}
    os.makedirs("%s/bench/%s/res" % (V, name), exist_ok=True)
    with open("%s/bench/%s/res/%05d.json" % (V, name, ident), "w") as g:
        json.dump(res, g)
    vol.commit()
    return res
