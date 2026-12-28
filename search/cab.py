import modal, threading

app = modal.App("cab")
image = modal.Image.from_id("im-cmWEX9pRPUdR289PxZV6gt")
src = modal.Volume.from_name("cab11")
dat = modal.Volume.from_name("cabdata")
VOLS = {"/s": src, "/d": dat}
W = "/tmp/w"
APPV = "cab-4"
RECORD = 24
KNOWN = {8: 137513849003496, 9: 424910390480793000, 10: 933528127886302221000, 11: 261858398098545372249216}
DEFAULT_R = {8: 6, 9: 7, 10: 8, 11: 9}
SRC_SHA = {"rs14.c": "b0866a4b8b05f573b5370a57747f42a67e2f59196e36d187c90fda359c95fc0a",
           "mkbitmap.c": "53b02b64eb5506a2a5800dc163557c4f08f3b0206749edf2633a1a2862bb630d",
           "collate2.c": "c8859cbd82e1335ce008061701a6b9fc8711b8315b370cd1e49f5b7efd3f119a",
           "ways2.c": "5b106ceec22d6324bfb86977a73525ed3e8480e4a9b3e15943bb4d77b51cfd84",
           "win.c": "b18e16eaf484dbd89dd37bd88b2b0e450fdab9d21937b9c005d1ee2c214d2891",
           "fp.c": "85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f"}
CERT_SHA = "1a4f2c72521e6c0f6a78d19a367b727a214596ef43b33c4bffe20976228be960"
CERT_NOTE = "constant only; the certificate itself is in Cr_certificates.json of the source package"
CERT_C = {2: "0.8088261", 3: "0.5647847", 4: "0.4526417", 5: "0.3694243", 6: "0.3178907", 7: "0.2836535",
          8: "0.2595259", 9: "0.2408251", 10: "0.2231077", 11: "0.2080211", 12: "0.1956982"}
# cost model of the kit's planner (cabkit.py), used for job sizes only
C_ROW, C_SQRT, C_LAT, C_PT, C_IDLE = 2.0e-5, 6.0e-9, 1.3e-6, 11.5e-9, 3.0e-8
_LOCK = threading.Lock()
_RUNS = {}
_HOSTINFO = {}


def _sha(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 22)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def _tools(names):
    import os, subprocess
    with _LOCK:
        os.makedirs(W + "/bin", exist_ok=True)
        for n in names:
            out = W + "/bin/" + n
            if os.path.exists(out):
                continue
            s = "/s/src/" + n + ".c"
            if _sha(s) != SRC_SHA[n + ".c"]:
                raise RuntimeError("source " + n + ".c has the wrong checksum")
            flags = ["-O3", "-march=native"] if n == "rs14" else ["-O3"]
            r = subprocess.run(["gcc"] + flags + ["-o", out + ".tmp", s, "-lm"], capture_output=True, text=True)
            if r.returncode:
                raise RuntimeError("compile of " + n + " failed: " + r.stderr[-500:])
            os.replace(out + ".tmp", out)
    return W + "/bin/"


def _host():
    import subprocess
    with _LOCK:
        if not _HOSTINFO:
            fl = ""
            try:
                for ln in open("/proc/cpuinfo"):
                    if ln.startswith("flags"):
                        fl = ln.replace("\n", " ") + " "
                        break
            except Exception:
                pass
            for k in ("fma", "avx2", "avx512f"):
                _HOSTINFO[k] = (" " + k + " ") in fl
            try:
                _HOSTINFO["gcc"] = subprocess.run(["gcc", "--version"], capture_output=True, text=True).stdout.splitlines()[0]
            except Exception:
                _HOSTINFO["gcc"] = "?"
            try:
                _HOSTINFO["rs14_bin"] = _sha(W + "/bin/rs14")[:16]
            except Exception:
                pass
        return dict(_HOSTINFO)


def _run(run):
    import json
    with _LOCK:
        if run not in _RUNS:
            k = "/s/kit/" + run
            cfg = json.load(open(k + "/config.json"))
            if _sha(k + "/plan.json") != open(k + "/plan.sha256").read().strip():
                raise RuntimeError("plan.json of " + run + " does not match its checksum")
            plan = json.load(open(k + "/plan.json"))
            _RUNS[run] = (cfg, plan)
        return _RUNS[run]


def _bitmap(run):
    import os, shutil
    cfg, plan = _run(run)
    loc = W + "/norms_" + run + ".bin"
    with _LOCK:
        if not os.path.exists(loc):
            shutil.copyfile(cfg["bitmap_path"], loc + ".tmp")
            if _sha(loc + ".tmp") != cfg["bitmap_sha256"]:
                raise RuntimeError("bitmap checksum mismatch")
            os.replace(loc + ".tmp", loc)
    return loc


def _counters(line):
    v = line.split()
    out = {}
    for k in range(0, len(v) - 1, 2):
        try:
            out[v[k]] = int(v[k + 1])
        except ValueError:
            out[v[k]] = float(v[k + 1])
    return out


def _hist(line):
    return {x.split(":")[0]: int(x.split(":")[1]) for x in line.split()[1:]}


def _fp(bind, path):
    import subprocess
    r = subprocess.run([bind + "fp", path], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("fingerprint failed: " + r.stderr[-200:])
    v = r.stdout.split()
    return {"n": int(v[1]), "s1": int(v[3]), "s2": int(v[5]), "x": int(v[7])}


# ---------------------------------------------------------------- the kit's planner, copied from cabkit.py
def _icbrt(v):
    r = int(round(v ** (1 / 3)))
    while (r + 1) ** 3 <= v:
        r += 1
    while r ** 3 > v:
        r -= 1
    return r


def _raw_total(K, Dmax):
    tot = 0
    A = 1
    while A <= K:
        q = K // A
        A2 = K // q
        tot += (A2 - A + 1) * min(q, Dmax)
        A = A2 + 1
    return tot


def _cap(N, cstr):
    from fractions import Fraction
    C = Fraction(cstr)
    p, q = C.numerator, C.denominator
    rhs = p ** 9 * N ** 4
    lo, hi = 0, 1
    while (hi * q) ** 9 <= rhs:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (mid * q) ** 9 <= rhs:
            lo = mid
        else:
            hi = mid
    assert (lo * q) ** 9 <= rhs < ((lo + 1) * q) ** 9
    return lo + 1


def _row_cost(A, d, lat, exp):
    import math
    return C_ROW + C_SQRT * math.sqrt(A + d) + C_LAT * lat + C_PT * float(f"{exp:.3g}")


def _make_jobs(K, Dmax, target, table, small_cost, flags, A0):
    def t_at(B):
        for up, t in table:
            if up is None or B < up:
                return t

    def cls_end(B):
        for up, t in table:
            if up is None:
                return None
            if B < up:
                return up
    jobs = []
    gstart = None
    gacc = 0.0

    def flush(aend):
        nonlocal gstart, gacc
        if gstart is not None:
            jobs.append((gstart, aend, 1, Dmax, gacc))
            gstart = None
            gacc = 0.0
    for A in range(1, A0 + 1):
        Dtop = min(K // A, Dmax)
        if not flags[A]:
            cost = 0.0
        else:
            cost = 0.0
            d = 1
            while d <= Dtop and A + d < 1000:
                cost += small_cost.get((A, d), t_at(A + d))
                d += 1
            while d <= Dtop:
                up = cls_end(A + d)
                dend = Dtop if up is None else min(Dtop, up - A - 1)
                cost += (dend - d + 1) * t_at(A + d)
                d = dend + 1
        if cost > target:
            flush(A - 1)
            d = 1
            start = 1
            acc = 0.0
            while d <= Dtop and A + d < 1000:
                c = small_cost.get((A, d), t_at(A + d))
                if acc > 0 and acc + c > target:
                    jobs.append((A, A, start, d - 1, acc))
                    start = d
                    acc = 0.0
                acc += c
                d += 1
            while d <= Dtop:
                up = cls_end(A + d)
                t = t_at(A + d)
                dend = Dtop if up is None else min(Dtop, up - A - 1)
                n = max(1, int((target - acc) / t)) if t > 0 else dend - d + 1
                dend = min(dend, d + n - 1)
                acc += (dend - d + 1) * t
                d = dend + 1
                if acc >= 0.999 * target and d <= Dtop:
                    jobs.append((A, A, start, d - 1, acc))
                    start = d
                    acc = 0.0
            jobs.append((A, A, start, Dtop, acc))
        else:
            if gstart is None:
                gstart = A
            gacc += cost
            if gacc >= target:
                flush(A)
    flush(A0)
    a = A0 + 1
    while a <= K:
        per = (K // a) * t_at(a)
        step = max(1, int(target / per)) if per > 0 else K - a + 1
        b = min(K, a + step - 1)
        jobs.append((a, b, 1, Dmax, per * (b - a + 1)))
        a = b + 1
    return jobs


def _check_jobs(jobs, K, Dmax):
    from collections import OrderedDict
    groups = OrderedDict()
    for j in jobs:
        alo, ahi, dlo, dhi = j[:4]
        groups.setdefault((alo, ahi), []).append((dlo, dhi))
    nextA = 1
    for (alo, ahi), ds in sorted(groups.items()):
        assert alo == nextA and ahi >= alo, ("A gap or overlap", alo, ahi, nextA)
        nextA = ahi + 1
        ds.sort()
        nd = 1
        for dlo, dhi in ds:
            assert dlo == nd and dhi >= dlo, ("d gap or overlap", alo, dlo, dhi, nd)
            nd = dhi + 1
        assert nd - 1 >= min(K // alo, Dmax), ("d range too short", alo, nd - 1)
        assert len(ds) == 1 or alo == ahi, ("d split on a block of several A", alo, ahi)
    assert nextA - 1 >= K, ("A range too short", nextA - 1)
    return True


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=7200, restrict_modal_access=True)
def setup_run(run, m, target, nb, samples=3000):
    import os, json, math, random, subprocess, time, hashlib, shutil
    from fractions import Fraction
    t00 = time.time()
    k = "/s/kit/" + run
    if os.path.exists(k + "/plan.sha256"):
        cfg = json.load(open(k + "/config.json"))
        plan = json.load(open(k + "/plan.json"))
        return {"run": run, "frozen": True, "K": cfg["K"], "jobs": len(plan["jobs"]), "plan_sha": open(k + "/plan.sha256").read().strip(), "NB": cfg["NB"]}
    bind = _tools(["rs14", "mkbitmap"])
    os.makedirs(k, exist_ok=True)
    N = KNOWN[m]
    r = DEFAULT_R[m]
    cert = json.dumps({str(q): {"r": str(q), "C_cert": CERT_C[q], "note": CERT_NOTE} for q in sorted(CERT_C)}, indent=1)
    if hashlib.sha256(cert.encode()).hexdigest() != CERT_SHA:
        raise RuntimeError("the certificate extract does not reproduce")
    open(k + "/Cr_constants_extract.json", "w").write(cert)
    K = _cap(N, CERT_C[r])
    Dmax = _icbrt(4 * N)
    cfg = dict(m=m, N=str(N), r=r, THR=m + 1 - r, K=K, Dmax=Dmax, C_cert=str(Fraction(CERT_C[r])), raw_total=str(_raw_total(K, Dmax)),
               certificate_sha256=CERT_SHA, created=time.strftime("%Y-%m-%d %H:%M:%S"), NB=int(nb))
    bmax = K + Dmax + 16
    bm = k + "/norms.bin"
    if m == 11 and os.path.exists("/s/norms.bin"):
        bm = "/s/norms.bin"
    elif not os.path.exists(bm):
        loc = W + "/norms_build.bin"
        r1 = subprocess.run([bind + "mkbitmap", str(bmax), loc], capture_output=True, text=True)
        if r1.returncode:
            raise RuntimeError("mkbitmap failed: " + r1.stderr[-300:])
        shutil.copyfile(loc, bm)
    with open(bm, "rb") as f:
        head = f.read(16)
    want = {1: 1, 2: 0, 3: 1, 4: 1, 5: 0, 6: 0, 7: 1, 9: 1, 13: 1, 19: 1, 21: 1, 22: 0, 25: 1, 49: 1, 91: 1}
    for i, v in want.items():
        if ((head[i >> 3] >> (i & 7)) & 1) != v:
            raise RuntimeError("bitmap check failed at %d" % i)
    if os.path.getsize(bm) * 8 <= bmax:
        raise RuntimeError("bitmap too short")
    cfg["bitmap_path"] = bm
    cfg["bitmap_sha256"] = _sha(bm)
    cfg["bitmap_bytes"] = os.path.getsize(bm)
    ptmp = W + "/plan_" + run
    os.makedirs(ptmp, exist_ok=True)

    def dry(rows, tag):
        rf = ptmp + "/rows_%s.txt" % tag
        with open(rf, "w") as f:
            for A, d in rows:
                f.write("%d %d\n" % (A, d))
        rr = subprocess.run([bind + "rs14", "dry", str(N), ptmp + "/out_%s.txt" % tag, str(K), rf, "16"], capture_output=True, text=True)
        if rr.returncode != 0:
            raise RuntimeError("counting mode failed: " + rr.stderr[-400:])
        res = {}
        for line in rr.stdout.splitlines():
            v = line.split()
            if len(v) >= 16 and v[0] == "row":
                A, d = int(v[1]), int(v[2])
                res[(A, d)] = _row_cost(A, d, int(v[v.index("lat") + 1]), float(v[v.index("exp") + 1]))
        return res

    A0 = min(200000, K)
    with open(bm, "rb") as f:
        bmh = f.read((max(A0, 2000) >> 3) + 2)

    def nbit(i):
        return (bmh[i >> 3] >> (i & 7)) & 1
    flags = [False] + [bool(nbit(i)) for i in range(1, A0 + 1)]
    small = []
    for A in range(1, min(1000, A0 + 1)):
        if not flags[A]:
            continue
        for d in range(1, min(K // A, Dmax, 999 - A) + 1):
            if nbit(A + d) and math.gcd(A, d) == 1:
                small.append((A, d))
    res = dry(small, "small")
    small_cost = {}
    for A in range(1, min(1000, A0 + 1)):
        if flags[A]:
            for d in range(1, min(K // A, Dmax, 999 - A) + 1):
                small_cost[(A, d)] = res.get((A, d), C_IDLE)
    rng = random.Random(20261222)
    uppers = [10 ** q for q in range(3, 10)] + [None]
    table = []
    prev = None
    lo = 2
    for up in uppers:
        Bmax = K + 1 if up is None else min(up - 1, K + 1)
        blo = max(lo, 1000)
        rows, wts = [], []
        if blo <= Bmax:
            for _ in range(samples):
                B = rng.randint(blo, Bmax)
                if B * B <= 4 * K:
                    xmax = B // 2
                else:
                    xmax = (B - math.isqrt(B * B - 4 * K)) // 2
                    while xmax > 0 and xmax * (B - xmax) > K:
                        xmax -= 1
                if xmax < 1:
                    continue
                x = rng.randint(1, xmax)
                A, d = (x, B - x) if rng.random() < 0.5 else (B - x, x)
                if d > Dmax:
                    continue
                rows.append((A, d))
                wts.append(xmax)
        if rows:
            res = dry(rows, "class_%s" % lo)
            prev = sum(w * res.get(rw, C_IDLE) for rw, w in zip(rows, wts)) / sum(wts)
        elif prev is None:
            prev = C_IDLE
        table.append((up, prev))
        lo = up if up is not None else lo
    if small:
        table[0] = (1000, sum(small_cost.values()) / max(1, len(small_cost)))
    jobs = _make_jobs(K, Dmax, float(target), table, small_cost, flags, A0)
    _check_jobs(jobs, K, Dmax)
    total = sum(j[4] for j in jobs)
    plan = dict(N=cfg["N"], K=K, Dmax=Dmax, target_seconds=float(target), samples=int(samples), table=[[u, float(f"{t:.6g}")] for u, t in table],
                jobs=[list(j[:4]) for j in jobs], est_seconds=[round(j[4], 3) for j in jobs], raw_total=cfg["raw_total"])
    with open(k + "/plan.json", "w") as f:
        json.dump(plan, f, indent=1)
    sha = _sha(k + "/plan.json")
    with open(k + "/config.json", "w") as f:
        json.dump(cfg, f, indent=1)
    open(k + "/plan.sha256", "w").write(sha + "\n")
    note = "ok"
    try:
        src.commit()
    except Exception as e:
        note = type(e).__name__
    return {"run": run, "K": K, "Dmax": Dmax, "THR": cfg["THR"], "raw_total": cfg["raw_total"], "jobs": len(jobs), "plan_sha": sha, "bitmap_sha": cfg["bitmap_sha256"],
            "bitmap_bytes": cfg["bitmap_bytes"], "model_core_hours": round(total / 3600, 3), "longest_s": round(max(j[4] for j in jobs), 1), "table": plan["table"],
            "small_rows": len(small), "secs": round(time.time() - t00, 1), "commit": note, "NB": int(nb)}


def _scan(spec):
    import os, json, subprocess, time, shutil, struct, resource
    run, idx = spec["run"], int(spec["idx"])
    cfg, plan = _run(run)
    NB = int(cfg["NB"])
    sub = "%03d" % (idx // 1000)
    ddir = "/d/%s/done/%s" % (run, sub)
    sdir = "/d/%s/shuf/%s" % (run, sub)
    dj = "%s/c_%06d.json" % (ddir, idx)
    sf = "%s/c_%06d.bin" % (sdir, idx)
    hdr = 32 + 8 * (NB + 1)
    if os.path.exists(dj) and not spec.get("force"):
        try:
            d = json.load(open(dj))
            if d.get("rc") == 0 and os.path.getsize(sf) == hdr + d["bytes"]:
                return {"idx": idx, "already": True, "records": d["bytes"] // RECORD}
        except Exception:
            pass
    try:
        dat.reload()
    except Exception:
        pass
    try:
        if os.path.exists("/d/STOP") and not spec.get("ignore_stop"):
            return {"idx": idx, "stopped": True}
    except Exception:
        pass
    try:
        ldir = "/d/%s/live/%s" % (run, sub)
        os.makedirs(ldir, exist_ok=True)
        with open("%s/c_%06d.start" % (ldir, idx), "w") as f:
            f.write(str(round(time.time(), 1)))
        dat.commit()
    except Exception:
        pass
    bind = _tools(["rs14", "collate2", "fp"])
    bm = _bitmap(run)
    job = plan["jobs"][idx]
    t = "%s/t_%s_%06d" % (W, run, idx)
    shutil.rmtree(t, ignore_errors=True)
    os.makedirs(t + "/sp")
    part = t + "/j.part.bin"
    t0 = time.time()
    ru0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    p = subprocess.run([bind + "rs14", "job", cfg["N"], part, str(cfg["K"]), bm] + [str(v) for v in job] + ["22"], capture_output=True, text=True)
    ru1 = resource.getrusage(resource.RUSAGE_CHILDREN)
    wall = time.time() - t0
    lines = p.stdout.strip().splitlines()
    if p.returncode != 0 or not lines:
        raise RuntimeError("scanner failed on chunk %d: rc %s %s" % (idx, p.returncode, p.stderr[-300:]))
    c = _counters(lines[-1])
    size = os.path.getsize(part)
    if size % RECORD or "raw_pairs" not in c or size != RECORD * c.get("unique_records", -1):
        raise RuntimeError("bad output size or counters on chunk %d" % idx)
    nrec = size // RECORD
    sha = _sha(part)
    fp = _fp(bind, part)
    if fp["n"] != nrec:
        raise RuntimeError("fingerprint count differs on chunk %d" % idx)
    lf = t + "/list.txt"
    open(lf, "w").write(part + "\n")
    r = subprocess.run([bind + "collate2", "split", str(NB), t + "/sp", "000", lf], capture_output=True, text=True)
    if r.returncode or int(r.stdout.split()[1]) != nrec:
        raise RuntimeError("split failed on chunk %d: %s" % (idx, r.stderr[-200:]))
    os.remove(part)
    counts = [os.path.getsize("%s/sp/b%05d_000.bin" % (t, b)) // RECORD for b in range(NB)]
    if sum(counts) != nrec:
        raise RuntimeError("bucket sizes do not add up on chunk %d" % idx)
    os.makedirs(sdir, exist_ok=True)
    os.makedirs(ddir, exist_ok=True)
    offs = [0]
    for x in counts:
        offs.append(offs[-1] + x)
    with open(sf, "wb") as o:
        o.write(struct.pack("<8sIIQQ", b"CABSHUF1", NB, 0, idx, nrec))
        o.write(struct.pack("<%dQ" % (NB + 1), *offs))
        for b in range(NB):
            if counts[b]:
                with open("%s/sp/b%05d_000.bin" % (t, b), "rb") as f:
                    shutil.copyfileobj(f, o, 1 << 22)
        o.flush()
        os.fsync(o.fileno())
    if os.path.getsize(sf) != hdr + size:
        raise RuntimeError("record file has the wrong size on chunk %d" % idx)
    man = dict(app=APPV, run=run, idx=idx, job=list(job), rc=0, bytes=size, sha256=sha, wall_s=round(wall, 3),
               user_s=round(ru1.ru_utime - ru0.ru_utime, 2), sys_s=round(ru1.ru_stime - ru0.ru_stime, 2), counters=c, fp=fp,
               bucket_counts=counts, host=_host(), t_end=round(time.time(), 1))
    with open(dj + ".tmp", "w") as f:
        json.dump(man, f, separators=(",", ":"))
        f.flush()
        os.fsync(f.fileno())
    os.replace(dj + ".tmp", dj)
    try:
        dat.commit()
    except Exception:
        os.sync()
    shutil.rmtree(t, ignore_errors=True)
    return {"idx": idx, "records": nrec, "wall_s": round(wall, 1)}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=3072, timeout=21600, retries=2, max_containers=1000, scaledown_window=10, restrict_modal_access=True)
def scan(spec):
    return _scan(spec)


@app.function(image=image, volumes=VOLS, cpu=0.5, memory=512, timeout=600, restrict_modal_access=True)
def peek(run):
    import os
    try:
        dat.reload()
    except Exception:
        pass
    base = "/d/%s/done" % run
    n = 0
    if os.path.isdir(base):
        for s in os.listdir(base):
            n += sum(1 for x in os.listdir(base + "/" + s) if x.endswith(".json"))
    return {"run": run, "closed": n}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=1800, restrict_modal_access=True)
def sh(cmd):
    import subprocess
    try:
        dat.reload()
    except Exception:
        pass
    r = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True)
    return {"rc": r.returncode, "out": r.stdout[-3000:], "err": r.stderr[-800:]}


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=4096, timeout=3600, restrict_modal_access=True)
def index_run(run):
    import os, json, time, array
    from concurrent.futures import ThreadPoolExecutor
    try:
        dat.reload()
    except Exception:
        pass
    cfg, plan = _run(run)
    n = len(plan["jobs"])
    NB = int(cfg["NB"])

    def rd(i):
        try:
            return json.load(open("/d/%s/done/%03d/c_%06d.json" % (run, i // 1000, i)))
        except Exception:
            return None
    with ThreadPoolExecutor(32) as ex:
        mans = list(ex.map(rd, range(n)))
    missing = [i for i, d in enumerate(mans) if d is None or d.get("rc") != 0]
    M64 = (1 << 64) - 1
    tot = {}
    s1 = s2 = x = 0
    nrec = nbytes = 0
    wall = user = 0.0
    bc = array.array("Q", bytes(8 * n * NB))
    hosts = {}
    for i, d in enumerate(mans):
        if d is None or d.get("rc") != 0:
            continue
        if d["job"] != list(plan["jobs"][i]) or d["idx"] != i:
            raise RuntimeError("manifest %d belongs to another job" % i)
        for k2, v2 in d["counters"].items():
            if isinstance(v2, int):
                tot[k2] = tot.get(k2, 0) + v2
        nrec += d["fp"]["n"]
        s1 = (s1 + d["fp"]["s1"]) & M64
        s2 = (s2 + d["fp"]["s2"]) & M64
        x ^= d["fp"]["x"]
        nbytes += d["bytes"]
        wall += d["wall_s"]
        user += d.get("user_s", 0)
        bcs = d["bucket_counts"]
        if len(bcs) != NB or sum(bcs) != d["bytes"] // RECORD:
            raise RuntimeError("bucket counts of manifest %d are wrong" % i)
        bc[i * NB:(i + 1) * NB] = array.array("Q", bcs)
        hb = d.get("host", {}).get("rs14_bin", "?")
        hosts[hb] = hosts.get(hb, 0) + 1
    out = dict(run=run, jobs=n, closed=n - len(missing), missing=len(missing), missing_first=missing[:30],
               raw_pairs_covered=tot.get("raw_pairs", 0), raw_total=int(cfg["raw_total"]),
               covered_ok=(not missing and tot.get("raw_pairs", 0) == int(cfg["raw_total"])),
               records=nrec, bytes=nbytes, core_seconds=round(wall, 1), user_seconds=round(user, 1),
               fp={"n": nrec, "s1": s1, "s2": s2, "x": x}, counters=tot, hosts=hosts, time=time.strftime("%Y-%m-%d %H:%M:%S"))
    if not missing:
        with open("/d/%s/bcounts.bin" % run, "wb") as f:
            bc.tofile(f)
        with open("/d/%s/audit.json" % run, "w") as f:
            json.dump(out, f, indent=1)
        try:
            dat.commit()
        except Exception:
            os.sync()
    return out


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=8192, timeout=7200, retries=1, max_containers=400, scaledown_window=5, restrict_modal_access=True)
def count_bucket(spec):
    import os, json, subprocess, time, shutil, array, hashlib
    from concurrent.futures import ThreadPoolExecutor
    run, b, thr = spec["run"], int(spec["b"]), int(spec["thr"])
    try:
        dat.reload()
    except Exception:
        pass
    cfg, plan = _run(run)
    n = len(plan["jobs"])
    NB = int(cfg["NB"])
    m = int(cfg["m"])
    odir = "/d/%s/count_t%d" % (run, thr)
    pj = "%s/part_%05d.json" % (odir, b)
    if os.path.exists(pj) and not spec.get("force"):
        try:
            d = json.load(open(pj))
            return {"b": b, "already": True, "candidates": d["counters"]["candidates"]}
        except Exception:
            pass
    bind = _tools(["collate2", "ways2", "fp"])
    bc = array.array("Q")
    with open("/d/%s/bcounts.bin" % run, "rb") as f:
        bc.frombytes(f.read())
    if len(bc) != n * NB:
        raise RuntimeError("bcounts.bin has the wrong size")
    hdr = 32 + 8 * (NB + 1)
    todo = []
    for i in range(n):
        cnt = bc[i * NB + b]
        if cnt:
            todo.append((i, sum(bc[i * NB:i * NB + b]), cnt))

    def rd(a):
        i, off, cnt = a
        with open("/d/%s/shuf/%03d/c_%06d.bin" % (run, i // 1000, i), "rb") as f:
            f.seek(hdr + RECORD * off)
            data = f.read(RECORD * cnt)
        if len(data) != RECORD * cnt:
            raise RuntimeError("short read in chunk %d" % i)
        return data
    t = "%s/c_%s_%05d" % (W, run, b)
    shutil.rmtree(t, ignore_errors=True)
    os.makedirs(t)
    bf = "%s/b%05d_000.bin" % (t, b)
    t0 = time.time()
    got = 0
    with open(bf, "wb") as o, ThreadPoolExecutor(8) as ex:
        for data in ex.map(rd, todo):
            o.write(data)
            got += len(data)
    load_s = time.time() - t0
    exp = sum(a[2] for a in todo) * RECORD
    if got != exp or os.path.getsize(bf) != exp:
        raise RuntimeError("bucket %d: read %d bytes, expected %d" % (b, got, exp))
    fp = _fp(bind, bf)
    t1 = time.time()
    pre = t + "/part"
    r = subprocess.run([bind + "collate2", "merge", str(thr), str(NB), t, pre, str(b), str(b + 1), "1"], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("merge of bucket %d failed: %s" % (b, r.stderr[-300:]))
    out = r.stdout.splitlines()
    cs = _counters(out[0])
    hp, hv, ht = _hist(out[1]), _hist(out[2]), _hist(out[3])
    merge_s = time.time() - t1
    t2 = time.time()
    with open(pre + ".w2in.txt") as fin, open(pre + ".ways.txt", "w") as fout:
        rr = subprocess.run([bind + "ways2"], stdin=fin, stdout=fout, stderr=subprocess.PIPE, text=True)
    if rr.returncode:
        raise RuntimeError("ways2 failed in bucket %d: %s" % (b, rr.stderr[-300:]))
    ways_s = time.time() - t2
    M = (1 << 128) - 1
    hist_all, hist3, top, nine = {}, {}, [], []
    dc = dw = dc3 = dw3 = 0
    nc = nc3 = 0
    os.makedirs(odir, exist_ok=True)
    kept = 0
    with open(pre + ".cand.txt", "rb") as fc, open(pre + ".ways.txt", "rb") as fw, \
            open("%s/part_%05d.cand.txt.tmp" % (odir, b), "wb") as kc, open("%s/part_%05d.ways.txt.tmp" % (odir, b), "wb") as kw:
        for lc in fc:
            lw = fw.readline()
            vc, vw = lc.split(), lw.split()
            if not vw or vc[0] != vw[0]:
                raise RuntimeError("candidate and way lines are out of step in bucket %d" % b)
            hc = int.from_bytes(hashlib.sha256(lc.rstrip(b"\n")).digest()[:16], "big")
            hw = int.from_bytes(hashlib.sha256(lw.rstrip(b"\n")).digest()[:16], "big")
            kk = vw[1].decode()
            tau = int(vc[3])
            big = int(vc[1]) < 0
            nc += 1
            dc = (dc + hc) & M
            dw = (dw + hw) & M
            hist_all[kk] = hist_all.get(kk, 0) + 1
            if tau >= 3 or big:
                nc3 += 1
                dc3 = (dc3 + hc) & M
                dw3 = (dw3 + hw) & M
                hist3[kk] = hist3.get(kk, 0) + 1
            if tau >= 3 or big or int(kk) >= 8:
                kc.write(lc)
                kw.write(lw)
                kept += 1
            if int(kk) >= m:
                top.append(vw[0].decode())
            if int(kk) >= 9:
                nine.append(lw.decode().strip())
        if fw.readline():
            raise RuntimeError("more way lines than candidates in bucket %d" % b)
    if nc != cs["candidates"]:
        raise RuntimeError("line counts differ in bucket %d" % b)
    for ext in ("cand", "ways"):
        os.replace("%s/part_%05d.%s.txt.tmp" % (odir, b, ext), "%s/part_%05d.%s.txt" % (odir, b, ext))
    rec = dict(run=run, b=b, thr=thr, counters=cs, pairs_per_number=hp, seen_ways=hv, tau=ht, ways=hist_all, ways_tau3=hist3, top=top, nine=nine[:5000],
               cand_digest=str(dc), ways_digest=str(dw), cand3=nc3, cand_digest3=str(dc3), ways_digest3=str(dw3), fp=fp, records=exp // RECORD,
               load_s=round(load_s, 1), merge_s=round(merge_s, 1), ways_s=round(ways_s, 1), files=len(todo), kept_lines=kept, keep_rule="tau>=3 or big or ways>=8")
    with open(pj + ".tmp", "w") as f:
        json.dump(rec, f)
    os.replace(pj + ".tmp", pj)
    try:
        dat.commit()
    except Exception:
        os.sync()
    shutil.rmtree(t, ignore_errors=True)
    return {"b": b, "records": exp // RECORD, "numbers": cs["numbers"], "candidates": nc, "cand3": nc3, "top": top[:5],
            "load_s": round(load_s, 1), "merge_s": round(merge_s, 1), "ways_s": round(ways_s, 1)}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=3600, restrict_modal_access=True)
def finish_count(run, thr):
    import os, json, time
    from concurrent.futures import ThreadPoolExecutor
    try:
        dat.reload()
    except Exception:
        pass
    cfg, plan = _run(run)
    NB = int(cfg["NB"])
    m = int(cfg["m"])
    N = int(cfg["N"])
    odir = "/d/%s/count_t%d" % (run, thr)

    def rd(b):
        try:
            return json.load(open("%s/part_%05d.json" % (odir, b)))
        except Exception:
            return None
    with ThreadPoolExecutor(32) as ex:
        recs = list(ex.map(rd, range(NB)))
    missing = [b for b, r in enumerate(recs) if r is None]
    if missing:
        return {"run": run, "thr": thr, "missing": len(missing), "missing_first": missing[:20]}
    tot = {}
    for r in recs:
        for k2, v2 in r["counters"].items():
            tot[k2] = max(tot.get(k2, 0), v2) if k2 == "max_seen_ways" else tot.get(k2, 0) + v2

    def addh(name):
        h = {}
        for r in recs:
            for k2, v2 in r[name].items():
                h[k2] = h.get(k2, 0) + v2
        return {k2: h[k2] for k2 in sorted(h, key=int)}
    M = (1 << 128) - 1
    M64 = (1 << 64) - 1
    top = sorted(int(x) for r in recs for x in r["top"])
    fp = {"n": 0, "s1": 0, "s2": 0, "x": 0}
    for r in recs:
        fp["n"] += r["fp"]["n"]
        fp["s1"] = (fp["s1"] + r["fp"]["s1"]) & M64
        fp["s2"] = (fp["s2"] + r["fp"]["s2"]) & M64
        fp["x"] ^= r["fp"]["x"]
    audit = json.load(open("/d/%s/audit.json" % run))
    if top == [N]:
        verdict = "CONFIRMED: %d is the only number up to itself with %d or more ways, so it is Cabtaxi(%d)" % (N, m, m)
    elif top and min(top) < N:
        verdict = "SMALLER NUMBER FOUND: %d has %d or more ways" % (min(top), m)
    else:
        verdict = "CONTROL FAILED: the scan did not flag N itself; the result is OPEN"
    out = dict(run=run, m=m, N=str(N), r=cfg["r"], K=cfg["K"], THR=thr, records=tot["records_read"], unique_records=tot["unique_records"],
               numbers_seen=tot["numbers"], candidates=tot["candidates"], candidates_tau3=sum(r["cand3"] for r in recs), big_groups=tot["big_groups"],
               bad_records=tot["bad_records"], max_seen_ways=tot["max_seen_ways"], exact_way_histogram=addh("ways"), exact_way_histogram_tau3=addh("ways_tau3"),
               pairs_per_number=addh("pairs_per_number"), seen_ways_per_number=addh("seen_ways"), cover_number_histogram=addh("tau"),
               at_least_m=[str(x) for x in top], verdict=verdict,
               cand_digest="%032x" % (sum(int(r["cand_digest"]) for r in recs) & M), ways_digest="%032x" % (sum(int(r["ways_digest"]) for r in recs) & M),
               cand_digest_tau3="%032x" % (sum(int(r["cand_digest3"]) for r in recs) & M), ways_digest_tau3="%032x" % (sum(int(r["ways_digest3"]) for r in recs) & M),
               fp=fp, scan_fp=audit["fp"], records_conserved=(fp == audit["fp"]), nine_plus=sum(len(r["nine"]) for r in recs),
               load_s=round(sum(r["load_s"] for r in recs), 1), merge_s=round(sum(r["merge_s"] for r in recs), 1), ways_s=round(sum(r["ways_s"] for r in recs), 1),
               time=time.strftime("%Y-%m-%d %H:%M:%S"))
    with open(odir + "/result.json", "w") as f:
        json.dump(out, f, indent=1)
    try:
        dat.commit()
    except Exception:
        os.sync()
    return out


# ---------------------------------------------------------------- status file for the dashboard (written every minute)
RUN_ORDER = ["m8", "m9", "m10", "m11", "m12"]
STATUS_REF = {
    "m8": {"records": 4274416, "numbers": 3767355, "cand3": 12566, "ways3": {"4": 10572, "5": 1744, "6": 224, "7": 25, "8": 1}},
    "m9": {"records": 129063177, "numbers": 117908633, "cand3": 224508, "ways3": {"4": 188516, "5": 31192, "6": 4227, "7": 528, "8": 44, "9": 1},
           "cand_digest3": "0528c400d8cb22e81712b54b38abcb63", "ways_digest3": "dceda8f76692dbbea5fe48660cb4568d"},
}
AWS_PLAN_SHA = {"m8": "a08fd3889c4dec8defcff3bf3fa87518cec2cbf66df7042e904256d0e452941c",
                "m9": "d1258337179cbef0c9d73a623b9de7ed7bb1f2a8dabe257c2055f863759aca31",
                "m11": "6ddee859c717f0c2df995e2fcc7b3ef64ccebd5d0981601b2a3c5a9cd8e83115"}
AWS_BITMAP_SHA = {"m9": "94bcfc899cbde65913cf71de831d9705754c04a72b5c989d3f502e7713f748d2",
                  "m11": "2b52d3def9386abfdb46635f758ca5f6c2149b30516cb9784cd36b94c45a6c7a"}
THREAD_HOUR_USD = 0.0553
OVERHEAD = 1.15


def _plan_rows(run, cfg, plan):
    # rows of the search in every chunk, exact; kept in a file
    import os, json
    p = "/d/%s/plan_rows.json" % run
    n = len(plan["jobs"])
    try:
        v = json.load(open(p))
        if len(v) == n:
            return v, False
    except Exception:
        pass
    K, Dmax = int(cfg["K"]), int(cfg["Dmax"])
    out = []
    for alo, ahi, dlo, dhi in plan["jobs"]:
        if alo == ahi:
            out.append(max(0, min(K // alo, Dmax, dhi) - dlo + 1))
        else:
            tot = 0
            A = alo
            while A <= ahi:
                q = K // A
                A2 = min(ahi, K // q)
                tot += (A2 - A + 1) * min(q, Dmax)
                A = A2 + 1
            out.append(tot)
    if sum(out) != int(cfg["raw_total"]):
        return None, False
    os.makedirs("/d/%s" % run, exist_ok=True)
    with open(p + ".tmp", "w") as f:
        json.dump(out, f, separators=(",", ":"))
    os.replace(p + ".tmp", p)
    return out, True


def _status():
    import os, json, time, calendar, statistics
    from concurrent.futures import ThreadPoolExecutor
    for v in (src, dat):
        try:
            v.reload()
        except Exception:
            pass
    now = time.time()
    iso = lambda t: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))
    os.makedirs("/s/status", exist_ok=True)
    try:
        notes = json.load(open("/s/status/notes.json"))
    except Exception:
        notes = {}
    COLS = ["id", "sec", "value", "text", "order", "label", "result", "state", "note", "t", "closed", "inflight", "bin", "a_to", "rows_typ", "pct_closed", "n"]
    rows = []

    def add(**kw):
        rows.append([kw.get(c) for c in COLS])

    def fact(i, value=None, text=None):
        add(id=i, sec="fact", value=value, text=text)
    checks = []

    def check(order, label, result, state, note=""):
        checks.append(dict(order=order, label=label, result=result, state=state, note=note))
    sp = notes.get("spend", {})
    try:
        sp_at = calendar.timegm(time.strptime(sp["at"], "%Y-%m-%dT%H:%M:%SZ"))
    except Exception:
        sp_at = 0
    dirty = False
    S = {}
    for run in RUN_ORDER:
        k = "/s/kit/" + run
        if not os.path.exists(k + "/plan.sha256"):
            fact(run + ".state", text="waiting")
            continue
        cfg = json.load(open(k + "/config.json"))
        plan = json.load(open(k + "/plan.json"))
        n = len(plan["jobs"])
        closed, started = set(), set()
        for base, ext, st in (("/d/%s/done" % run, ".json", closed), ("/d/%s/live" % run, ".start", started)):
            if os.path.isdir(base):
                for sub in os.listdir(base):
                    for fn in os.listdir(base + "/" + sub):
                        if fn.startswith("c_") and fn.endswith(ext) and len(fn) == 8 + len(ext):
                            st.add(int(fn[2:8]))
        cpath = "/d/%s/status_cache.json" % run
        try:
            cache = {int(a): b for a, b in json.load(open(cpath)).items()}
        except Exception:
            cache = {}
        new = sorted(closed - set(cache))
        live_s = 0.0
        for i in started - closed:
            try:
                live_s += max(0.0, now - float(open("/d/%s/live/%03d/c_%06d.start" % (run, i // 1000, i)).read()))
            except Exception:
                pass

        def rd(i, run=run):
            try:
                d = json.load(open("/d/%s/done/%03d/c_%06d.json" % (run, i // 1000, i)))
                if d.get("rc") != 0:
                    return i, None
                return i, [d["t_end"], d["wall_s"], d["bytes"] // RECORD, d["counters"]["raw_pairs"]]
            except Exception:
                return i, None
        if new:
            with ThreadPoolExecutor(48) as ex:
                for i, v in ex.map(rd, new):
                    if v:
                        cache[i] = v
            with open(cpath + ".tmp", "w") as f:
                json.dump(cache, f, separators=(",", ":"))
            os.replace(cpath + ".tmp", cpath)
            dirty = True
        prow, wrote = _plan_rows(run, cfg, plan)
        dirty = dirty or wrote
        done = [i for i in cache if i < n]
        nclosed = len(done)
        inflight = len([i for i in started if i not in cache])
        records = sum(cache[i][2] for i in done)
        raw_done = sum(cache[i][3] for i in done)
        thread_s = sum(cache[i][1] for i in done)
        bad = sum(1 for i in done if cache[i][3] != prow[i]) if prow else None
        est = plan["est_seconds"]
        rem = sum(est[i] for i in range(n) if i not in cache)
        recent = [i for i in done if cache[i][0] >= now - 600]
        rate_est = sum(est[i] for i in recent) / 600.0
        eta_min = (rem / rate_est / 60.0) if (rate_est > 0 and rem > 0) else None
        audit = None
        try:
            audit = json.load(open("/d/%s/audit.json" % run))
        except Exception:
            pass
        res = None
        for thr in (2, 3):
            try:
                res = json.load(open("/d/%s/count_t%d/result.json" % (run, thr)))
                break
            except Exception:
                pass
        if res is not None:
            state = "confirmed" if res["verdict"].startswith("CONFIRMED") else "problem"
        elif audit and audit.get("covered_ok") and nclosed == n:
            state = "scanned"
        elif nclosed or started:
            state = "scanning"
        else:
            state = "planned"
        m = int(cfg["m"])
        result, same = "", None
        if res is not None:
            tops = res.get("at_least_m", [])
            result = ("Only %s has %d ways." % (tops[0], m)) if state == "confirmed" else res["verdict"]
            ref = STATUS_REF.get(run)
            if ref:
                same = (res["records"] == ref["records"] and res["numbers_seen"] == ref["numbers"] and res["candidates_tau3"] == ref["cand3"]
                        and res["exact_way_histogram_tau3"] == ref["ways3"]
                        and ("cand_digest3" not in ref or (res["cand_digest_tau3"] == ref["cand_digest3"] and res["ways_digest_tau3"] == ref["ways_digest3"])))
                result += " Same counts as the AWS run." if same else " DIFFERS from the AWS run."
        raw_total = int(cfg["raw_total"])
        fact(run + ".state", text=state)
        fact(run + ".jobs", value=n)
        fact(run + ".closed", value=nclosed)
        fact(run + ".inflight", value=inflight)
        fact(run + ".pct_chunks", value=round(100.0 * nclosed / n, 1))
        fact(run + ".raw_total", value=raw_total)
        fact(run + ".raw_done", value=raw_done)
        fact(run + ".pct_rows", value=round(100.0 * raw_done / raw_total, 2))
        fact(run + ".records", value=records)
        fact(run + ".gb", value=round(records * RECORD / 1e9, 2))
        fact(run + ".thread_hours", value=round(thread_s / 3600.0, 2))
        fact(run + ".K", value=int(cfg["K"]))
        fact(run + ".result", text=result)
        fact(run + ".rate", value=round(len(recent) / 10.0, 1))
        if eta_min is not None:
            fact(run + ".eta_min", value=int(round(eta_min)))
            fact(run + ".finish", text=iso(now + 60 * eta_min))
        S[run] = dict(cfg=cfg, plan=plan, n=n, cache=cache, prow=prow, nclosed=nclosed, inflight=inflight, records=records, raw_done=raw_done, bad=bad,
                      audit=audit, res=res, state=state, same=same, m=m,
                      spend_s=sum(cache[i][1] for i in done if cache[i][0] > sp_at) + live_s)
    inflight_all = sum(s["inflight"] for s in S.values())
    fact("inflight", value=inflight_all)
    fact("cap", value=notes.get("cap"))
    fact("stage", text=notes.get("stage", ""))
    base = float(sp.get("metered", 0.0))
    extra = sum(s["spend_s"] for s in S.values()) / 3600.0 * THREAD_HOUR_USD * OVERHEAD
    fact("spend.metered", value=round(base, 2))
    fact("spend.metered_at", text=sp.get("at"))
    fact("spend.estimate", value=round(base + extra, 2))
    stop_usd = float(notes.get("stop_usd", 400))
    brake_usd = float(notes.get("brake_usd", 0.85 * stop_usd))
    fact("spend.stop", value=stop_usd)
    fact("spend.brake", value=round(brake_usd, 2))
    braked = os.path.exists("/d/STOP")
    if base + extra >= brake_usd and not braked:
        with open("/d/STOP", "w") as f:
            f.write("spend estimate %.2f passed the brake %.2f at %s" % (base + extra, brake_usd, iso(now)))
        braked = True
        dirty = True
    fact("brake", text=("ON: new chunks are refused" if braked else "off"))
    aws = notes.get("aws", {})
    for key in ("closed", "jobs", "compared", "equal", "different", "records"):
        if aws.get(key) is not None:
            fact("aws." + key, value=aws[key])
    if aws.get("at"):
        fact("aws.at", text=aws["at"])
    nf = lambda v: format(v, ",")
    for run in ("m11",):
        if run in S:
            ok = _sha("/s/kit/%s/plan.json" % run) == AWS_PLAN_SHA[run]
            check(10, "The plan for Cabtaxi(11) rebuilt on Modal is the AWS plan", "%s chunks, same checksum" % nf(S[run]["n"]) if ok else "checksums differ", "pass" if ok else "fail",
                  "Same rows, same chunk borders, so any chunk can be compared between the two platforms.")
            ok = S[run]["cfg"].get("bitmap_sha256") == AWS_BITMAP_SHA[run]
            check(11, "The lookup table the scanner uses is the same file as on AWS", "%s bytes, same checksum" % nf(S[run]["cfg"].get("bitmap_bytes", 0)) if ok else "checksums differ",
                  "pass" if ok else "fail", "")
    for run, order, name in (("m8", 20, "Cabtaxi(8)"), ("m9", 30, "Cabtaxi(9)"), ("m10", 40, "Cabtaxi(10)")):
        label = "%s re-proved on Modal from scratch" % name
        if run not in S:
            check(order, label, "Not started", "waiting", "")
            continue
        s = S[run]
        if s["res"] is None:
            check(order, label, "%s of %s chunks closed" % (nf(s["nclosed"]), nf(s["n"])), "running" if s["state"] in ("scanning", "scanned") else "waiting", "")
            continue
        r = s["res"]
        good = s["state"] == "confirmed" and s["same"] is not False and r.get("bad_records", 1) == 0 and r.get("big_groups", 1) == 0
        txt = "%s records, %s candidates, one %d-way number" % (nf(r["records"]), nf(r["candidates_tau3"]), s["m"])
        if s["same"]:
            note = "Equal to the AWS run in records, numbers, candidates, the count of every number of ways" + (" and both fingerprints." if run == "m9" else ".")
        elif s["same"] is None:
            note = "The answer is the published one; this size was never run on AWS, so there is nothing to compare with."
        else:
            note = ""
        check(order, label, txt, "pass" if good else "fail", note)
    counts = [s["res"] for s in S.values() if s["res"] is not None]
    if counts:
        ok = all(r.get("records_conserved") for r in counts)
        check(50, "No record lost or changed between the scan and the count", "%d of %d counts conserve an order-free fingerprint of every record" % (sum(1 for r in counts if r.get("records_conserved")), len(counts)),
              "pass" if ok else "fail", "")
    tested = sum(s["nclosed"] for s in S.values() if s["bad"] is not None)
    badn = sum(s["bad"] for s in S.values() if s["bad"] is not None)
    if tested:
        active = any(s["state"] == "scanning" for s in S.values())
        check(60, "Every closed chunk covered exactly the rows the plan gives it", "%s chunks checked, %s wrong" % (nf(tested), nf(badn)),
              "fail" if badn else ("running" if active else "pass"), "The scanner counts the rows it walks; the count must equal the plan's, chunk by chunk.")
    if "m11" in S:
        s = S["m11"]
        if s["audit"] and s["audit"].get("covered_ok"):
            check(80, "Cabtaxi(11): every chunk closed once and the rows add up to the total", "%s rows" % nf(s["raw_done"]), "pass", "")
        else:
            check(80, "Cabtaxi(11): every chunk closed once and the rows add up to the total", "%s of %s chunks closed" % (nf(s["nclosed"]), nf(s["n"])),
                  "running" if s["nclosed"] else "waiting", "")
        if s["res"] is not None:
            check(90, "Cabtaxi(11): only the known number has 11 ways", s["res"]["verdict"][:120], "pass" if s["state"] == "confirmed" else "fail", "")
        else:
            check(90, "Cabtaxi(11): only the known number has 11 ways", "After the scan", "waiting", "")
    for c in notes.get("checks", []):
        check(c.get("order", 99), c.get("label", ""), c.get("result", ""), c.get("state", "waiting"), c.get("note", ""))
    checks.sort(key=lambda c: c["order"])
    for j, c in enumerate(checks):
        add(id="check:%02d" % j, sec="check", order=j, label=c["label"], result=c["result"], state=c["state"], note=c["note"])
    for st in ("pass", "fail", "running", "waiting"):
        fact("checks." + st, value=sum(1 for c in checks if c["state"] == st))
    hpath = "/s/status/history.json"
    try:
        hist = json.load(open(hpath))
    except Exception:
        hist = []
    c11 = S["m11"]["nclosed"] if "m11" in S else 0
    call = sum(s["nclosed"] for s in S.values())
    if not hist or hist[-1][1] != c11 or hist[-1][2] != inflight_all or hist[-1][3] != call:
        hist.append([int(now), c11, inflight_all, call])
        if len(hist) > 240:
            half = len(hist) // 2
            hist = hist[:half:2] + hist[half:]
        with open(hpath + ".tmp", "w") as f:
            json.dump(hist, f, separators=(",", ":"))
        os.replace(hpath + ".tmp", hpath)
    for h in hist:
        add(id="hist:%d" % h[0], sec="hist", t=h[0], closed=h[1], inflight=h[2], n=h[3])
    if "m11" in S and S["m11"]["prow"]:
        s = S["m11"]
        n, prow, cache, jobs = s["n"], s["prow"], s["cache"], s["plan"]["jobs"]
        for b in range(80):
            lo, hi = b * n // 80, (b + 1) * n // 80
            if hi <= lo:
                continue
            add(id="plan:%02d" % b, sec="plan", bin=b, a_to=jobs[hi - 1][1], rows_typ=int(statistics.median(prow[lo:hi])),
                pct_closed=round(100.0 * sum(1 for i in range(lo, hi) if i in cache) / (hi - lo), 1), n=hi - lo)
    fact("updated", text=iso(now))
    obj = {"schema": "cab-status-1", "updated": iso(now), "columns": COLS, "rows": rows}
    with open("/s/status/status.json.tmp", "w") as f:
        json.dump(obj, f, separators=(",", ":"))
    os.replace("/s/status/status.json.tmp", "/s/status/status.json")
    note = "ok"
    try:
        src.commit()
        if dirty:
            dat.commit()
    except Exception as e:
        note = type(e).__name__
    return {"updated": iso(now), "rows": len(rows), "bytes": os.path.getsize("/s/status/status.json"), "inflight": inflight_all, "commit": note,
            "states": {r: s["state"] for r, s in S.items()}, "secs": round(time.time() - now, 1)}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=600, schedule=modal.Period(minutes=1), restrict_modal_access=True)
def status():
    return _status()
