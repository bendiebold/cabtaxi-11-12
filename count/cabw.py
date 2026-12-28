# cabv.py : the second count, separate code (Python and numpy; no line shared with collate2.c or ways2.c).
# Per bucket of a finished run: regroup every record by n, re-check every record exactly, recompute each n's cover number,
# compare counts with the first count's part file, recount the ways of the verdict set with an own factoring, and
# count the ways a third time with no factoring for a sample.
import modal

app = modal.App("cabw")
image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.1.3")
src = modal.Volume.from_name("cab11")
dat = modal.Volume.from_name("cabdata")
VOLS = {"/s": src, "/d": dat}
APPV = "cabv-2"


def _icbrt(v):
    r = int(round(v ** (1 / 3)))
    while (r + 1) ** 3 <= v:
        r += 1
    while r ** 3 > v:
        r -= 1
    return r


def _cover_at_most(pairs, k):
    import itertools
    verts = sorted(set(x for p in pairs for x in p))
    for j in range(1, k + 1):
        for c in itertools.combinations(verts, j):
            cs = set(c)
            if all(p[0] in cs or p[1] in cs for p in pairs):
                return True
    return False


def _cover_number(pairs, cap):
    for k in range(1, cap):
        if _cover_at_most(pairs, k):
            return k
    return cap          # cap means "cap or more"


SMALL = [p for p in range(2, 3000) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)    # deterministic below 3.3e24


def _is_prime(n):
    if n < 2:
        return False
    for p in MR:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _rho(n):
    import math
    if n % 2 == 0:
        return 2
    c = 1
    while True:
        x = y = 2
        g = 1
        while g == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            g = math.gcd(abs(x - y), n)
        if g != n:
            return g
        c += 1


def _factor(n):
    f = {}
    for p in SMALL:
        if p * p > n:
            break
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if _is_prime(m):
            f[m] = f.get(m, 0) + 1
        else:
            d = _rho(m)
            st += [d, m // d]
    return f


def _ways_factoring(n):
    import math
    smax = _icbrt(4 * n)
    divs = [1]
    for p, e in _factor(n).items():
        cur, pk = list(divs), 1
        for _ in range(e):
            pk *= p
            if pk > smax:
                break
            divs += [d * pk for d in cur if d * pk <= smax]
    out = []
    for s in sorted(divs):
        w = 4 * (n // s) - s * s
        if w >= 0 and w % 3 == 0:
            t = math.isqrt(w // 3)
            if 3 * t * t == w:
                out.append((s, t))
    return out


def _ways_search(n):
    import math
    import numpy as np
    smax = _icbrt(4 * n)
    hi, lo = n >> 64, n & (2 ** 64 - 1)
    out = []
    CH = 1 << 22
    for a in range(1, smax + 1, CH):
        s = np.arange(a, min(smax, a + CH - 1) + 1, dtype=np.uint64)
        t32 = np.uint64(1 << 32) % s
        t64 = (t32 * t32) % s
        r = ((np.uint64(hi) % s) * t64 + np.uint64(lo) % s) % s
        for sv in s[r == 0]:
            sv = int(sv)
            w = 4 * (n // sv) - sv * sv
            if w >= 0 and w % 3 == 0:
                t = math.isqrt(w // 3)
                if 3 * t * t == w:
                    out.append((sv, t))
    return out


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=16384, timeout=7200, retries=1, max_containers=64, restrict_modal_access=True)
def verify_bucket(spec):
    import os, json, time, math, struct, random
    import numpy as np
    run, b, thr, sample = spec["run"], int(spec["b"]), int(spec["thr"]), int(spec.get("sample", 2))
    t0 = time.time()
    cfg = json.load(open("/s/kit/%s/config.json" % run))
    njobs = len(json.load(open("/s/kit/%s/plan.json" % run))["jobs"])
    NB, N = int(cfg["NB"]), int(cfg["N"])
    REC = np.dtype([("lo", "<u8"), ("hi", "<u8"), ("s1", "<u4"), ("s2", "<u4")])
    hdr = 32 + 8 * (NB + 1)
    parts, nrec_files = [], 0
    for i in range(njobs):
        fn = "/d/%s/shuf/%03d/c_%06d.bin" % (run, i // 1000, i)
        with open(fn, "rb") as f:
            h = f.read(hdr)
            magic, nb, _z, idx, nrec = struct.unpack("<8sIIQQ", h[:32])
            if magic != b"CABSHUF1" or nb != NB or idx != i:
                raise RuntimeError("bad header in chunk %d" % i)
            cum = struct.unpack("<%dQ" % (NB + 1), h[32:hdr])
            if cum[0] != 0 or cum[NB] != nrec:
                raise RuntimeError("bad offsets in chunk %d" % i)
            cnt = cum[b + 1] - cum[b]
            if cnt:
                f.seek(hdr + 24 * cum[b])
                buf = f.read(24 * cnt)
                if len(buf) != 24 * cnt:
                    raise RuntimeError("short read in chunk %d" % i)
                parts.append(np.frombuffer(buf, dtype=REC))
                nrec_files += cnt
    a = np.concatenate(parts) if parts else np.zeros(0, dtype=REC)
    del parts
    t_load = time.time() - t0
    kept = len(a)
    a = a[np.lexsort((a["s2"], a["s1"], a["lo"], a["hi"]))]
    same = (a["hi"][1:] == a["hi"][:-1]) & (a["lo"][1:] == a["lo"][:-1])
    dup = same & (a["s1"][1:] == a["s1"][:-1]) & (a["s2"][1:] == a["s2"][:-1])
    a = a[np.concatenate(([True], ~dup))]
    newn = np.concatenate(([True], (a["hi"][1:] != a["hi"][:-1]) | (a["lo"][1:] != a["lo"][:-1])))
    starts = np.flatnonzero(newn)
    sizes = np.diff(np.concatenate((starts, [len(a)])))
    t_sort = time.time() - t0 - t_load
    hi, lo, s1, s2 = a["hi"], a["lo"], a["s1"], a["s2"]
    cover_hist, bad, n_cand, verdict = {}, 0, 0, []
    CAP = 12
    for i in np.flatnonzero(sizes >= 2):
        st, en = int(starts[i]), int(starts[i]) + int(sizes[i])
        n = (int(hi[st]) << 64) | int(lo[st])
        pairs = [(int(s1[k]), int(s2[k])) for k in range(st, en)]
        for p, q in pairs:
            if not (p > q >= 1) or n > N:
                bad += 1
            for s in (p, q):
                if n % s:
                    bad += 1
                    continue
                w = 4 * (n // s) - s * s
                if w < 0 or w % 3 or 3 * math.isqrt(w // 3) ** 2 != w:
                    bad += 1
        if _cover_at_most(pairs, thr - 1):
            continue
        n_cand += 1
        c = 2 if _cover_at_most(pairs, 2) else _cover_number(pairs, CAP)
        cover_hist[c] = cover_hist.get(c, 0) + 1
        if c >= 3:
            verdict.append(n)
    numbers = int(len(starts))
    one = numbers - int((sizes >= 2).sum())
    t_group = time.time() - t0 - t_load - t_sort
    pj = json.load(open("/d/%s/count_t%d/part_%05d.json" % (run, thr, b)))
    kit_lines = {}
    with open("/d/%s/count_t%d/part_%05d.cand.txt" % (run, thr, b)) as fc, open("/d/%s/count_t%d/part_%05d.ways.txt" % (run, thr, b)) as fw:
        for lc in fc:
            lw = fw.readline()
            vc, vw = lc.split(), lw.split()
            tau, big, k = int(vc[3]), int(vc[1]) < 0, int(vw[1])
            if tau >= 3 or big or k >= 8:
                kit_lines[int(vw[0])] = (tau, [(int(vw[2 + 2 * j]), int(vw[3 + 2 * j])) for j in range(k)])
    kit_tau3 = {n for n, (tau, _) in kit_lines.items() if tau >= 3}
    vset = set(verdict)
    set_equal = (vset == kit_tau3)
    check_set = sorted(vset | set(n for n, (tau, w) in kit_lines.items() if len(w) >= 8))
    differ, my_hist, top = [], {}, []
    for n in check_set:
        mine = _ways_factoring(n)
        my_hist[len(mine)] = my_hist.get(len(mine), 0) + 1
        if len(mine) >= 10:
            top.append([str(n), len(mine)])
        if n not in kit_lines or kit_lines[n][1] != mine:
            differ.append(str(n))
    t_ways = time.time() - t0 - t_load - t_sort - t_group
    rng = random.Random(1000 + b)
    pick = rng.sample(check_set, min(sample, len(check_set))) + [int(x[0]) for x in top]
    srch_differ = [str(n) for n in dict.fromkeys(pick) if _ways_search(n) != _ways_factoring(n)]
    kc = pj["counters"]
    counts_equal = dict(records=(pj["records"] == kept), numbers=(kc.get("numbers") == numbers),
                        candidates=(kc.get("candidates") == n_cand), cand3=(pj.get("cand3") == len(vset)))
    rec = dict(app=APPV, run=run, b=b, thr=thr, records=kept, unique=int(len(a)), numbers=numbers, one_pair_numbers=one,
               candidates=n_cand, cover_hist={str(k): v for k, v in sorted(cover_hist.items())}, bad_records=bad,
               verdict_set=len(vset), verdict_set_equal=set_equal, ways_checked=len(check_set), ways_differ=differ[:50],
               ways_differ_n=len(differ), my_ways_hist={str(k): v for k, v in sorted(my_hist.items())}, ten_plus=top,
               searched=len(set(pick)), search_differ=srch_differ, counts_equal=counts_equal,
               kit_tau_hist=pj.get("tau"),
               ok=(bad == 0 and set_equal and not differ and not srch_differ and all(counts_equal.values())),
               secs=dict(load=round(t_load, 1), sort=round(t_sort, 1), group=round(t_group, 1), ways=round(t_ways, 1), total=round(time.time() - t0, 1)))
    od = "/d/%s/verify_t%d" % (run, thr)
    os.makedirs(od, exist_ok=True)
    with open("%s/part_%05d.json.tmp" % (od, b), "w") as f:
        json.dump(rec, f)
    os.replace("%s/part_%05d.json.tmp" % (od, b), "%s/part_%05d.json" % (od, b))
    dat.commit()
    return {k: rec[k] for k in ("b", "ok", "records", "candidates", "verdict_set", "ways_differ_n", "secs")}


cimage = modal.Image.debian_slim(python_version="3.12").apt_install("gcc").pip_install("numpy==2.1.3")


@app.function(image=cimage, volumes=VOLS, cpu=2.0, memory=16384, timeout=10800, retries=1, max_containers=64, restrict_modal_access=True)
def allways_bucket(spec):
    # every candidate (no single sum meets all its pairs) of one bucket: ways counted by waysc.c, an own factoring in C
    import os, json, time, struct, subprocess, hashlib
    import numpy as np
    run, b, thr = spec["run"], int(spec["b"]), 2
    t0 = time.time()
    csrc = "/s/src/waysc.c"
    if hashlib.sha256(open(csrc, "rb").read()).hexdigest() != spec["csha"]:
        raise RuntimeError("waysc.c checksum differs")
    if not os.path.exists("/tmp/waysc"):
        subprocess.run(["gcc", "-O2", "-o", "/tmp/waysc", csrc, "-lm"], check=True)
    cfg = json.load(open("/s/kit/%s/config.json" % run))
    njobs = len(json.load(open("/s/kit/%s/plan.json" % run))["jobs"])
    NB = int(cfg["NB"])
    REC = np.dtype([("lo", "<u8"), ("hi", "<u8"), ("s1", "<u4"), ("s2", "<u4")])
    hdr = 32 + 8 * (NB + 1)
    parts = []
    for i in range(njobs):
        with open("/d/%s/shuf/%03d/c_%06d.bin" % (run, i // 1000, i), "rb") as f:
            h = f.read(hdr)
            magic, nb, _z, idx, nrec = struct.unpack("<8sIIQQ", h[:32])
            if magic != b"CABSHUF1" or nb != NB or idx != i:
                raise RuntimeError("bad header in chunk %d" % i)
            cum = struct.unpack("<%dQ" % (NB + 1), h[32:hdr])
            cnt = cum[b + 1] - cum[b]
            if cnt:
                f.seek(hdr + 24 * cum[b])
                buf = f.read(24 * cnt)
                if len(buf) != 24 * cnt:
                    raise RuntimeError("short read in chunk %d" % i)
                parts.append(np.frombuffer(buf, dtype=REC))
    a = np.concatenate(parts) if parts else np.zeros(0, dtype=REC)
    del parts
    t_load = time.time() - t0
    a = a[np.lexsort((a["s2"], a["s1"], a["lo"], a["hi"]))]
    same = (a["hi"][1:] == a["hi"][:-1]) & (a["lo"][1:] == a["lo"][:-1])
    dup = same & (a["s1"][1:] == a["s1"][:-1]) & (a["s2"][1:] == a["s2"][:-1])
    a = a[np.concatenate(([True], ~dup))]
    newn = np.concatenate(([True], (a["hi"][1:] != a["hi"][:-1]) | (a["lo"][1:] != a["lo"][:-1])))
    starts = np.flatnonzero(newn)
    sizes = np.diff(np.concatenate((starts, [len(a)])))
    s1, s2 = a["s1"], a["s2"]
    keep = []
    for i in np.flatnonzero(sizes >= 2):
        st, en = int(starts[i]), int(starts[i]) + int(sizes[i])
        pairs = [(int(s1[k]), int(s2[k])) for k in range(st, en)]
        if not _cover_at_most(pairs, 1):
            keep.append(st)
    keep = np.array(keep, dtype=np.int64)
    nwin = 0
    for wi, (wlo, whi) in enumerate(spec.get("windows", [])):
        wlo, whi = int(wlo), int(whi)
        lo_hi, lo_lo, hi_hi, hi_lo = wlo >> 64, wlo & (2**64 - 1), whi >> 64, whi & (2**64 - 1)
        ge = (a["hi"] > np.uint64(lo_hi)) | ((a["hi"] == np.uint64(lo_hi)) & (a["lo"] >= np.uint64(lo_lo)))
        le = (a["hi"] < np.uint64(hi_hi)) | ((a["hi"] == np.uint64(hi_hi)) & (a["lo"] <= np.uint64(hi_lo)))
        sel = a[ge & le]
        os.makedirs("/d/%s/windows" % run, exist_ok=True)
        sel.tofile("/d/%s/windows/w%02d_b%05d.bin" % (run, wi, b))
        nwin += len(sel)
    out = np.empty(len(keep), dtype=[("lo", "<u8"), ("hi", "<u8")])
    out["lo"], out["hi"] = a["lo"][keep], a["hi"][keep]
    out.tofile("/tmp/cand_%05d.bin" % b)
    del a
    t_group = time.time() - t0 - t_load
    r = subprocess.run(["/tmp/waysc", "/tmp/cand_%05d.bin" % b], capture_output=True, text=True, check=True)
    os.remove("/tmp/cand_%05d.bin" % b)
    hist, top, done = {}, [], -1
    for ln in r.stdout.splitlines():
        v = ln.split()
        if v[0] == "hist":
            hist[v[1]] = int(v[2])
        elif v[0] == "top":
            top.append(v[1:])
        elif v[0] == "done":
            done = int(v[1])
    pj = json.load(open("/d/%s/count_t%d/part_%05d.json" % (run, thr, b)))
    rec = dict(app=APPV, run=run, b=b, window_records=nwin, candidates=len(keep), counted=done, hist=hist, kit_hist=pj.get("ways"), top=top,
               hist_equal=(hist == pj.get("ways")), cand_equal=(len(keep) == pj["counters"]["candidates"] == done),
               secs=dict(load=round(t_load, 1), group=round(t_group, 1), ways=round(time.time() - t0 - t_load - t_group, 1)))
    rec["ok"] = rec["hist_equal"] and rec["cand_equal"]
    od = "/d/%s/allways_t2" % run
    os.makedirs(od, exist_ok=True)
    with open("%s/part_%05d.json.tmp" % (od, b), "w") as f:
        json.dump(rec, f)
    os.replace("%s/part_%05d.json.tmp" % (od, b), "%s/part_%05d.json" % (od, b))
    dat.commit()
    return {k: rec[k] for k in ("b", "ok", "candidates", "secs")}


@app.function(image=cimage, volumes=VOLS, cpu=1.0, memory=8192, timeout=7200, restrict_modal_access=True)
def plain_window(spec):
    # plain search of every pair of ways in [hi - delta, hi] with win.c (no rows, no lattices); key file on the volume
    import os, subprocess, hashlib
    if hashlib.sha256(open("/s/src/win.c", "rb").read()).hexdigest() != spec["wsha"]:
        raise RuntimeError("win.c checksum differs")
    if not os.path.exists("/tmp/win"):
        subprocess.run(["gcc", "-O2", "-o", "/tmp/win", "/s/src/win.c", "-lm"], check=True)
    out = "/d/%s/windows/key_w%02d.txt" % (spec["run"], spec["wi"])
    os.makedirs(os.path.dirname(out), exist_ok=True)
    r = subprocess.run(["/tmp/win", str(spec["hi"]), str(spec["delta"]), out], capture_output=True, text=True, check=True)
    dat.commit()
    return {"wi": spec["wi"], "msg": r.stderr.strip(), "bytes": os.path.getsize(out)}
