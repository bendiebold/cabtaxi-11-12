#!/usr/bin/env python3
"""kregroup.py : the second count of one range, in Python and numpy (no line shared with kcount.c or ksplit.c).

  regroup(files, workdir, waysc12, topk)   files: the sorted bucket files of one range
It regroups every record by n with numpy's own sort, checks every record exactly (each of its two sums really is the
sum of a way of n: s divides n and (4n/s - s^2)/3 is a square), takes the order-free fingerprint with its own code,
finds for every number its pairs, its seen sums and whether its cover number is at least 2 (no single sum lies in
every pair) and at least 3, writes the candidates with their seen sums for waysc12.c, which counts their ways with
its own factoring, and returns totals that can be compared with what kcount.c printed for the same range.

Arithmetic on n (up to 95 bits) is done on pairs of 64-bit words, exactly; nothing is rounded.
The records of a range are handled in slices of n so that memory stays small.
"""
import os, subprocess, itertools
import numpy as np

REC = np.dtype([("lo", "<u8"), ("hi", "<u8"), ("s1", "<u4"), ("s2", "<u4")])
CAND = np.dtype([("lo", "<u8"), ("hi", "<u8"), ("v", "<u4"), ("pad", "<u4"), ("sum", "<u4", (12,))])
U = np.uint64
M32 = U(0xFFFFFFFF)


def _mix(x):
    x = x ^ (x >> U(30))
    x = x * U(0xBF58476D1CE4E5B9)
    x = x ^ (x >> U(27))
    x = x * U(0x94D049BB133111EB)
    return x ^ (x >> U(31))


def fingerprint(a):
    """[count, sum1, sum2, xor] of an array of records: the numbers fp.c prints."""
    if len(a) == 0:
        return [0, 0, 0, 0]
    with np.errstate(over="ignore"):
        A = _mix(a["lo"] ^ U(0x9E3779B97F4A7C15))
        B = _mix(a["hi"] + U(0xD1B54A32D192ED03))
        C = _mix((a["s1"].astype(U) << U(32)) | a["s2"].astype(U))
        h1 = _mix(A + U(2) * B + U(3) * C)
        h2 = _mix(A ^ (B << U(1)) ^ (C >> U(1)) ^ U(0x632BE59BD9B4E019))
        return [int(len(a)), int(h1.sum(dtype=U)), int(h2.sum(dtype=U)), int(np.bitwise_xor.reduce(h1))]


def _is_way(lo, hi, s):
    """Exact test, for arrays: s >= 1, s divides n = hi*2^64 + lo, and (4n/s - s^2)/3 is a square.  s < 2^32, n < 2^95."""
    s = s.astype(U)
    ok = s > U(0)
    s = np.where(ok, s, U(1))
    with np.errstate(over="ignore"):
        # n / s by long division in 32-bit steps: every partial dividend is below 2^64
        q_hi = hi // s
        r = hi % s
        d1 = (r << U(32)) | (lo >> U(32))
        q1 = d1 // s
        r = d1 % s
        d2 = (r << U(32)) | (lo & M32)
        q2 = d2 // s
        ok &= (d2 % s) == U(0)
        m_lo = (q1 << U(32)) | q2                         # q1 < 2^32 because its dividend is below s * 2^32
        m_hi = q_hi
        # w = 4m - s^2 on two words
        w_hi = (m_hi << U(2)) | (m_lo >> U(62))
        w_lo = m_lo << U(2)
        ss = s * s
        borrow = (w_lo < ss).astype(U)
        nonneg = (w_hi > U(0)) | (w_lo >= ss)
        ok &= nonneg
        w_lo = w_lo - ss
        w_hi = w_hi - borrow
        # w mod 3: 2^64 = 1 (mod 3)
        ok &= ((w_hi % U(3)) + (w_lo % U(3))) % U(3) == U(0)
        # w / 3 on two words, 32 bits at a time
        t_hi = w_hi // U(3)
        r = w_hi % U(3)
        d1 = (r << U(32)) | (w_lo >> U(32))
        a1 = d1 // U(3)
        r = d1 % U(3)
        d2 = (r << U(32)) | (w_lo & M32)
        a2 = d2 // U(3)
        v_lo = (a1 << U(32)) | a2
        v_hi = t_hi                                         # v = w/3 = v_hi*2^64 + v_lo < 2^94
        # t = floor(sqrt(v)) from a float start, corrected exactly; t < 2^47
        vf = v_hi.astype(np.float64) * 18446744073709551616.0 + v_lo.astype(np.float64)
        t = np.sqrt(vf).astype(U)
        # t^2 on two words: t = a*2^24 + b with a, b < 2^24 (t < 2^48)
        def sq(t):
            a = t >> U(24)
            b = t & U(0xFFFFFF)
            aa = a * a                                      # < 2^48, weight 2^48
            ab2 = U(2) * a * b                              # < 2^49, weight 2^24
            bb = b * b                                      # < 2^48
            lo_ = bb + ((ab2 & U(0xFFFFFFFFFF)) << U(24))   # low 40 bits of ab2 shifted: < 2^64, may wrap with bb: handle carry
            c1 = (lo_ < bb).astype(U)
            hi_ = (ab2 >> U(40)) + (aa >> U(16)) + c1
            add = (aa & U(0xFFFF)) << U(48)
            lo2 = lo_ + add
            c2 = (lo2 < lo_).astype(U)
            return hi_ + c2, lo2
        for dt in (0, 1, -1, 2, -2):
            tt = t + U(dt) if dt >= 0 else t - U(-dt)
            sh, sl = sq(tt)
            hit = (sh == v_hi) & (sl == v_lo) & (tt < (U(1) << U(48)))
            if dt == 0:
                found = hit
            else:
                found |= hit
        ok &= found
    return ok


def _cover_at_most(pairs, k):
    verts = sorted(set(x for p in pairs for x in p))
    for j in range(1, k + 1):
        for c in itertools.combinations(verts, j):
            cs = set(c)
            if all(p[0] in cs or p[1] in cs for p in pairs):
                return True
    return False


def _start_waysc(waysc12, path, topk):
    """Starts waysc12 on a candidates file; its output goes to files beside it.  The regrouping goes on meanwhile."""
    fo, fe = open(path + ".out", "w"), open(path + ".err", "w")
    return subprocess.Popen([waysc12, path, str(topk)], stdout=fo, stderr=fe), fo, fe, path


def _finish_waysc(started):
    proc, fo, fe, path = started
    rc = proc.wait()
    fo.close()
    fe.close()
    text = open(path + ".out").read()
    err = open(path + ".err").read()
    for p in (path, path + ".out", path + ".err"):
        os.remove(p)
    if rc:
        raise RuntimeError("waysc12 rc %d: %s" % (rc, err[-300:]))
    if not text.endswith("\n") or "done " not in text:
        raise RuntimeError("waysc12 did not finish its output")
    out = {"hist": {}, "top": [], "big": [], "digest": [0, 0, 0], "done": 0}
    for ln in text.splitlines():
        w = ln.split()
        if w[0] == "hist":
            out["hist"][int(w[1])] = int(w[2])
        elif w[0] == "top":
            out["top"].append(" ".join(w[1:]))
        elif w[0] == "big":
            out["big"].append(w[1])
        elif w[0] == "digest":
            out["digest"] = [int(x) for x in w[1:4]]
        elif w[0] == "done":
            out["done"] = int(w[1])
    return out


def _tkey(lo, hi):
    """n >> 27 as one 64-bit word (n < 2^91): equal n give equal keys, larger n never a smaller key."""
    return (np.asarray(hi, dtype=U) << U(37)) | (np.asarray(lo, dtype=U) >> U(27))


def _lower_bound(mm, key):
    """First index of the sorted file mm whose n >> 27 is >= key."""
    a, b = 0, len(mm)
    while a < b:
        c = (a + b) // 2
        if int(_tkey(mm["lo"][c], mm["hi"][c])) < key:
            a = c + 1
        else:
            b = c
    return a


def regroup(files, workdir, waysc12, topk=9, slice_records=2000000, par=1):
    M = (1 << 64) - 1
    os.makedirs(workdir, exist_ok=True)
    mms = [np.memmap(f, dtype=REC, mode="r") if os.path.getsize(f) else np.zeros(0, dtype=REC) for f in files]
    total = sum(len(m) for m in mms)
    res = {"files": len(files), "records_in": total, "unique_records": 0, "repeats": 0, "numbers": 0, "candidates": 0, "candidates_tau3": 0, "bad_records": 0,
           "not_complete_candidates": 0, "more_than_12_seen": 0,
           "fp_files": [], "fp": [0, 0, 0, 0], "pairs_per_number": {}, "seen_ways_per_number": {}, "ways_all": {}, "ways_tau3": {},
           "digest_all": [0, 0, 0], "digest_tau3": [0, 0, 0], "top": [], "big": [], "max_seen_ways": 0}
    for m in mms:                                           # fingerprint of every input file, with this module's own code
        f = [0, 0, 0, 0]
        for o in range(0, len(m), 1 << 24):
            g = fingerprint(np.asarray(m[o:o + (1 << 24)]))
            f = [f[0] + g[0], (f[1] + g[1]) & M, (f[2] + g[2]) & M, f[3] ^ g[3]]
        res["fp_files"].append(f)
    # slices of n: boundaries from a sample of every file
    stride = max(1, total // 200000)
    samp = np.sort(np.concatenate([_tkey(np.asarray(m["lo"][::stride]), np.asarray(m["hi"][::stride])) for m in mms if len(m)] or [np.zeros(0, dtype=U)]))
    nsl = max(1, -(-total // slice_records))
    bounds = sorted(set(int(samp[len(samp) * k // nsl]) for k in range(1, nsl))) if len(samp) else []
    cuts = [[_lower_bound(m, b) for b in bounds] for m in mms]
    hp, hv = {}, {}

    def add(h, vals):
        u, c = np.unique(vals, return_counts=True)
        for a, b in zip(u.tolist(), c.tolist()):
            h[a] = h.get(a, 0) + b

    pending = []

    def collect(item):
        kind, count, started = item
        w = _finish_waysc(started)
        if w["done"] != count:
            raise RuntimeError("waysc12 counted %d numbers, %d were given" % (w["done"], count))
        if kind == "all":
            for kk, vv in w["hist"].items():
                res["ways_all"][kk] = res["ways_all"].get(kk, 0) + vv
            res["digest_all"] = [(res["digest_all"][0] + w["digest"][0]) & M, (res["digest_all"][1] + w["digest"][1]) & M, res["digest_all"][2] ^ w["digest"][2]]
            res["top"] += w["top"]
            res["big"] += w["big"]
        else:
            for kk, vv in w["hist"].items():
                res["ways_tau3"][kk] = res["ways_tau3"].get(kk, 0) + vv
            res["digest_tau3"] = [(res["digest_tau3"][0] + w["digest"][0]) & M, (res["digest_tau3"][1] + w["digest"][1]) & M, res["digest_tau3"][2] ^ w["digest"][2]]

    for k in range(len(bounds) + 1):
        parts = []
        for m, c in zip(mms, cuts):
            a0 = c[k - 1] if k > 0 else 0
            a1 = c[k] if k < len(bounds) else len(m)
            if a1 > a0:
                parts.append(np.asarray(m[a0:a1]))
        if not parts:
            continue
        a = np.concatenate(parts)
        del parts
        a = a[np.lexsort((a["s2"], a["s1"], a["lo"], a["hi"]))]
        same = (a["hi"][1:] == a["hi"][:-1]) & (a["lo"][1:] == a["lo"][:-1])
        dup = same & (a["s1"][1:] == a["s1"][:-1]) & (a["s2"][1:] == a["s2"][:-1])
        res["repeats"] += int(dup.sum())
        a = a[np.concatenate(([True], ~dup))]
        n = len(a)
        res["unique_records"] += n
        g = fingerprint(a)
        res["fp"] = [res["fp"][0] + g[0], (res["fp"][1] + g[1]) & M, (res["fp"][2] + g[2]) & M, res["fp"][3] ^ g[3]]
        okrec = (a["s1"] > a["s2"]) & (a["s2"] >= 1) & _is_way(a["lo"], a["hi"], a["s1"]) & _is_way(a["lo"], a["hi"], a["s2"])
        res["bad_records"] += int(n - okrec.sum())
        newn = np.concatenate(([True], (a["hi"][1:] != a["hi"][:-1]) | (a["lo"][1:] != a["lo"][:-1])))
        starts = np.flatnonzero(newn)
        ng = len(starts)
        res["numbers"] += ng
        sizes = np.diff(np.concatenate((starts, [n]))).astype(np.int64)
        gid = (np.cumsum(newn, dtype=np.int64) - 1).astype(U)
        keys = np.empty(2 * n, dtype=U)
        keys[:n] = (gid << U(32)) | a["s1"].astype(U)
        keys[n:] = (gid << U(32)) | a["s2"].astype(U)
        keys.sort()
        first = np.concatenate(([True], keys[1:] != keys[:-1]))
        uk = keys[first]                                    # one entry per (number, seen sum)
        deg = np.diff(np.concatenate((np.flatnonzero(first), [2 * n]))).astype(np.int64)        # in how many pairs the sum lies
        ugid = (uk >> U(32)).astype(np.int64)
        usum = (uk & M32).astype(np.uint32)
        del keys, first
        seen = np.bincount(ugid, minlength=ng).astype(np.int64)
        gstart = np.searchsorted(ugid, np.arange(ng))       # every number has at least two entries, so the starts strictly increase
        maxdeg = np.maximum.reduceat(deg, gstart)
        add(hp, sizes)
        add(hv, seen)
        res["max_seen_ways"] = max(res["max_seen_ways"], int(seen.max()))
        cand = maxdeg < sizes                               # no single sum lies in every pair: cover number at least 2
        nc = int(cand.sum())
        res["candidates"] += nc
        if not nc:
            continue
        complete = sizes == seen * (seen - 1) // 2
        tau3 = cand & complete & (seen >= 4)                # a complete graph on v sums has cover number v - 1
        odd = np.flatnonzero(cand & ~complete)
        res["not_complete_candidates"] += len(odd)
        for gi in odd.tolist():                             # the few candidates whose pairs are not all there: decide by trying
            rows = a[starts[gi]:starts[gi] + sizes[gi]]
            pairs = [(int(x), int(y)) for x, y in zip(rows["s1"], rows["s2"])]
            if not _cover_at_most(pairs, 2):
                tau3[gi] = True
        # candidate records for waysc12: n, how many sums seen, the first 12 of them in increasing order
        cidx = np.full(ng, -1, dtype=np.int64)
        cidx[cand] = np.arange(nc)
        rank = np.arange(len(uk), dtype=np.int64) - gstart[ugid]
        rows = cidx[ugid]
        msk = (rows >= 0) & (rank < 12)
        C = np.zeros(nc, dtype=CAND)
        C["lo"] = a["lo"][starts][cand]
        C["hi"] = a["hi"][starts][cand]
        C["v"] = np.minimum(seen[cand], 12)
        C["sum"][rows[msk], rank[msk]] = usum[msk]
        res["more_than_12_seen"] += int((seen[cand] > 12).sum())
        res["candidates_tau3"] += int(tau3.sum())
        p_all = os.path.join(workdir, "cand_%d.bin" % k)
        C.tofile(p_all)
        pending.append(("all", nc, _start_waysc(waysc12, p_all, topk)))
        if tau3.any():
            p3 = os.path.join(workdir, "cand3_%d.bin" % k)
            C3 = C[tau3[cand]]
            C3.tofile(p3)
            pending.append(("tau3", len(C3), _start_waysc(waysc12, p3, 1 << 30)))
        del a
        while len(pending) > 2 * par:                       # the way counter runs beside the regrouping; results are taken in order
            collect(pending.pop(0))
    while pending:
        collect(pending.pop(0))
    res["pairs_per_number"] = {str(k): v for k, v in sorted(hp.items())}
    res["seen_ways_per_number"] = {str(k): v for k, v in sorted(hv.items())}
    res["ways_all"] = {str(k): v for k, v in sorted(res["ways_all"].items())}
    res["ways_tau3"] = {str(k): v for k, v in sorted(res["ways_tau3"].items())}
    res["slices"] = len(bounds) + 1
    return res


def compare(res, first):
    """Differences between this count of a range and the first count's result file (b/JJJJ.json); an empty list means they agree."""
    d = []

    def eq(name, a, b):
        if a != b:
            d.append("%s: second count %s, first count %s" % (name, a, b))

    eq("unique records", res["unique_records"], first["unique_records"])
    eq("repeats", res["repeats"], first["repeats"])
    eq("fingerprint of the records", res["fp"], first["fp"])
    eq("numbers", res["numbers"], first["numbers"])
    eq("candidates", res["candidates"], first["candidates"])
    eq("bad records", res["bad_records"], first["bad_records"])
    H = first["hist"]
    eq("pairs per number", res["pairs_per_number"], H.get("pairs_per_number", {}))
    eq("seen ways per number", res["seen_ways_per_number"], H.get("seen_ways_per_number", {}))
    cv = H.get("cover_number", {})
    eq("numbers with cover number 3 or more", res["candidates_tau3"], sum(v for k, v in cv.items() if int(k) >= 3))
    w = dict(H.get("ways_tau3", {}))
    for k, v in H.get("ways_tau2", {}).items():
        w[k] = w.get(k, 0) + v
    w = {k: w[k] for k in sorted(w, key=int)}
    eq("exact ways of the candidates", res["ways_all"], w)
    eq("exact ways, cover number 3 or more", res["ways_tau3"], {k: v for k, v in sorted(H.get("ways_tau3", {}).items(), key=lambda kv: int(kv[0]))})
    eq("digest of all candidates", res["digest_all"], first["digest_all"])
    eq("digest, cover number 3 or more", res["digest_tau3"], first["digest_tau3"])
    eq("unresolved", len(res["big"]), first.get("big_count", 0))
    # the top lists: first count "n ways tau seen pairs s t s t ...", second count "n ways s t s t ..."
    t1 = sorted((int(x.split()[0]), int(x.split()[1]), tuple(int(y) for y in x.split()[5:])) for x in first["top"])
    t2 = sorted((int(x.split()[0]), int(x.split()[1]), tuple(int(y) for y in x.split()[2:])) for x in res["top"])
    eq("numbers with many ways, with all their ways", t2, t1)
    return d
