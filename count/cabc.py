# cabc.py : census of the records of a row-scan run (app "cabc").
# For every number n that appears in the records of one bucket: pairs found, distinct ways seen, decade of n.
# Below X0 = floor((27 K^9 / 4)^(1/4)) every pair of ways of every n is under the cap (Theorem A in exact form:
# 27 (A d)^9 <= 4 n^4), so there the seen ways are ALL the ways and the pairs must form a complete graph:
# pairs == ways (ways - 1) / 2.  Any other count below X0 would be a pair the scanner missed ("clique test").
import modal

app = modal.App("cabc")
image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.1.3")
src = modal.Volume.from_name("cab11")
dat = modal.Volume.from_name("cabdata")
VOLS = {"/s": src, "/d": dat}
APPV = "cabc-1"
WMAX = 13


def _core(a, X0):
    import numpy as np
    kept = len(a)
    a = a[np.lexsort((a["s2"], a["s1"], a["lo"], a["hi"]))]
    same = (a["hi"][1:] == a["hi"][:-1]) & (a["lo"][1:] == a["lo"][:-1])
    dup = same & (a["s1"][1:] == a["s1"][:-1]) & (a["s2"][1:] == a["s2"][:-1])
    a = a[np.concatenate(([True], ~dup))]
    del same, dup
    nrec = len(a)
    newn = np.concatenate(([True], (a["hi"][1:] != a["hi"][:-1]) | (a["lo"][1:] != a["lo"][:-1])))
    starts = np.flatnonzero(newn)
    ng = len(starts)
    sizes = np.diff(np.concatenate((starts, [nrec]))).astype(np.int64)
    gid = (np.cumsum(newn, dtype=np.int64) - 1).astype(np.uint64)
    del newn
    keys = np.empty(2 * nrec, dtype=np.uint64)
    keys[:nrec] = (gid << np.uint64(32)) | a["s1"].astype(np.uint64)
    keys[nrec:] = (gid << np.uint64(32)) | a["s2"].astype(np.uint64)
    del gid
    keys.sort()
    first = np.concatenate(([True], keys[1:] != keys[:-1]))
    ways = np.bincount((keys[first] >> np.uint64(32)).astype(np.int64), minlength=ng).astype(np.int64)
    del keys, first
    ghi = a["hi"][starts].copy()
    glo = a["lo"][starts].copy()
    del a, starts

    def ge(T):
        Th, Tl = np.uint64(T >> 64), np.uint64(T & ((1 << 64) - 1))
        return (ghi > Th) | ((ghi == Th) & (glo >= Tl))

    dec = np.zeros(ng, dtype=np.int64)
    for d in range(1, 25):
        dec += ge(10**d)
    le = ~ge(X0 + 1)
    clique = sizes == ways * (ways - 1) // 2
    wc = np.minimum(ways, WMAX)

    def table(mask):
        return np.bincount(dec[mask] * (WMAX + 1) + wc[mask], minlength=25 * (WMAX + 1)).reshape(25, WMAX + 1).tolist()

    def psum(mask):
        return np.bincount(dec[mask], weights=sizes[mask].astype(np.float64), minlength=25).astype(np.int64).tolist()

    def nint(i):
        return (int(ghi[i]) << 64) | int(glo[i])

    viol = np.flatnonzero(le & ~clique)
    firsts = {}
    for w in range(2, WMAX + 1):
        m = np.flatnonzero(le & (wc == w))
        if len(m):
            firsts[str(w)] = [str(nint(i)) for i in m[:5]]          # groups are in increasing n
    return {"records_read": int(kept), "records": int(nrec),
            "numbers": int(ng), "numbers_le": int(np.count_nonzero(le)),
            "hist_le": table(le), "hist_gt": table(~le), "pairs_le": psum(le), "pairs_gt": psum(~le),
            "clique_fail_le": int(len(viol)),
            "clique_fail_examples": [[str(nint(i)), int(sizes[i]), int(ways[i])] for i in viol[:20]],
            "nonclique_gt": int(np.count_nonzero(~le & ~clique)), "max_ways": int(ways.max()) if ng else 0,
            "firsts": firsts}


@app.function(image=image, volumes=VOLS, cpu=2.0, memory=20480, timeout=10800, retries=1, max_containers=64, restrict_modal_access=True)
def census_bucket(spec):
    import os, json, time, struct
    from math import isqrt
    import numpy as np
    run, b, K = spec["run"], int(spec["b"]), int(spec["K"])
    out = "/d/%s/census/part_%05d.json" % (run, b)
    if os.path.exists(out) and not spec.get("force"):
        return {"b": b, "skipped": True}
    t0 = time.time()
    cfg = json.load(open("/s/kit/%s/config.json" % run))
    njobs = len(json.load(open("/s/kit/%s/plan.json" % run))["jobs"])
    NB = int(cfg["NB"])
    X0 = isqrt(isqrt(27 * K**9 // 4))
    while 4 * (X0 + 1)**4 <= 27 * K**9:
        X0 += 1
    while 4 * X0**4 > 27 * K**9:
        X0 -= 1
    REC = np.dtype([("lo", "<u8"), ("hi", "<u8"), ("s1", "<u4"), ("s2", "<u4")])
    hdr = 32 + 8 * (NB + 1)
    parts = []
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
    a = np.concatenate(parts) if parts else np.zeros(0, dtype=REC)
    del parts
    t_load = time.time() - t0
    rec = {"appv": APPV, "run": run, "b": b, "K": K, "X0": str(X0)}
    rec.update(_core(a, X0))
    del a
    rec["t_load"] = round(t_load, 1)
    rec["secs"] = round(time.time() - t0, 1)
    od = "/d/%s/census" % run
    os.makedirs(od, exist_ok=True)
    with open(out + ".tmp", "w") as f:
        json.dump(rec, f)
    os.replace(out + ".tmp", out)
    dat.commit()
    return {"b": b, "ok": True, "numbers": rec["numbers"], "clique_fail_le": rec["clique_fail_le"], "secs": rec["secs"]}


@app.function(image=image, volumes=VOLS, cpu=1.0, memory=2048, timeout=900, restrict_modal_access=True)
def census_finish(spec):
    import os, json
    run, NB = spec["run"], int(spec["NB"])
    dat.reload()
    od = "/d/%s/census" % run
    tot = None
    missing, firsts = [], {}
    for b in range(NB):
        fn = "%s/part_%05d.json" % (od, b)
        if not os.path.exists(fn):
            missing.append(b)
            continue
        r = json.load(open(fn))
        if tot is None:
            tot = {k: r[k] for k in ("appv", "run", "K", "X0")}
            for k in ("records_read", "records", "numbers", "numbers_le", "clique_fail_le", "nonclique_gt", "max_ways"):
                tot[k] = 0
            for k in ("hist_le", "hist_gt"):
                tot[k] = [[0] * (WMAX + 1) for _ in range(25)]
            for k in ("pairs_le", "pairs_gt"):
                tot[k] = [0] * 25
            tot["clique_fail_examples"] = []
        for k in ("records_read", "records", "numbers", "numbers_le", "clique_fail_le", "nonclique_gt"):
            tot[k] += r[k]
        tot["max_ways"] = max(tot["max_ways"], r["max_ways"])
        for k in ("hist_le", "hist_gt"):
            for d in range(25):
                for w in range(WMAX + 1):
                    tot[k][d][w] += r[k][d][w]
        for k in ("pairs_le", "pairs_gt"):
            for d in range(25):
                tot[k][d] += r[k][d]
        tot["clique_fail_examples"] = (tot["clique_fail_examples"] + r["clique_fail_examples"])[:20]
        for w, v in r["firsts"].items():
            firsts[w] = sorted(set(firsts.get(w, []) + v), key=int)[:5]
    if tot is None:
        return {"missing": len(missing)}
    tot["firsts"] = firsts
    tot["buckets_done"] = NB - len(missing)
    tot["missing"] = missing[:50]
    if not missing:
        os.makedirs("/s/deliverables", exist_ok=True)
        with open("/s/deliverables/census_%s.json" % run, "w") as f:
            json.dump(tot, f)
        src.commit()
    small = {k: tot[k] for k in ("X0", "records", "numbers", "numbers_le", "clique_fail_le", "nonclique_gt", "max_ways", "buckets_done")}
    small["firsts"] = {w: v[:1] for w, v in firsts.items()}
    return small
