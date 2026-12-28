#!/usr/bin/env python3
# split_test.py N K A d k [bin] : run one row whole (rs17) and in k parts (rs18, RS_PART=p/k); compare the record SETS.
import subprocess, sys, os, numpy as np, time
from concurrent.futures import ThreadPoolExecutor
N, K, A, d, k = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
BM = os.environ.get("BM", "norms.bin")
REC = np.dtype([("lo", "<u8"), ("hi", "<u8"), ("s1", "<u4"), ("s2", "<u4")])
T = os.environ.get("TMP", "/tmp")
def run(binname, tag, part=None):
    out = "%s/st_%s_%s_%s_%s.bin" % (T, A, d, tag, N[-6:])
    env = dict(os.environ)
    if part is not None: env["RS_PART"] = "%d/%d" % (part, k)
    if "BMOFF" in os.environ: env["RS_BMOFF"] = os.environ["BMOFF"]
    t0 = time.time()
    p = subprocess.run(["./" + binname, "job", N, out, K, BM, A, A, d, d, "22"], capture_output=True, text=True, env=env)
    if p.returncode != 0: print("FAILED", binname, tag, p.returncode, p.stderr[-300:]); sys.exit(1)
    v = p.stdout.strip().splitlines()[-1].split(); c = dict(zip(v[0::2], v[1::2]))
    a = np.fromfile(out, dtype=REC); os.remove(out)
    return a, c, time.time() - t0
whole, cw, tw = run("rs17", "whole")
with ThreadPoolExecutor(2) as ex:
    parts = list(ex.map(lambda p: run("rs18", "p%d" % p, p), range(k)))
allp = np.concatenate([a for a, _, _ in parts]) if parts else whole[:0]
u = np.unique(allp); w = np.unique(whole)
same = len(u) == len(w) and bool((u == w).all())
pts = sum(int(c["points"]) for _, c, _ in parts)
print("row A %s d %s N ..%s | whole: %d records, %s points, prim new %s repeats %s, %.1fs | %d parts: %d records written, %d distinct, points %d (%s) | part records min %d max %d, part seconds max %.1f | union %s | repeats across parts x%.2f" % (
    A, d, N[-6:], len(whole), cw["points"], cw["prim_new"], cw["prim_repeats"], tw, k, len(allp), len(u), pts,
    "same total" if pts == int(cw["points"]) else "differs by %d" % (pts - int(cw["points"])),
    min(len(a) for a, _, _ in parts), max(len(a) for a, _, _ in parts), max(t for _, _, t in parts),
    "SAME SET" if same else "DIFFERENT (whole %d, union %d)" % (len(w), len(u)), len(allp) / max(1, len(u))))
