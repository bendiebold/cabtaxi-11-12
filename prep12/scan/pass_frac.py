#!/usr/bin/env python3
# pass_frac.py : for heavy rows of the Cabtaxi(12) table, measure on one part of the row (rs18, RS_PART) the time per
# lattice point and the share of points that pass the sum screen, against the shape B / A of the row.
import os, subprocess, numpy as np, math, json, sys, re
N = "1796086752557922708257372544"; K = "289433581691"
hz = np.load("heavy_5e6.npz"); R = hz["rows"]; A = R[:, 0]; d = R[:, 1]; exp = R[:, 5]; rho = (A + d) / A
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
rb = [16, 32, 64, 128, 256, 512, 1024, 2048, 1e9]; eb = [1e8, 1e9, 1e10, 1e11, 1e12, 1e15]
pick = []
for r0, r1 in zip(rb[:-1], rb[1:]):
    for e0, e1 in zip(eb[:-1], eb[1:]):
        c = np.flatnonzero((rho >= r0) & (rho < r1) & (exp >= e0) & (exp < e1))
        if len(c): pick += list(rng.choice(c, size=min(2, len(c)), replace=False))
out = []
for i in pick:
    a, dd, e = int(A[i]), int(d[i]), float(exp[i])
    k = max(1, int(round(e / 3e8))); p = 0 if k == 1 else int(rng.integers(k // 3, 2 * k // 3 + 1))
    open("/tmp/pf_row.txt", "w").write("%d %d\n" % (a, dd))
    env = dict(os.environ, RS_CANON="1", RS_PMAXBITS="24", RS_STAT="1")
    if k > 1: env["RS_PART"] = "%d/%d" % (p, k)
    r = subprocess.run(["./rs18", "rows", N, "/tmp/pf_out.txt", K, "/tmp/pf_row.txt", "22"], capture_output=True, text=True, env=env)
    assert r.returncode == 0, r.stderr[-300:]
    txt = r.stdout + r.stderr
    pts = int(re.search(r" points (\d+)", txt).group(1)); sp = int(re.search(r"sum_pass (\d+)", txt).group(1)); ts = float(re.search(r"lattice_s ([0-9.]+)", txt).group(1))
    out.append([a, dd, (a + dd) / a, e, k, pts, sp, ts])
    print("A %6d d %7d  B/A %8.1f  exp %.2e  part 1/%-6d points %.3e (x k / exp = %.2f)  pass %.4f  ns/pt %.2f" % (a, dd, (a + dd) / a, e, k, pts, pts * k / e, sp / max(1, pts), ts / max(1, pts) * 1e9), flush=True)
json.dump(out, open("pass_frac_%s.json" % (sys.argv[1] if len(sys.argv) > 1 else "7"), "w"))
