#!/usr/bin/env python3
# ns_by_shape.py : time rs17 on rows of the 12 table with 2e8 .. 2e9 expected points, grouped by B / A, to see how the
# time per lattice point depends on the shape of the row.  Rows are taken from the dry sample (dry3.py).
import sys, os, subprocess, numpy as np, math, json
N = "1796086752557922708257372544"; K = "289433581691"
z = np.load("dry3_s11.npz"); A = z["A"]; d = z["d"]; live = z["live"]; vals = z["vals"]
idx = np.flatnonzero(live); a = A[idx].astype(float); dd = d[idx].astype(float); exp = vals[:, 3]; dry = vals[:, 4] + vals[:, 5]
ok = (exp >= 2e8) & (exp <= 2e9)
ratio = (a + dd) / a
bins = [1, 1.5, 2, 4, 8, 16, 32, 64, 128, 256, 512, 2048, 1e12]
rng = np.random.default_rng(5); pick = []
for lo, hi in zip(bins[:-1], bins[1:]):
    c = np.flatnonzero(ok & (ratio >= lo) & (ratio < hi))
    rows = {}
    for j in c: rows[(int(a[j]), int(dd[j]))] = j            # one entry per distinct row
    c = np.array(sorted(rows.values()))
    if len(c): pick += list(rng.choice(c, size=min(7, len(c)), replace=False))
rows = sorted({(int(a[j]), int(dd[j])) for j in pick})
open("/tmp/nbs_rows.txt", "w").write("".join("%d %d\n" % r for r in rows))
p = subprocess.run(["./rs17", "rows", N, "/tmp/nbs_out.txt", K, "/tmp/nbs_rows.txt", "22"], capture_output=True, text=True, env=dict(os.environ, RS_CANON="1", RS_PMAXBITS="24"))
assert p.returncode == 0, p.stderr[-300:]
os.remove("/tmp/nbs_out.txt")
T = {}
for line in p.stdout.splitlines():
    if line.startswith("row "):
        v = line.split(); T[(int(v[1]), int(v[2]))] = (float(v[14]) + float(v[16]), int(v[10]))
out = []
for j in pick:
    r = (int(a[j]), int(dd[j])); t, pts = T[r]
    out.append((ratio[j], r[0], r[1], exp[j], pts, t, dry[j]))
out.sort()
res = []
for lo, hi in zip(bins[:-1], bins[1:]):
    g = [o for o in out if lo <= o[0] < hi]
    if not g: continue
    ns = [(o[5] - 1.707 * o[6]) / o[3] * 1e9 for o in g]
    print("B/A %7.1f .. %-9.1f rows %d  ns per expected point: median %.2f  min %.2f  max %.2f   (points actual/expected %.2f)" % (lo, hi, len(g), float(np.median(ns)), min(ns), max(ns), sum(o[4] for o in g) / sum(o[3] for o in g)))
    res.append([lo, hi, float(np.median(ns))])
json.dump({"bins": res, "rows": [[float(x) for x in o] for o in out]}, open("ns_by_shape.json", "w"))
