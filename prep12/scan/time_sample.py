#!/usr/bin/env python3
# time_sample.py sample.npz N K NROWS seed : run rs17 for real on a random subset of the live rows of a dry sample and
# estimate the processor time of the whole table on this machine.  Rows with more than CAP expected points are not run;
# their time is taken as HEAVY_NS nanoseconds per expected point.
import sys, os, subprocess, numpy as np, math
npz, N, K, nrows, seed = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
CAP = float(os.environ.get("CAP", "3e9")); HEAVY_NS = float(os.environ.get("HEAVY_NS", "1.6"))
z = np.load(npz); A = z["A"]; d = z["d"]; w = z["w"]; live = z["live"]; vals = z["vals"]; n = len(A)
idx = np.flatnonzero(live); exp = vals[:, 3]
light = exp <= CAP
rng = np.random.default_rng(seed)
pick = rng.choice(np.flatnonzero(light), size=min(nrows, int(light.sum())), replace=False)
rows = sorted({(int(A[idx[i]]), int(d[idx[i]])) for i in pick})
rf = "/tmp/ts_rows_%d.txt" % seed
open(rf, "w").write("".join("%d %d\n" % r for r in rows))
env = dict(os.environ, RS_CANON="1", RS_PMAXBITS="24")
p = subprocess.run([os.environ.get("RSBIN", "./rs17"), "rows", N, "/tmp/ts_out_%d.txt" % seed, K, rf, "22"], capture_output=True, text=True, env=env)
assert p.returncode == 0, p.stderr[-300:]
t = {}; pts = {}
for line in p.stdout.splitlines():
    if line.startswith("row "):
        v = line.split(); t[(int(v[1]), int(v[2]))] = float(v[14]) + float(v[16]); pts[(int(v[1]), int(v[2]))] = int(v[10])
os.remove("/tmp/ts_out_%d.txt" % seed)
scale = light.sum() / len(pick)                       # each picked light row stands for this many light sampled rows
tl = np.array([t[(int(A[idx[i]]), int(d[idx[i]]))] for i in pick]); wl = w[idx[pick]]
light_h = (wl * tl).sum() * scale / n / 3600
se = math.sqrt(((wl * tl * scale) ** 2).sum()) / n / 3600
heavy_h = (w[idx[~light]] * exp[~light]).sum() / n * HEAVY_NS * 1e-9 / 3600
dry_h = (w[idx[light]] * (vals[light, 4] + vals[light, 5])).sum() / n / 3600
pl = np.array([pts[(int(A[idx[i]]), int(d[idx[i]]))] for i in pick])
print("%s: ran %d light rows in %.0f s | light rows: %.0f h +- %.0f on this machine (dry set-up of the same rows %.0f h; points actual/expected %.2f) | heavy rows (exp > %.0e): %d sampled, %.3e expected points -> %.0f h at %.1f ns | total %.0f h" % (
    os.path.basename(npz), len(pick), tl.sum(), light_h, se, dry_h, (wl * pl).sum() / max(1.0, (wl * exp[pick]).sum()), CAP, int((~light).sum()), (w[idx[~light]] * exp[~light]).sum() / n, heavy_h, HEAVY_NS, light_h + heavy_h))
np.savez_compressed(os.environ.get("SAVE", "/tmp/ts_last.npz"), pick=pick, t=tl, pts=pl, scale=scale)
# by decade of A
dec = np.floor(np.log10(A[idx])).astype(int)
for k in range(12):
    s = dec[pick] == k
    if s.any(): print("   A 1e%-2d rows run %5d  est %8.1f h  (mean %.3f ms per row)" % (k, int(s.sum()), (wl[s] * tl[s]).sum() * scale / n / 3600, 1e3 * tl[s].mean()))
