#!/usr/bin/env python3
# dry3.py NSAMPLES seed out.npz : importance sample of the Cabtaxi(12) table (as dry_estimate.py), keeping every live sampled row.
# Rows (A, d): A = floor(x), x log-uniform on [1, K+1); d = floor(y), y log-uniform on [1, dmax(A)+1).  Weight = 1 / probability.
# rs17 in dry mode gives, for each live row: systems, divisors, lattices, expected lattice points, set-up seconds.
import sys, math, subprocess, os, numpy as np
N = os.environ.get("N", "1796086752557922708257372544"); K = int(os.environ.get("K", "289433581691")); DMAX = int(os.environ.get("DMAX", "1929578421"))
n = int(sys.argv[1]); seed = int(sys.argv[2]); out = sys.argv[3]
rng = np.random.default_rng(seed)
LK = math.log(K + 1)
A = np.minimum(K, np.floor(np.exp(rng.uniform(0, LK, n))).astype(np.int64))
dm = np.minimum(K // A, DMAX)
d = np.minimum(dm, np.floor(np.exp(rng.uniform(0, 1, n) * np.log(dm + 1.0))).astype(np.int64))
pA = np.where(A < K, np.log((A + 1.0) / A), math.log((K + 1) / K)) / LK
pd = np.log((d + 1.0) / d) / np.log(dm + 1.0)
w = 1.0 / (pA * pd)
g = np.gcd(A, d)
AL = A.tolist(); DL = d.tolist()                        # Python integers: A * 2^31 + d does not fit in 64 bits
ukey = sorted({(a, b) for a, b, gg in zip(AL, DL, g.tolist()) if gg == 1})
rf = "/tmp/dry3_rows_%d.txt" % seed; of = "/tmp/dry3_out_%d.txt" % seed
with open(rf, "w") as f:
    for a, b in ukey: f.write("%d %d\n" % (a, b))
p = subprocess.run([os.environ.get("RSBIN", "./rs17"), "dry", N, of, str(K), rf, "22"], capture_output=True, text=True)
assert p.returncode == 0, p.stderr[-300:]
rows = {}
for line in p.stdout.splitlines():
    if line.startswith("row "):
        v = line.split()
        rows[(int(v[1]), int(v[2]))] = (int(v[4]), int(v[6]), int(v[8]), float(v[12]), float(v[14]), float(v[16]))
live = np.array([(a, b) in rows for a, b in zip(AL, DL)])
vals = np.array([rows[(a, b)] for a, b in zip(AL, DL) if (a, b) in rows], dtype=np.float64).reshape(-1, 6)
np.savez_compressed(out, A=A, d=d, w=w, live=live, vals=vals)
raw = w.sum() / n
print("samples %d, live sampled %d, raw pairs estimate %.4e" % (n, int(live.sum()), raw))
wl = w[live]
print("live rows %.4e  lattices %.4e  expected points %.4e  prep %.0f h  lattice set-up %.0f h (this machine)" % (
    wl.sum() / n, (wl * vals[:, 2]).sum() / n, (wl * vals[:, 3]).sum() / n, (wl * vals[:, 4]).sum() / n / 3600, (wl * vals[:, 5]).sum() / n / 3600))
