#!/usr/bin/env python3
# heavy_region.py X0 out.npz : dry-run (rs17, Cabtaxi(12) limits) every row (A, d) with gcd(A, d) = 1 and (A + d) * d <= X0.
# Keeps every live row: A, d, systems, divisors, lattices, expected points, dry set-up seconds.
import sys, os, subprocess, numpy as np, math
N = "1796086752557922708257372544"; K = 289433581691; DMAX = 1929578421
X0 = int(float(sys.argv[1])); out = sys.argv[2]
rf = "/tmp/hr_rows.txt"; nrows = 0
with open(rf, "w") as f:
    amax = X0 // 1 - 1
    # sorted by A so that the elements of norm A are computed once per A
    dmaxall = int(math.isqrt(X0))
    ds = np.arange(1, dmaxall + 1, dtype=np.int64)
    A = 1
    while True:
        # d with (A + d) d <= X0  <=>  d <= (-A + sqrt(A^2 + 4 X0)) / 2
        dm = int((-A + math.isqrt(A * A + 4 * X0)) // 2)
        while (A + dm + 1) * (dm + 1) <= X0: dm += 1
        while dm >= 1 and (A + dm) * dm > X0: dm -= 1
        if dm < 1: break
        dd = ds[:dm]; dd = dd[np.gcd(dd, A) == 1]
        f.write("".join("%d %d\n" % (A, int(v)) for v in dd)); nrows += len(dd)
        A += 1
print("rows written", nrows, "largest A", A - 1, flush=True)
p = subprocess.run([os.environ.get("RSBIN", "./rs17"), "dry", N, "/tmp/hr_out.txt", str(K), rf, "22"], capture_output=True, text=True)
assert p.returncode == 0, p.stderr[-300:]
R = []
for line in p.stdout.splitlines():
    if line.startswith("row "):
        v = line.split(); R.append((int(v[1]), int(v[2]), int(v[4]), int(v[6]), int(v[8]), float(v[12]), float(v[14]) + float(v[16])))
R = np.array(R, dtype=np.float64)
np.savez_compressed(out, rows=R, X0=X0)
os.remove(rf)
e = R[:, 5]
print("live rows", len(R), "sum of expected points %.4e" % e.sum(), "rows over 3e11: %d (%.3e points), over 1e12: %d, over 1e13: %d, max %.3e at A %d d %d" % (
    (e > 3e11).sum(), e[e > 3e11].sum(), (e > 1e12).sum(), (e > 1e13).sum(), e.max(), R[e.argmax(), 0], R[e.argmax(), 1]))
