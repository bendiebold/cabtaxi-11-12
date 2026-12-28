#!/usr/bin/env python3
"""mc_box_density.py : Monte Carlo of the real density of a diagonal cubic surface a x^3 + b y^3 + c z^3 + d t^3 = 0 in the box
|x|, |y|, |z|, |t| <= 1.  No formula goes into it.  Needs numpy.

    python3 mc_box_density.py 1 1 1 1 [seconds]       the Fermat cubic (about 4 minutes for 4.5e9 points on one core)
    python3 mc_box_density.py 1 1 7 7 [seconds]

The real density is (1/2) * (the density at 0 of F = a x^3 + b y^3 + c z^3 + d t^3 for Lebesgue measure on the box).  Near 0 that
density has a cusp, density(u) * 8 = g0 - k |u|^(1/3), so the program counts the points with |F| in four disjoint shells and fits
g0 and k.  g0 is the real density.
"""
import sys, time
import numpy as np

coef = np.array([float(v) for v in sys.argv[1:5]])
seconds = float(sys.argv[5]) if len(sys.argv) > 5 else 220.0
scale = float(np.min(np.abs(coef))) * 4 if coef.max() > 1 else 1.0          # wider shells when the coefficients are larger
rng = np.random.default_rng(20261227)
sh = np.array([0.0, 2.5e-4, 5e-4, 1e-3, 2e-3]) * scale
cnt = np.zeros(4, dtype=np.int64); N = 0; t0 = time.time()
while time.time() - t0 < seconds:
    x = rng.random((5_000_000, 4), dtype=np.float32) * 2 - 1
    a = np.abs(((x * x * x).astype(np.float64) * coef).sum(axis=1))
    a = a[a < sh[-1]]
    cnt += np.histogram(a, bins=sh)[0]; N += 5_000_000
print("coefficients %s; points %.3e in %.0f s; counts in the shells %s" % (coef.tolist(), N, time.time() - t0, cnt.tolist()))
# expected count in the shell [e1, e2): N * 2 * ( g0 (e2 - e1) - (3/4) k (e2^(4/3) - e1^(4/3)) ) / 8
A = np.array([[2 * (e2 - e1) / 8, -2 * 0.75 * (e2 ** (4 / 3) - e1 ** (4 / 3)) / 8] for e1, e2 in zip(sh[:-1], sh[1:])]) * N
w = 1 / cnt
cov = np.linalg.inv(A.T @ (w[:, None] * A)); beta = cov @ (A.T @ (w * cnt))
chi2 = float((w * (cnt - A @ beta) ** 2).sum())
print("real density g0 = %.4f +- %.4f ; cusp coefficient k = %.3f +- %.3f ; chi^2 = %.2f on 2 degrees of freedom" % (beta[0], np.sqrt(cov[0, 0]), beta[1], np.sqrt(cov[1, 1]), chi2))
