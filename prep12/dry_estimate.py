#!/usr/bin/env python3
# dry_estimate.py NSAMPLES [seed] : unbiased estimate of the totals of the Cabtaxi(12) table by importance sampling.
# Rows (A, d) are drawn with A = floor(x), x log-uniform on [1, K+1), and d = floor(y), y log-uniform on [1, dmax(A)+1).
# The probability of each row is known exactly, so sum(weight * f) / NSAMPLES estimates the sum of f over the table.
# f comes from rs15 in dry mode: live or not, number of lattices, expected number of lattice points, set-up time.
import sys, math, random, subprocess, json, os
N = "1796086752557922708257372544"; K = 289433581691; DMAX = 1929578421; RAW = 6354356065503
n = int(sys.argv[1]); seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
random.seed(seed)
LK = math.log(K + 1)
samples = []
for _ in range(n):
    A = min(K, int(math.exp(random.uniform(0, LK))))
    dm = min(K // A, DMAX)
    d = min(dm, int(math.exp(random.uniform(0, math.log(dm + 1)))))
    pA = math.log((A + 1) / A) / LK if A < K else math.log((K + 1) / K) / LK
    pd = math.log((d + 1) / d) / math.log(dm + 1)
    samples.append((A, d, 1.0 / (pA * pd)))
rows = sorted({(A, d) for A, d, w in samples if math.gcd(A, d) == 1})
rf = "/tmp/dry_rows_%d.txt" % seed; of = "/tmp/dry_out_%d.txt" % seed
with open(rf, "w") as f:
    for A, d in rows: f.write("%d %d\n" % (A, d))
p = subprocess.run([os.environ.get("RSBIN","./rs15"), "dry", N, of, str(K), rf, "22"], capture_output=True, text=True)
assert p.returncode == 0, p.stderr[-300:]
res = {}
for line in p.stdout.splitlines():
    if line.startswith("row "):
        v = line.split()
        res[(int(v[1]), int(v[2]))] = (int(v[8]), float(v[12]), float(v[14]), float(v[16]), int(v[4]), int(v[6]))
tot = {"raw": 0.0, "live": 0.0, "lat": 0.0, "exp": 0.0, "prep": 0.0, "lats": 0.0}
sq = dict.fromkeys(tot, 0.0)
byA = {}
for A, d, w in samples:
    r = res.get((A, d))
    vals = {"raw": w, "live": w if r else 0.0, "lat": w * r[0] if r else 0.0, "exp": w * r[1] if r else 0.0,
            "prep": w * r[2] if r else 0.0, "lats": w * r[3] if r else 0.0}
    k = int(math.log10(A))
    b = byA.setdefault(k, dict.fromkeys(tot, 0.0))
    for q in tot:
        tot[q] += vals[q]; sq[q] += vals[q] ** 2; b[q] += vals[q]
out = {"n": n, "seed": seed, "live_sampled": len(res)}
for q in tot:
    m = tot[q] / n; se = math.sqrt(max(sq[q] / n - m * m, 0) / n)
    out[q] = m; out[q + "_se"] = se
out["byA"] = {str(k): {q: v[q] / n for q in tot} for k, v in sorted(byA.items())}
json.dump(out, open("dry_estimate_%d.json" % seed, "w"), indent=1)
print("samples %d, live rows sampled %d" % (n, len(res)))
print("raw pairs      %.4e +- %.1e   (exact %.4e)" % (out["raw"], out["raw_se"], RAW))
print("live rows      %.4e +- %.1e" % (out["live"], out["live_se"]))
print("lattices       %.4e +- %.1e   (%.0f per live row)" % (out["lat"], out["lat_se"], out["lat"] / out["live"]))
print("expected points %.4e +- %.1e" % (out["exp"], out["exp_se"]))
print("set-up time    %.4e s +- %.1e  = %.0f core-hours on this machine (prep %.0f h, lattices %.0f h)" % (
    out["prep"] + out["lats"], math.hypot(out["prep_se"], out["lats_se"]), (out["prep"] + out["lats"]) / 3600, out["prep"] / 3600, out["lats"] / 3600))
print("by decade of A: decade, live rows, lattices, expected points, set-up hours")
for k, v in out["byA"].items():
    print("  1e%-2s %.3e %.3e %.3e %8.0f" % (k, v["live"], v["lat"], v["exp"], (v["prep"] + v["lats"]) / 3600))
