#!/usr/bin/env python3
# check_height_limit.py : what the height limit of find_candidates.py does and does not cut off (write-up, section 10).
#
# find_candidates.py keeps, on each of the 56 curves, the whole-number combinations of the independent points whose
# height is at most 140.  The height it uses is the value of the curve's height form at the combination, computed in
# floating point from approximate heights of the independent points.  So the limit is not a sharp cut at canonical
# height 140.  This script measures how sharp it is, and shows that nothing near it matters:
#
#   1. it counts the combinations with form value at most 140 again (the report says 351,395);
#   2. it raises the limit to 150 and tests every added combination: is its denominator made of primes below
#      100,000, the condition for a kept point?
#   3. for the combinations with form value between 138 and 142 it computes the height from the point itself
#      (the size of 16 P over 256, the same approximation the program uses for the independent points) and compares.
#
# It loads find_candidates.py as a module and runs its own functions; that program's search is not run again.
# Usage:  python3 candidates/check_height_limit.py [--write]      about three minutes; --write stores height_limit_check.json
# Python standard library only.
import json, math, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import find_candidates as fc

t0 = time.time()
EL = json.load(open(os.path.join(HERE, "..", "cabtaxi12", "insights", "insights1.json")))["elliptic"]
primes = fc.primes_to(fc.P_MAX)
RAD = 1
for p in primes: RAD *= p

H0, H1 = fc.H_MAX, 150.0          # the program's limit, and a wider one
BAND = (138.0, 142.0)
curves = sorted(EL["independent_points"], key=lambda s: (-EL["rank_lower_bounds"][s], int(s)))
n140 = n150 = added_kept = band = left_out = taken_in = 0
maxdiff = 0.0; worst = None; diffs = []; rows = []
for Ms in curves:
    M = int(Ms); basis = [tuple(b) for b in EL["independent_points"][Ms]]
    G = fc.gram(M, basis)
    wide = fc.e_enum(G, H1)
    at140 = len(fc.e_enum(G, H0))
    assert at140 == sum(1 for h, c in wide if h <= H0), Ms
    cache = {}; kept_here = 0; band_here = 0
    for h, c in wide:
        inband = BAND[0] <= h <= BAND[1]
        if h <= H0 and not inband: continue
        P = fc.build(M, basis, c, cache)
        if h > H0:                                   # added by the wider limit: would it be a kept point?
            z = P[2]; g = math.gcd(z, RAD)
            while g > 1:
                while z % g == 0: z //= g
                g = math.gcd(z, RAD)
            if z == 1: kept_here += 1
        if inband:
            hd = fc.e_h(P, M); band_here += 1; d = abs(hd - h); diffs.append(d)
            if d > maxdiff: maxdiff = d; worst = (M, list(c), round(h, 4), round(hd, 4))
            if h > H0 and hd <= H0: left_out += 1
            if h <= H0 and hd > H0: taken_in += 1
    n140 += at140; n150 += len(wide); added_kept += kept_here; band += band_here
    rows.append({"M": M, "independent_points": len(basis), "at_most_140": at140, "at_most_150": len(wide), "added_and_kept": kept_here})
diffs.sort()
print("curves: %d" % len(curves))
print("combinations with form value at most 140: %d" % n140)
print("combinations with form value at most 150: %d ; added by the wider limit: %d" % (n150, n150 - n140))
print("added combinations whose denominator is made of primes below %d: %d" % (fc.P_MAX, added_kept))
print("combinations with form value between 138 and 142: %d" % band)
print("  height from the point itself against the form value: largest difference %.4f, median %.4f, 99th percentile %.4f" % (maxdiff, diffs[len(diffs) // 2], diffs[int(len(diffs) * 0.99)]))
print("  form value above 140 but height from the point at most 140: %d ; the other way round: %d" % (left_out, taken_in))
print("seconds: %.0f" % (time.time() - t0))
ok = (n140 == 351395 and added_kept == 0 and maxdiff < 0.1)
if "--write" in sys.argv and ok:
    with open(os.path.join(HERE, "height_limit_check.json"), "w") as f:
        json.dump({"curves": len(curves), "limit": H0, "wider_limit": H1, "at_most_140": n140, "at_most_150": n150, "added": n150 - n140, "added_and_kept": added_kept,
                   "band": list(BAND), "combinations_in_band": band, "largest_difference": round(maxdiff, 4), "median_difference": round(diffs[len(diffs) // 2], 4),
                   "difference_99th_percentile": round(diffs[int(len(diffs) * 0.99)], 4), "worst": worst, "above_by_form_only": left_out, "above_by_point_only": taken_in, "by_curve": rows}, f, indent=1)
        f.write("\n")
    print("wrote candidates/height_limit_check.json")
print("ALL CHECKS PASS" if ok else "CHECK FAILED")
sys.exit(0 if ok else 1)
