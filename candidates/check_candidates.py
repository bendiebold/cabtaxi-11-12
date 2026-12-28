#!/usr/bin/env python3
# check_candidates.py : checks every way of every number in candidates_13_to_100_ways.json.gz in whole numbers.
# For each r from 13 to 100 it confirms that n = M * j^3, that j is the product of the listed prime powers, that
# x^3 + y^3 = n for every listed way, and that at least r different ways are listed.  It also compares each number
# with the published bound (published_bounds.json) and with the line of candidates_13_to_100.txt.
# Standard library only.  Takes about a second.
#
# This checks that the numbers are upper bounds for Cabtaxi(r).  How they were found, and in what sense they are
# the least of their kind, is in find_candidates.py (python3 find_candidates.py --verify runs the search again).
import gzip, json, os, sys

here = os.path.dirname(os.path.abspath(__file__))
d = json.load(gzip.open(os.path.join(here, "candidates_13_to_100_ways.json.gz"), "rt"))
PUB = json.load(open(os.path.join(here, "published_bounds.json")))
pub = {int(r): int(v) for r, v in PUB["boyer_page"].items()}
for r in sorted(int(k) for k in PUB["su_2016_multipliers"]):
    pub[r] = PUB["su_2016_multipliers"][str(r)] ** 3 * pub[r - 1]
txt = {}
for line in open(os.path.join(here, "candidates_13_to_100.txt")):
    if not line.startswith("#"):
        v = [t.strip() for t in line.split("|")]
        txt[int(v[0])] = int(v[-1])

bad = 0; total = 0; eq = []; sm = []; lg = []; new = []; prev = 0
assert sorted(int(r) for r in d) == list(range(13, 101))
for r in range(13, 101):
    e = d[str(r)]; n = int(e["n"]); M = e["M"]; j = int(e["j"])
    jf = 1
    for t in e["j_factors"].split():
        p, _, k = t.partition("^"); jf *= int(p) ** int(k or 1)
    ways = {(int(a), int(b)) for a, b in e["ways"]}
    ok = (n > 0 and n == M * j ** 3 and j == jf and len(ways) >= r and txt.get(r) == n and n > prev
          and all(a >= b and a + b > 0 and a ** 3 + b ** 3 == n for a, b in ways))
    prev = n
    total += len(ways)
    if not ok: bad += 1; print("FAIL", r)
    if r in pub: (eq if n == pub[r] else sm if n < pub[r] else lg).append(r)
    else: new.append(r)
print("numbers checked: %d (r = 13 to 100); ways checked: %d; failures: %d" % (len(d), total, bad))
print("equal to the published bound: %d ; smaller: %d (r = %s) ; larger: %d ; no published bound found: %d (r = %d to %d)"
      % (len(eq), len(sm), ", ".join(map(str, sm)), len(lg), len(new), min(new), max(new)))
print("digits: 13 ways %d, 50 ways %d, 100 ways %d" % (len(d["13"]["n"]), len(d["50"]["n"]), len(d["100"]["n"])))
print("ALL CHECKS PASS" if bad == 0 and not lg else "SOME CHECKS FAILED")
sys.exit(1 if bad or lg else 0)
