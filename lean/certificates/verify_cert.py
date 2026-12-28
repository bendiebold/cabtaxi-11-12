#!/usr/bin/env python3
"""verify_cert.py : check a box certificate of the cap theorem with exact fractions.  Usage: verify_cert.py cert.json

Statement checked.  Put G(beta, rho) = (3 (beta - rho)^2 + (1 - beta)^2) (1 - beta)^2 and u = 1 + 3 rho^2.
For rationals 0 < beta <= 1, rho >= 0 and a class with edges 0 <= l < h <= 1 such that
    l^3 u < beta^3   (the smaller sum lies above l)     and     h^3 u >= 1 > l^3 u   (the larger sum lies in (l, h]),
one has  G^3 <= 27 F^3 u^4.   The m classes cover (0, 1], so among m + 1 ways two share a class (pigeonhole),
and for that pair some row has (A d)^9 <= 4 F^3 n^4.  That is at most K^9 when n <= N (certificates with N, K),
or at most C^9 n^4 (certificates with C).
Every line below is an exact rational test; nothing is rounded.  This file shares no code with the generator.
"""
import json, sys
from fractions import Fraction as Fr
c = json.load(open(sys.argv[1]))
F = Fr(c["Fb"])
E = [Fr(e) for e in c["edges"]]
m = len(E) - 1
ok = True
def need(cond, what):
    global ok
    if not cond:
        ok = False; print("FAILED:", what)
if "C" in c:      # scale-free certificate: (A d)^9 <= C^9 n^4 for every n
    need(F > 0 and 4 * F**3 <= Fr(c["C"])**9, "4 F^3 <= C^9")
else:             # certificate for one search: n <= N gives A d <= K
    N, K = int(c["N"]), int(c["K"])
    need(F > 0 and 4 * F**3 * N**4 <= K**9, "4 F^3 N^4 <= K^9")
need(E[0] == 0 and E[-1] == 1 and all(E[i] < E[i+1] for i in range(m)), "edges increase from 0 to 1")
need(E[1] <= 3 * F, "first class: a <= 3 F, where G <= u and 27 F^3 u >= 1")
need([cl["class"] for cl in c["classes"]] == list(range(2, m + 1)), "one entry for each class 2..m")
boxes = 0
for cl in c["classes"]:
    k = cl["class"]; l, h = Fr(cl["l"]), Fr(cl["h"])
    need(l == E[k-1] and h == E[k], "class %d edges" % k)
    B = [(Fr(a), Fr(b), Fr(b0)) for a, b, b0 in cl["boxes"]]
    need(B[0][0] >= 0 and (1 + 3 * B[0][0]**2) * h**3 <= 1, "class %d: boxes start at or below the least rho" % k)
    need((1 + 3 * B[-1][1]**2) * l**3 >= 1, "class %d: boxes reach the largest rho" % k)
    for i, (r0, r1, b0) in enumerate(B):
        if i: need(r0 == B[i-1][1], "class %d: boxes are contiguous" % k)
        u0 = 1 + 3 * r0 * r0
        need(r0 < r1 and 0 <= b0 < 1, "class %d box %d: shape" % (k, i))
        need(b0**3 <= l**3 * u0, "class %d box %d: b0 is a lower bound for beta" % (k, i))
        W = max((b0 - r0)**2, (b0 - r1)**2)
        need(((3 * W + (1 - b0)**2) * (1 - b0)**2)**3 <= 27 * F**3 * u0**4, "class %d box %d: corner inequality" % (k, i))
        boxes += 1
print("classes:", m, "| ways needed:", m + 1, "| boxes checked:", boxes, "| result:", "ALL PASS" if ok else "FAILURE")
sys.exit(0 if ok else 1)
