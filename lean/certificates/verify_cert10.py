#!/usr/bin/env python3
"""verify_cert10.py : check the 31-box certificate of the ten-way cap theorem with exact fractions.

Statement checked.  Put G(beta, rho) = (3 (beta - rho)^2 + (1 - beta)^2) (1 - beta)^2.
For rationals 0 < beta < 1, rho >= 0, u = 1 + 3 rho^2, and a class with edges 0 <= l < h <= 1 such that
    l^3 u < beta^3   (the smaller sum lies above l)       and   h^3 u >= 1 > l^3 u   (the larger sum lies in (l, h]),
one has  G^3 <= 27 Fb^3 u^4.   Nine classes cover (0, 1], so among ten ways two share a class (pigeonhole).
Every line below is an exact rational test; nothing is rounded.
"""
import json, sys
from fractions import Fraction as Fr
c = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "cert10.json"))
N, K, Fb = int(c["N"]), int(c["K"]), Fr(c["Fb"])
E = [Fr(e) for e in c["edges"]]
ok = True
def need(cond, what):
    global ok
    if not cond:
        ok = False; print("FAILED:", what)
need(4 * Fb**3 * N**4 <= K**9, "4 Fb^3 N^4 <= K^9   (so (A d)^9 <= 4 Fb^3 n^4 and n <= N give A d <= K)")
need(E[0] == 0 and E[-1] == 1 and all(E[i] < E[i+1] for i in range(len(E)-1)) and len(E) == 10, "nine classes covering (0, 1]")
need(E[1] <= 3 * Fb, "first class: a <= 3 Fb, where G <= u and 27 Fb^3 u >= 1")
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
        need(((3 * W + (1 - b0)**2) * (1 - b0)**2)**3 <= 27 * Fb**3 * u0**4, "class %d box %d: corner inequality" % (k, i))
        boxes += 1
print("boxes checked:", boxes, "| result:", "ALL PASS" if ok else "FAILURE")
sys.exit(0 if ok else 1)
