#!/usr/bin/env python3
"""third_count.py TOTAL.json [more TOTAL.json ...] : a third count, in plain Python, of every number the count lists with 9 or more ways.

The lines come from the "top" list of total.json (the first count, kcount.c): "n ways tau seen pairs s1 t1 s2 t2 ...".
For every line:
  1. each listed way is checked by itself with whole numbers only: x = (s + t) / 2, y = (s - t) / 2, x^3 + y^3 = n;
  2. n is factored by sympy (a factoring program that neither count uses), the factors are multiplied back and each is tested for
     primality, every divisor s with s^3 <= 4n is listed and kept when (4n/s - s^2)/3 is a square: this gives ALL ways;
  3. the two lists must be the same.
Step 1 shows that n has at least the listed ways and needs no factoring.  Step 2 shows there are no others; it rests on sympy's
factoring and on its primality test (proved below 2^64, a strong probable-prime test above: the largest prime factor is printed).
"""
import sys, json, math
from sympy import factorint, isprime


def all_ways(n):
    f = factorint(n)
    prod = 1
    for p, e in f.items():
        if not isprime(p):
            raise RuntimeError("a factor of %d is not prime: %d" % (n, p))
        prod *= p ** e
    if prod != n:
        raise RuntimeError("factors of %d do not multiply back" % n)
    lim = round((4 * n) ** (1 / 3)) + 2
    while lim ** 3 > 4 * n:
        lim -= 1
    divs = [1]
    for p, e in f.items():
        cur = list(divs)
        pk = 1
        for _ in range(e):
            pk *= p
            if pk > lim:
                break
            divs += [d * pk for d in cur if d * pk <= lim]
    out = []
    for s in divs:
        w = 4 * (n // s) - s * s
        if w < 0 or w % 3:
            continue
        t = math.isqrt(w // 3)
        if 3 * t * t == w:
            out.append((s, t))
    return sorted(out), max(f)


def main():
    lines = []
    for path in sys.argv[1:]:
        T = json.load(open(path))
        top = T.get("top")
        if top is None:
            print("%s holds no full list (key 'top'); it has %d of the first lines only" % (path, len(T.get("top_first", []))))
            top = T.get("top_first", [])
        lines += top
    seen_n = set()
    hist = {}
    bad = 0
    big = 0
    most = (0, None)
    for ln in lines:
        w = ln.split()
        n, k = int(w[0]), int(w[1])
        if n in seen_n:
            bad += 1
            print("LISTED TWICE:", n)
            continue
        seen_n.add(n)
        listed = [(int(w[5 + 2 * i]), int(w[6 + 2 * i])) for i in range(k)]
        if len(w) != 5 + 2 * k:
            bad += 1
            print("LINE OF THE WRONG LENGTH:", n)
            continue
        ok = True
        for s, t in listed:                                  # step 1: every listed way, by itself
            if (s + t) % 2 or s < 1 or t < 0:
                ok = False
                break
            x, y = (s + t) // 2, (s - t) // 2
            if x ** 3 + y ** 3 != n:
                ok = False
                break
        if not ok or len(set(listed)) != k:
            bad += 1
            print("A LISTED WAY IS NOT A WAY:", n)
            continue
        ways, pmax = all_ways(n)                             # step 2: all ways from the factors
        big = max(big, pmax)
        if ways != sorted(listed):                           # step 3
            bad += 1
            print("DIFFERENT:", n, "listed", k, "plain count", len(ways))
            continue
        hist[k] = hist.get(k, 0) + 1
        if k > most[0]:
            most = (k, n)
    print("numbers checked: %d; by number of ways: %s" % (len(seen_n), dict(sorted(hist.items()))))
    print("most ways: %d (first such number %s); largest prime factor met: %d (%s 2^64)" % (most[0], most[1], big, "below" if big < 1 << 64 else "ABOVE"))
    print("RESULT:", "every listed number has exactly the listed ways" if not bad else "%d DIFFERENCES" % bad)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
