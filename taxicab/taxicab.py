#!/usr/bin/env python3
# taxicab.py : what the lists of the two Cabtaxi searches say about sums of two POSITIVE cubes (Taxicab numbers),
# and checks of the lists against counts published by earlier searches.  Reads only files of this package.
# Standard library only.
#
#   python3 taxicab.py        prints the report and writes taxicab.txt, taxicab.json and
#                             taxicab_five_or_more_ways.txt beside this file (under a minute)
#
# Part 1  how far the lists are complete for each number of ways (the corollary of the Cap Theorem in the write-up)
# Part 2  Hollerbach's counts of six- to ten-way numbers (2010 and 2011) against the list of the second search
# Part 3  ways in positive cubes among the listed numbers: Taxicab(4), (5), (6) come out, and no number has seven
# Part 4  every listed number with five or more positive ways, recounted from the divisors of n
# Part 5  Butler's count of four-way-or-higher Taxicab solutions below 10^23 (2010) against an extract of the lists
# Part 6  Butler's lists of known five-way and six-way solutions, as read from his pages, against ours
import gzip, json, os, sys
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OUT = []
RES = {}


def say(s=""):
    print(s, flush=True); OUT.append(s)


N11 = 261858398098545372249216
N12 = 1796086752557922708257372544
K11 = 6162136409           # row cap of the search for Cabtaxi(11)
K12 = 289433581691         # row cap of the search for Cabtaxi(12)
# constants of the Cap Theorem, times 10^7 (write-up, table of C_r)
C7 = {2: 8088261, 3: 5647847, 4: 4526417, 5: 3694243, 6: 3178907, 7: 2836535, 8: 2595259, 9: 2408251,
      10: 2231077, 11: 2080211, 12: 1956982}


def iroot(n, k):
    """the largest whole x with x^k <= n"""
    lo, hi = 0, 1 << (n.bit_length() // k + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n: lo = mid
        else: hi = mid - 1
    return lo


def reach(K, m):
    """the largest whole X with C_(m-1)^9 X^4 <= K^9: every number up to X with m or more ways is a candidate"""
    c = C7[m - 1]
    X = iroot(K ** 9 * 10 ** 63 // c ** 9, 4)
    assert c ** 9 * X ** 4 <= K ** 9 * 10 ** 63 < c ** 9 * (X + 1) ** 4
    return X


# ------------------------------------------------------------------ whole-number tools for Part 4
def sieve(n):
    b = bytearray([1]) * (n + 1); b[0] = b[1] = 0
    for i in range(2, isqrt(n) + 1):
        if b[i]: b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]


SMALL = sieve(10 ** 5)
MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_prime(n):
    if n < 2: return False
    for p in MR:
        if n % p == 0: return n == p
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in MR:
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


def rho(n):
    """a proper factor of the composite n (Pollard's rho in Brent's form, fixed starting values)"""
    if n % 2 == 0: return 2
    c = 0
    while True:
        c += 1; y = 2; m = 256; g = r = q = 1
        while g == 1:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n); k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if g != n: return g


def factor(n):
    f = {}
    for p in SMALL:
        if p * p > n: break
        if n % p == 0:
            e = 0
            while n % p == 0: n //= p; e += 1
            f[p] = e
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1: continue
        if is_prime(m): f[m] = f.get(m, 0) + 1
        else:
            d = rho(m); stack += [d, m // d]
    return f


def all_ways(n):
    """every way x^3 + y^3 = n with x >= y and x + y > 0, from the divisors of n: 4n = s (s^2 + 3 t^2)"""
    f = factor(n); chk = 1
    for p, e in f.items(): chk *= p ** e
    assert chk == n
    lim = iroot(4 * n, 3); divs = [1]
    for p, e in f.items():
        new = []; pe = 1
        for _ in range(e + 1):
            for d in divs:
                v = d * pe
                if v <= lim: new.append(v)
            pe *= p
        divs = new
    ways = set()
    for s in divs:
        r = 4 * (n // s) - s * s
        if r < 0 or r % 3: continue
        t2 = r // 3; t = isqrt(t2)
        if t * t != t2 or (s - t) % 2: continue
        x, y = (s + t) // 2, (s - t) // 2
        assert x ** 3 + y ** 3 == n
        ways.add((x, y))
    return ways


def sci(n):
    """the number to five digits, rounded and cut, as two strings like 4.4413E+23"""
    s = str(n); e = len(s) - 1
    cut = "%s.%sE+%d" % (s[0], s[1:5], e)
    v = int(s[:5]) + (1 if int(s[5]) >= 5 else 0) if len(s) > 5 else int(s[:5])
    if v >= 100000: v //= 10; e += 1
    rnd = "%s.%sE+%d" % (str(v)[0], str(v)[1:5], e)
    return rnd, cut


def main():
    say("taxicab.py : sums of two positive cubes in the lists of the two Cabtaxi searches")
    say()
    # ------------------------------------------------------------------------------------------------ Part 1
    say("Part 1. How far the lists are complete, by number of ways")
    say("  A number is a candidate of the count when its recorded pairs have cover number at least 2.  By the Cap")
    say("  Theorem a number n with m ways (3 <= m <= 13) is a candidate as soon as C_(m-1) n^(4/9) <= K, the row cap.")
    say("  So the list of numbers with m or more ways is complete up to the largest X with C_(m-1)^9 X^4 <= K^9,")
    say("  and never beyond the bound N of the search.")
    say("  ways | search for 11 (K = %d, N = %.4e) | search for 12 (K = %d, N = %.4e)" % (K11, N11, K12, N12))
    X = {}
    for m in range(4, 14):
        a = min(reach(K11, m), N11); b = min(reach(K12, m), N12)
        X[m] = (a, b)
        say("  %4d | %s%s | %s%s" % (m, "%.4e" % a, " (the bound of the search)" if a == N11 else "",
                                      "%.4e" % b, " (the bound of the search)" if b == N12 else ""))
    X5, X6, X7 = X[5][1], X[6][1], X[7][1]
    say("  the bound for seven ways in the search for 12, in full: X7 = %d" % X7)
    RES["complete_up_to"] = {str(m): [str(a), str(b)] for m, (a, b) in X.items()}
    say()

    # ------------------------------------------------------------------------------------------------ the list
    path = os.path.join(ROOT, "cabtaxi12", "dataset", "cabtaxi12_ways5plus_primitive.txt.gz")
    rows = []; bad = 0
    with gzip.open(path, "rt") as f:
        for line in f:
            v = line.split(); n = int(v[0]); m = int(v[1]); g = int(v[2])
            xy = list(map(int, v[6:6 + 2 * m]))
            ways = set()
            for i in range(m):
                x, y = xy[2 * i], xy[2 * i + 1]
                if x ** 3 + y ** 3 != n: bad += 1
                ways.add((max(x, y), min(x, y)))
            if len(v) != 6 + 2 * m or len(ways) != m or g != 1: bad += 1
            rows.append((n, m, sorted(ways, key=lambda w: w[0] + w[1])))
    say("The list of the second search: %d numbers with five or more ways and no common factor among all their ways" % len(rows))
    say("  (cabtaxi12/dataset/cabtaxi12_ways5plus_primitive.txt.gz); lines that fail a check: %d" % bad)
    say()

    # ------------------------------------------------------------------------------------------------ Part 2
    say("Part 2. Hollerbach's counts of numbers with six to ten ways (on Christian Boyer's page)")
    pubh = {10 ** 22: ("April 2010, below 10^22", {6: 3535, 7: 836, 8: 170, 9: 42, 10: 6}),
            N11 // 10: ("March 2011, below 2.61858 x 10^22, a tenth of the bound for 11", {6: 4246, 7: 997, 8: 222, 9: 53, 10: 8})}
    okh = True
    for lim, (label, want) in pubh.items():
        got = {m: 0 for m in range(6, 13)}
        for n, m, ways in rows:
            if n < lim and m in got: got[m] += 1
        same = all(got[m] == want[m] for m in want) and got[11] == 0 and got[12] == 0
        okh = okh and same
        say("  %s" % label)
        say("    published : %s, no eleven-way" % ", ".join("%d %d-way" % (want[m], m) for m in sorted(want)))
        say("    this list : %s, eleven-way %d   -> %s" % (", ".join("%d %d-way" % (got[m], m) for m in sorted(want)), got[11], "equal" if same else "DIFFERENT"))
    RES["hollerbach_counts_equal"] = okh
    say()

    # ------------------------------------------------------------------------------------------------ Part 3
    say("Part 3. Ways in positive cubes")
    tally = {}; first = {}; pos5 = []
    for n, m, ways in rows:
        k = sum(1 for a, b in ways if b > 0)
        tally[k] = tally.get(k, 0) + 1
        for kk in range(4, k + 1):
            if kk not in first or n < first[kk][0]: first[kk] = (n, m, k)
        if k >= 5: pos5.append((n, m, k, ways))
    say("  listed numbers by number of ways in positive cubes: %s" % ", ".join("%d: %d" % (k, tally[k]) for k in sorted(tally)))
    known = {4: 6963472309248, 5: 48988659276962496, 6: 24153319581254312065344}
    for kk in (4, 5, 6):
        say("  least listed number with %d positive ways: %d (ways in all %d) ; it is Taxicab(%d): %s" % (kk, first[kk][0], first[kk][1], kk, first[kk][0] == known[kk]))
    most = max(tally)
    say("  most positive ways of any listed number: %d" % most)
    say("  The least number with seven positive ways has no common factor among all its ways (else divide it out), and")
    say("  it has at least seven ways.  So if it is at most X7 it is on this list.  No listed number has seven.")
    say("  Hence, if the search for 12 and the count are right:  Taxicab(7) > %d  (%.5e)." % (X7, X7))
    T7 = 24885189317885898975235988544
    say("  Boyer's upper bound for Taxicab(7) is %d (%.4e), which is %.1f times X7." % (T7, T7, T7 / X7))
    say("  A concurrent public project (Sefika Ozturk, https://sefikaozturk.com/ta7, page dated 2026-12-18) sets out to")
    say("  prove that Taxicab(7) is that upper bound.  Its page reports the search run in C++ and the formal check not")
    say("  yet run.  If that search is right, the bound above follows from it.  See the write-up, section 9.")
    RES["taxicab7_lower_bound"] = str(X7); RES["most_positive_ways_listed"] = most
    # primitive in positive ways, and cube multiples
    prim = []; mult = []
    for n, m, k, ways in pos5:
        gp = 0
        for a, b in ways:
            if b > 0: gp = gcd(gp, gcd(a, b))
        (prim if gp == 1 else mult).append((n, m, k, ways, gp))
    pset = {t[0] for t in prim}
    okm = sum(1 for n, m, k, ways, gp in mult if n % gp ** 3 == 0 and n // gp ** 3 in pset)
    say("  numbers with five or more positive ways: %d ; with no common factor among the positive ways: %d ;" % (len(pos5), len(prim)))
    say("    the other %d are a cube times one of those (base number found on the list: %d of %d)" % (len(mult), okm, len(mult)))
    six = sorted(t for t in prim if t[2] >= 6)
    say("  with six positive ways and no common factor among them: %d ; up to the complete range for six ways (%.4e): %d ; up to X7: %d"
        % (len(six), X6, sum(1 for t in six if t[0] <= X6), sum(1 for t in six if t[0] <= X7)))
    for n, m, k, ways, gp in six:
        say("      %d  (%s)  ways in all %d" % (n, sci(n)[0], m))
    five = sorted(prim)
    say("  with five or more: up to 10^23: %d ; up to the complete range for five ways (%.4e): %d ; up to X7: %d ; all listed: %d"
        % (sum(1 for t in five if t[0] < 10 ** 23), X5, sum(1 for t in five if t[0] <= X5), sum(1 for t in five if t[0] <= X7), len(five)))
    RES["five_or_more_positive_primitive"] = len(five); RES["six_positive_primitive"] = len(six)
    lines = ["# Numbers up to the Cabtaxi(12) value with five or more ways as a sum of two positive cubes and no common factor",
             "# among those ways, from the list of the second search.  Written by taxicab.py.",
             "# The list is complete for five-way numbers up to %d, for six-way numbers up to %d," % (X5, X6),
             "# and for numbers with seven or more ways up to %d (none has seven positive ways)." % X7,
             "# n | to five digits | ways in all | positive ways | the positive ways x y"]
    for n, m, k, ways, gp in five:
        lines.append("%d | %s | %d | %d | %s" % (n, sci(n)[0], m, k, " ".join("%d %d" % w for w in ways if w[1] > 0)))
    open(os.path.join(HERE, "taxicab_five_or_more_ways.txt"), "w").write("\n".join(lines) + "\n")
    say()

    # ------------------------------------------------------------------------------------------------ Part 4
    say("Part 4. Recount from divisors")
    for n0, want in ((1729, 2), (87539319, 3), (6963472309248, 4), (48988659276962496, 5), (24153319581254312065344, 6)):
        assert sum(1 for a, b in all_ways(n0) if b > 0) == want
    assert len(all_ways(933528127886302221000)) == 10 and len(all_ways(N11)) == 11 and len(all_ways(N12)) == 12
    mis = 0
    for n, m, k, ways in pos5:
        if all_ways(n) != set(ways): mis += 1
    say("  every listed number with five or more positive ways, all of its ways found again from the divisors of n")
    say("  (own factoring, 4n = s (s^2 + 3 t^2)): %d numbers, %d differences from the list" % (len(pos5), mis))
    mis2 = 0; cnt2 = 0
    for i in range(0, len(rows), 80):
        n, m, ways = rows[i]; cnt2 += 1
        if all_ways(n) != set(ways): mis2 += 1
    say("  every 80th number of the whole list, the same way: %d numbers, %d differences" % (cnt2, mis2))
    RES["recount_differences"] = mis + mis2
    say()

    # ------------------------------------------------------------------------------------------------ Part 5
    say("Part 5. Butler's count below 10^23 (on Christian Boyer's page, March 2010):")
    say("  published: 867 four-way-or-higher Taxicab solutions below 10^23, no seven-way")
    ex = os.path.join(HERE, "four_or_more_positive_ways_below_1e23.txt.gz")
    tall = {}; tg1 = {}; tprim = {}; nl = 0; bad5 = 0; pr867 = []
    with gzip.open(ex, "rt") as f:
        for line in f:
            v = line.split(); n = int(v[0]); m = int(v[1]); k = int(v[2]); nl += 1
            xy = list(map(int, v[3:]))
            ways = [(xy[2 * i], xy[2 * i + 1]) for i in range(m)]
            if len(xy) != 2 * m or n >= 10 ** 23 or any(x ** 3 + y ** 3 != n or x < y for x, y in ways) or len(set(ways)) != m: bad5 += 1
            if sum(1 for x, y in ways if y > 0) != k or k < 4: bad5 += 1
            g = 0; gp = 0
            for x, y in ways:
                g = gcd(g, gcd(x, abs(y)))
                if y > 0: gp = gcd(gp, gcd(x, y))
            tall[k] = tall.get(k, 0) + 1
            if g == 1: tg1[k] = tg1.get(k, 0) + 1
            if gp == 1: tprim[k] = tprim.get(k, 0) + 1; pr867.append((n, ways))
    fm = lambda d: ", ".join("%d %d-way" % (d[k], k) for k in sorted(d)) + " ; in all %d" % sum(d.values())
    say("  the extract (every number below 10^23 with four or more positive ways): %d numbers, lines that fail a check: %d" % (nl, bad5))
    say("    every number                               : %s" % fm(tall))
    say("    no common factor among all the ways        : %s" % fm(tg1))
    say("    no common factor among the positive ways   : %s   -> %s" % (fm(tprim), "equal to Butler's 867" if sum(tprim.values()) == 867 and max(tprim) == 6 else "DIFFERENT"))
    mis3 = sum(1 for n, ways in pr867 if all_ways(n) != set(ways))
    say("    those %d recounted from divisors: %d differences" % (len(pr867), mis3))
    RES["butler_867"] = sum(tprim.values()); RES["extract_lines"] = nl; RES["recount_differences"] += mis3
    say()

    # ------------------------------------------------------------------------------------------------ Part 6
    say("Part 6. Butler's lists of known solutions, as read from his pages (butler_lists_as_read.json)")
    B = json.load(open(os.path.join(HERE, "butler_lists_as_read.json")))
    def val(s):
        a, e = s.split("E+"); return int(a.replace(".", "")) * 10 ** (int(e) - 4)
    for name, key, kmin, Xc in (("five-way-or-higher", "five_way_or_higher", 5, X5), ("six-way", "six_way", 6, X6)):
        his = B[key]; mine = [t for t in five if t[2] >= kmin]
        idx = {}
        for t in mine:
            for s in sci(t[0]): idx[s.replace("E+0", "E+")] = t
        hk = [s.replace("E+0", "E+") for s in his]
        for label, lim in (("below 10^23", 10 ** 23), ("up to our complete range for %d ways" % kmin, Xc), ("up to X7", X7), ("up to the Cabtaxi(12) value", N12)):
            h_in = [s for s in hk if val(s) <= lim]; o_in = [t for t in mine if t[0] <= lim]
            found = sum(1 for s in h_in if s in idx)
            hs = set(h_in)
            new = [t for t in o_in if sci(t[0])[0] not in hs and sci(t[0])[1] not in hs]
            say("  %s, %s: on his list %d ; on ours %d ; his found on ours %d ; ours not on his %d" % (name, label, len(h_in), len(o_in), found, len(new)))
            if label.startswith("up to the Cabtaxi"):
                RES["butler_%s" % key] = {"his": len(h_in), "ours": len(o_in), "his_found": found, "ours_not_on_his": [str(t[0]) for t in new]}
                for t in new: say("      not on his list: %d  (%s)  ways in all %d, positive %d" % (t[0], sci(t[0])[0], t[1], t[2]))
    say("  That match is on five digits, which is what his pages print.  His pages say the lists should be complete")
    say("  to 10^23 and nearly complete beyond.")
    # the same comparison made exact: fingerprints taken on his pages themselves (butler_page_check.js)
    import hashlib
    sha = lambda t: hashlib.sha256(t.encode()).hexdigest()
    PC = B["page_check"]; okpage = True
    say("  Against the pages themselves, opened in a browser on %s (fingerprints from butler_page_check.js):" % PC["date"])
    for name, key, kmin in (("five-way-or-higher", "five_way_or_higher", 5), ("six-way", "six_way", 6)):
        pc = PC[key]; new = set(RES["butler_%s" % key]["ours_not_on_his"])
        rest = sorted(t[0] for t in five if t[2] >= kmin and t[0] <= N12 and str(t[0]) not in new)
        c1 = sha("\n".join(B[key])) == pc["sha256_column"] and len(B[key]) == pc["lines"]
        c2 = sha("\n".join(str(v) for v in rest)) == pc["sha256_exact_sums_up_to_cabtaxi12"] and len(rest) == pc["sums_up_to_cabtaxi12"]
        okpage = okpage and c1 and c2 and pc["lines_with_unequal_pairs"] == 0
        say("    %s: the %d values in this package are the page's printed column: %s" % (name, len(B[key]), "yes" if c1 else "NO"))
        say("    %s: his %d exact sums up to the Cabtaxi(12) value, from the decompositions on the page, are our list%s, number for number: %s"
            % (name, pc["sums_up_to_cabtaxi12"], " without the %d above" % len(new) if new else "", "yes" if c2 else "NO"))
    RES["butler_pages_exact"] = okpage
    say()
    okall = (okpage and bad == 0 and okh and most == 6 and mis == 0 and mis2 == 0 and bad5 == 0 and sum(tprim.values()) == 867 and mis3 == 0
             and okm == len(mult) and all(first[k][0] == known[k] for k in known))
    say("ALL CHECKS PASS" if okall else "SOME CHECKS FAILED")
    open(os.path.join(HERE, "taxicab.txt"), "w").write("\n".join(OUT) + "\n")
    json.dump(RES, open(os.path.join(HERE, "taxicab.json"), "w"), indent=1)
    sys.exit(0 if okall else 1)


if __name__ == "__main__":
    main()
