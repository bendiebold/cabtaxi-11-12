#!/usr/bin/env python3
"""curves_census.py : on which curves the numbers with five or more ways lie (standard library and gcc; about 30 seconds).

Every positive n is M z^3 with M cube-free, in one way.  A way n = x^3 + y^3 is the rational point (x/z, y/z) of the curve
X^3 + Y^3 = M, and the ways of n are exactly the rational points of that curve whose denominators divide z.

Reads   ../dataset/cabtaxi12_ways5plus_primitive.txt.gz   the 168,743 numbers up to Cabtaxi(12) with five or more ways and no common factor
        mfree.c                                            factors each number (the count's factoring code), writes n, M, z and the primes
Checks  in Python, for every number: the primes written are primes (Miller-Rabin with 13 bases, proven below 3.3e24), their product
        with the exponents written is n, and M z^3 = n with M cube-free.
Prints  how many curves hold the numbers with at least k ways, the busiest curves, the least number with k ways as M z^3, the primes
        of M, where the taxicab numbers and the published bounds for Cabtaxi(13) and (14) lie, and the common factors and rows of the pairs
        of ways of the two claimed values.
Writes  curves_census.json and ../dataset/cabtaxi12_ways5plus_primitive_curves.txt.gz (one line a number: n M z ways).
"""
import collections, gzip, io, json, os, subprocess, sys, tempfile, time

OUT = os.path.dirname(os.path.abspath(__file__))
DS = os.path.join(os.path.dirname(OUT), "dataset")
LIST = os.path.join(DS, "cabtaxi12_ways5plus_primitive.txt.gz")
t0 = time.time()
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
PROVEN = 3317044064679887385961981          # the 13 bases above decide primality below this number (Sorenson and Webster 2015)


def is_prime(n):
    if n < 2:
        return False
    for p in BASES:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in BASES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


tmp = tempfile.mkdtemp()
exe = os.path.join(tmp, "mfree")
r = subprocess.run(["gcc", "-O2", "-o", exe, os.path.join(OUT, "mfree.c"), "-lm"], capture_output=True, text=True)
if r.returncode:
    sys.exit("gcc failed: " + r.stderr[-300:])
text = gzip.open(LIST, "rb").read()
r = subprocess.run([exe], input=text, capture_output=True)
if r.returncode:
    sys.exit("mfree failed: " + r.stderr.decode()[-300:])
primes_ok = set()
rows = []
PM = {}                                     # M -> its primes with exponents (1 or 2)
for ln in r.stdout.decode().splitlines():
    w = ln.split()
    n, M, z, k = int(w[0]), int(w[1]), int(w[2]), int(w[3])
    prod, m2, z2, pm = 1, 1, 1, []
    for f in w[4:]:
        p, e = f.split("^"); p = int(p); e = int(e)
        if p not in primes_ok:
            assert p < PROVEN and is_prime(p), p
            primes_ok.add(p)
        prod *= p ** e; m2 *= p ** (e % 3); z2 *= p ** (e // 3)
        if e % 3:
            pm.append((p, e % 3))
    assert prod == n and m2 == M and z2 == z and M * z ** 3 == n, n
    rows.append((n, M, z, k))
    PM[M] = pm
lines = text.count(b"\n")
assert len(rows) == lines == 168743 and rows[-1][0] == 1796086752557922708257372544
print("1. THE LIST: %d numbers with five or more ways and no common factor; every factorization checked in Python (%d different primes)" % (len(rows), len(primes_ok)))
byM = collections.defaultdict(list)
for n, M, z, k in rows:
    byM[M].append((n, z, k))
print("   they lie on %d curves X^3 + Y^3 = M" % len(byM))
print("2. CURVES THAT HOLD A NUMBER WITH AT LEAST k WAYS")
funnel = []
for kk in range(5, 13):
    cur = sum(1 for v in byM.values() if any(k >= kk for _, _, k in v))
    num = sum(1 for row in rows if row[3] >= kk)
    funnel.append([kk, num, cur])
    print("   k = %2d: %7d numbers on %6d curves" % (kk, num, cur))
print("3. THE LEAST NUMBER WITH k WAYS, AS M z^3   (k = 2, 3, 4 are not in the list; they are 91, 728 and 2741256)")
least = []
small = {2: (91, [(4, 3), (6, -5)]), 3: (728, [(8, 6), (9, -1), (12, -10)]), 4: (2741256, [(108, 114), (140, -14), (168, -126), (207, -183)])}
for kk in (2, 3, 4):
    n, ws = small[kk]
    assert all(x ** 3 + y ** 3 == n for x, y in ws)
    M, z, q, p = 1, 1, n, 2
    while q > 1:
        e = 0
        while q % p == 0:
            q //= p; e += 1
        M *= p ** (e % 3); z *= p ** (e // 3); p += 1
    assert M * z ** 3 == n
    least.append([kk, n, M, z])
for kk in range(5, 13):
    n, M, z, k = min(row for row in rows if row[3] >= kk)
    least.append([kk, n, M, z])
for kk, n, M, z in least:
    print("   k = %2d: %d = %d x %d^3" % (kk, n, M, z))
same = [(a[0], b[0], a[2]) for a, b in zip(least, least[1:]) if a[2] == b[2]]
print("   consecutive values on one curve: %s" % ", ".join("k = %d and %d on M = %d" % t for t in same))
print("4. THE BUSIEST CURVES (numbers of the list on the curve; most ways; least number of the list on it)")
top = sorted(byM.items(), key=lambda kv: (-len(kv[1]), kv[0]))
for M, v in top[:15]:
    n, z, k = min(v)
    print("   M = %d: %d numbers, at most %d ways, least %d = M x %d^3" % (M, len(v), max(k for _, _, k in v), n, z))
tot, acc, share = len(rows), 0, {}
for i, (M, v) in enumerate(top, 1):
    acc += len(v)
    if i in (1, 10, 56, 100, 1000, 10000):
        share[i] = acc / tot
print("   share of the list on the busiest 1, 10, 56, 100, 1,000, 10,000 curves: %s" % ", ".join("%.1f%%" % (100 * share[i]) for i in sorted(share)))
single = sum(1 for v in byM.values() if len(v) == 1)
print("   curves with one number of the list: %d of %d" % (single, len(byM)))
zs = sorted(z for _, _, z, _ in rows)
print("   z: 1 for %d numbers (the number itself is cube-free); median %d; largest %d" % (sum(1 for z in zs if z == 1), zs[len(zs) // 2], zs[-1]))


def spell(pm):
    return " x ".join(str(p) if e == 1 else "%d^%d" % (p, e) for p, e in pm)


def split(n):
    """(M, z, primes of M, primes of z) for one number, by trial division and Pollard rho, every prime tested."""
    import math
    f, q = {}, n
    for p in range(2, 5000):
        while q % p == 0:
            f[p] = f.get(p, 0) + 1; q //= p
    stack = [q] if q > 1 else []
    while stack:
        m = stack.pop()
        if is_prime(m):
            assert m < PROVEN
            f[m] = f.get(m, 0) + 1; continue
        c = 1
        while True:
            x = y = 2; d = 1
            while d == 1:
                x = (x * x + c) % m; y = (y * y + c) % m; y = (y * y + c) % m; d = math.gcd(abs(x - y), m)
            if d != m:
                break
            c += 1
        stack += [d, m // d]
    M = z = 1
    for p, e in f.items():
        M *= p ** (e % 3); z *= p ** (e // 3)
    assert M * z ** 3 == n
    return M, z, sorted((p, e % 3) for p, e in f.items() if e % 3), sorted((p, e // 3) for p, e in f.items() if e // 3)


print("5. THE PRIMES OF M   (x^2 - xy + y^2 has no prime factor that is 2 mod 3 when x, y have no common factor: such primes cannot split a number into ways)")
table5 = []
for kk in range(5, 13):
    cs = [M for M, v in byM.items() if max(k for _, _, k in v) == kk]
    if not cs:
        continue
    w1 = [sum(1 for p, e in PM[M] if p % 3 == 1) for M in cs]
    other = sum(1 for M in cs if any(p % 3 == 2 and p != 2 for p, e in PM[M]))
    table5.append([kk, len(cs), min(w1), sum(w1) / len(w1), max(w1), other])
    print("   most ways on the curve %2d: %6d curves; primes that are 1 mod 3 in M: least %d, mean %.2f, most %d; curves whose M has a prime 2 mod 3 other than 2: %d"
          % (kk, len(cs), min(w1), sum(w1) / len(w1), max(w1), other))
champs = sorted((M for M, v in byM.items() if max(k for _, _, k in v) >= 11), key=lambda M: (-max(k for _, _, k in byM[M]), M))
print("   the %d curves that hold a number with eleven or more ways:" % len(champs))
for M in champs:
    print("     M = %d = %s   (%d numbers of the list, at most %d ways)" % (M, spell(PM[M]), len(byM[M]), max(k for _, _, k in byM[M])))
print("6. OTHER RECORD NUMBERS AS M z^3   (known values and published upper bounds; not results of this work)")
others = [("Taxicab(2)", 1729), ("Taxicab(3)", 87539319), ("Taxicab(4)", 6963472309248), ("Taxicab(5)", 48988659276962496), ("Taxicab(6)", 24153319581254312065344),
          ("upper bound for Cabtaxi(13)", 308110458144384714689809795584), ("upper bound for Cabtaxi(14)", 3424462108508996825708504669331456)]
rec6 = []
for name, n in others:
    M, z, pmm, pz = split(n)
    on = (" ; the curve of the list with %d numbers" % len(byM[M])) if M in byM else ""
    print("   %s = %d = %d x %d^3,  M = %s%s" % (name, n, M, z, spell(pmm), on))
    rec6.append([name, str(n), str(M), str(z), spell(pmm)])

print("7. WHY THE ROWS ARE SMALL: a row does not change when both ways are multiplied by one number, so a pair of ways whose four numbers have the")
print("   common factor g lies on a row with A d <= 0.8089 (n / g^3)^(4/9), by the Cap Theorem for two ways applied to n / g^3")
import itertools, math
C2 = 4 ** (1 / 9) / 3 ** (1 / 3)
def own_row(w1, w2):
    (x1, y1), (x2, y2) = w1, w2
    best = None
    for a_, b_ in ((x1 + y1, x2 + y2), (x1 - x2, y1 - y2), (x1 - y2, y1 - x2)):
        a_, b_ = abs(a_), abs(b_)
        if a_ == 0 or b_ == 0:
            continue
        g_ = math.gcd(a_, b_); A_, B_ = sorted((a_ // g_, b_ // g_))
        if A_ * (B_ - A_) > 0 and (best is None or A_ * (B_ - A_) < best):
            best = A_ * (B_ - A_)
    return best
rows7 = []
for target in (261858398098545372249216, 1796086752557922708257372544):
    ln = [l for l in text.decode().splitlines() if l.startswith("%d " % target)][0].split()
    k = int(ln[1]); xs = [int(v) for v in ln[6:]]; ways = [(xs[2 * i], xs[2 * i + 1]) for i in range(k)]
    assert all(x ** 3 + y ** 3 == target for x, y in ways)
    pr = []
    for w1, w2 in itertools.combinations(ways, 2):
        g_ = math.gcd(math.gcd(w1[0], abs(w1[1])), math.gcd(w2[0], abs(w2[1])))
        pr.append((own_row(w1, w2), C2 * (target // g_ ** 3) ** (4 / 9), g_))
    assert all(r[0] <= r[1] for r in pr)
    gs = sorted(r[2] for r in pr); caps = sorted(r[1] for r in pr); own = sorted(r[0] for r in pr)
    print("   n = %d: %d pairs of ways; cap for n itself %.3g; common factor g: least %d, median %d; caps of the pairs taken this way: least %.0f, median %.3g; own-row products: least %d, median %d, largest %d"
          % (target, len(pr), C2 * target ** (4 / 9), gs[0], gs[len(gs) // 2], caps[0], caps[len(caps) // 2], own[0], own[len(own) // 2], own[-1]))
    rows7.append([str(target), len(pr), gs[0], gs[len(gs) // 2], caps[0], caps[len(caps) // 2], own[0], own[len(own) // 2], own[-1]])

buf = io.BytesIO()
with gzip.GzipFile(fileobj=buf, mode="wb", mtime=0, filename="") as g:
    g.write("".join("%d %d %d %d\n" % row for row in rows).encode())
open(os.path.join(DS, "cabtaxi12_ways5plus_primitive_curves.txt.gz"), "wb").write(buf.getvalue())
json.dump({"numbers": len(rows), "curves": len(byM), "funnel_k_numbers_curves": funnel, "least_k_n_M_z": [[k, str(n), str(M), str(z)] for k, n, M, z in least],
           "same_curve": same, "busiest": [[str(M), len(v), max(k for _, _, k in v)] for M, v in top[:56]], "share_on_busiest": {str(k): v for k, v in share.items()},
           "curves_with_one_number": single, "different_primes": len(primes_ok),
           "primes_of_M_by_most_ways": table5, "curves_with_eleven_or_more": [[str(M), spell(PM[M]), len(byM[M]), max(k for _, _, k in byM[M])] for M in champs],
           "other_records": rec6, "pairs_of_the_claimed_values": rows7}, open(os.path.join(OUT, "curves_census.json"), "w"), indent=1)
print("seconds %.0f" % (time.time() - t0))
