#!/usr/bin/env python3
"""stress_ways.py : compare a way-counting program with a plain Python count on numbers of many kinds.

  python3 stress_ways.py PROGRAM [SEED] [COUNT]
  python3 stress_ways.py --waysc PROGRAM [SEED] [COUNT]

PROGRAM is run as "PROGRAM ways" and reads lines "n [known divisors ...]" on stdin; it must print "n k s1 t1 s2 t2 ..."
(k ways, s increasing) or "n unresolved" for each line (the test mode of kcount.c).
With --waysc, PROGRAM is waysc12: it gets a file of 72-byte records (n low, n high, v, 0, twelve sums) and is run as
"PROGRAM FILE 1"; its "top", "big" and "hist" lines are compared.
The Python count: factor n with sympy, list every divisor s with s^3 <= 4n, keep those with (4n/s - s^2)/3 a square.
A way is a pair (s, t) with 4n = s(s^2 + 3t^2), s >= 1, t >= 0.  Numbers are below 2^91.
"unresolved" is right exactly when n has a prime factor at or above 33 * 2^76 (the bound of the 13 Miller-Rabin bases),
or is at or above 2^95.
"""
import sys, random, subprocess, math
from sympy import factorint, isprime, nextprime, randprime

ARGS = [a for a in sys.argv[1:] if a != "--waysc"]
WAYSC = "--waysc" in sys.argv[1:]
PROG = ARGS[0]
SEED = int(ARGS[1]) if len(ARGS) > 1 else 12
COUNT = int(ARGS[2]) if len(ARGS) > 2 else 2500
PROVEN = 33 << 76
TOP = 1 << 91
rnd = random.Random(SEED)
random.seed(SEED)
try:                                                   # sympy's randprime draws from sympy's own generator
    from sympy.core.random import seed as _sseed
    _sseed(SEED)
except Exception:
    pass


def ways_ref(n):
    f = factorint(n)
    big = any(p >= PROVEN for p in f)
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
            for d in cur:
                if d * pk <= lim:
                    divs.append(d * pk)
    out = []
    for s in divs:
        w = 4 * (n // s) - s * s
        if w < 0 or w % 3:
            continue
        w //= 3
        t = math.isqrt(w)
        if t * t == w:
            out.append((s, t))
    return sorted(out), big


def cubes(lo, hi):
    """a sum or difference of two cubes with n in (0, TOP)"""
    while True:
        x = rnd.randrange(lo, hi)
        y = rnd.randrange(-hi, hi)
        n = x ** 3 + y ** 3
        if 0 < n < TOP:
            return n


KNOWN = [1729, 87539319, 6963472309248, 48988659276962496, 24153319581254312065344,          # Taxicab(2..6)
         91, 728, 2741256, 6017193, 1412774811, 11302198488, 137513849003496, 424910390480793000,
         933528127886302221000, 261858398098545372249216, 1796086752557922708257372544]      # Cabtaxi(2..10), N11, N12
P1 = [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241]   # primes = 1 mod 3
tests = []
for n in KNOWN:
    tests.append(n)
    for k in (2, 3, 5, 7, 11, 19):
        if n * k ** 3 < TOP:
            tests.append(n * k ** 3)
while len(tests) < COUNT:
    kind = rnd.randrange(12)
    if kind == 0:                                      # small sums of cubes
        n = cubes(1, 3000)
    elif kind == 1:
        n = cubes(1, 10 ** 6)
    elif kind == 2:
        n = cubes(1, 10 ** 8)
    elif kind == 3:                                    # near the top
        n = cubes(10 ** 8, 13 * 10 ** 8)
    elif kind == 4:                                    # many divisors, many ways likely: primes = 1 mod 3, 2, 3, cubes
        n = 1
        for _ in range(rnd.randrange(3, 12)):
            n *= rnd.choice(P1 + [2, 3, 3, 2, 7, 13, 19])
        n *= rnd.choice([1, 8, 27, 64, 216, 343, 1000])
    elif kind == 5:                                    # a cube times a sum of cubes
        n = cubes(1, 10 ** 5) * rnd.randrange(1, 3000) ** 3
    elif kind == 6:                                    # smooth random numbers
        n = 1
        while n < (1 << rnd.randrange(20, 90)):
            n *= rnd.choice([2, 2, 2, 3, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47])
    elif kind == 7:                                    # plain random
        n = rnd.randrange(1, 1 << rnd.randrange(8, 91))
    elif kind == 8:                                    # a large prime cofactor (64..90 bits), some above the proven bound
        p = randprime(1 << rnd.randrange(63, 82), 1 << 82) if rnd.random() < 0.6 else randprime(PROVEN, 1 << 84)
        n = p * rnd.randrange(1, 100)
    elif kind == 9:                                    # two medium primes
        n = randprime(1 << 20, 1 << 34) * randprime(1 << 20, 1 << 34) * rnd.choice([1, 2, 3, 7, 13, 91])
    elif kind == 10:                                   # prime powers and squares
        p = rnd.choice(P1 + [2, 3, 5, 11, 17])
        n = p ** rnd.randrange(1, 25)
    else:                                              # s * (s^2 + 3 t^2) / 4 for a chosen sum s with many divisors
        s = rnd.choice([2 ** 5 * 3 ** 3 * 7 * 13, 2 * 3 * 7 * 13 * 19 * 31, 2 ** 3 * 3 ** 2 * 5 * 7 * 13, 6 * 7 * 13 * 19 * 37 * 43, 2 ** 10 * 3 ** 5 * 7])
        t = rnd.randrange(0, 4 * 10 ** 8) * 2 + (s & 1)
        n = s * (s * s + 3 * t * t) // 4
    if 0 < n < TOP:
        tests.append(n)

ref = {}
lines = []
for n in tests:
    if n in ref:
        continue
    ref[n] = ways_ref(n)
    w = ref[n][0]
    lines.append(str(n))                               # without hints
    if w:
        k = rnd.randrange(1, len(w) + 1)               # with some of the true sums as known divisors
        hint = [s for s, t in rnd.sample(w, k) if s < (1 << 32)]
        lines.append(" ".join([str(n)] + [str(s) for s in hint]))
if WAYSC:
    import struct, tempfile, os, collections
    path = os.path.join(tempfile.mkdtemp(), "cand.bin")
    with open(path, "wb") as g:
        for ln in lines:
            f = [int(x) for x in ln.split()]
            n, hint = f[0], f[1:][:12]
            g.write(struct.pack("<QQII12I", n & ((1 << 64) - 1), n >> 64, len(hint), 0, *(hint + [0] * (12 - len(hint)))))
    q = subprocess.run([PROG, path, "1"], capture_output=True, text=True)
    if q.returncode:
        print("PROGRAM FAILED rc", q.returncode, q.stderr[-400:])
        sys.exit(2)
    top = collections.defaultdict(list)
    bigs = collections.Counter()
    hist = {}
    done = None
    for o in q.stdout.splitlines():
        f = o.split()
        if f[0] == "top":
            top[int(f[1])].append([(int(f[3 + 2 * i]), int(f[4 + 2 * i])) for i in range(int(f[2]))])
        elif f[0] == "big":
            bigs[int(f[1])] += 1
        elif f[0] == "hist":
            hist[int(f[1])] = int(f[2])
        elif f[0] == "done":
            done = int(f[1])
    bad = 0
    want_hist = collections.Counter()
    times = collections.Counter(int(ln.split()[0]) for ln in lines)
    for n, (w, big) in ref.items():
        if big:
            if bigs[n] != times[n] or n in top:
                bad += 1
                print("should be big:", n)
            continue
        want_hist[len(w)] += times[n]
        if w:
            if len(top[n]) != times[n] or any(g != w for g in top[n]):
                bad += 1
                print("DIFFERENT:", n, "program", top[n][:1], "python", w[:6])
        elif n in top or bigs[n]:
            bad += 1
            print("DIFFERENT (no way expected):", n)
    if dict(want_hist) != hist:
        bad += 1
        print("histogram differs:", sorted(hist.items()), "python", sorted(want_hist.items()))
    if done != len(lines):
        bad += 1
        print("done says", done, "for", len(lines), "records")
    print("waysc: numbers %d, records %d, big %d, most ways %d, differences %d" % (len(ref), len(lines), sum(bigs.values()), max(len(w) for w, b in ref.values()), bad))
    sys.exit(1 if bad else 0)
q = subprocess.run([PROG, "ways"], input="\n".join(lines) + "\n", capture_output=True, text=True)
if q.returncode:
    print("PROGRAM FAILED rc", q.returncode, q.stderr[-400:])
    sys.exit(2)
out = q.stdout.splitlines()
if len(out) != len(lines):
    print("PROGRAM PRINTED %d LINES FOR %d INPUTS" % (len(out), len(lines)))
    sys.exit(2)
bad = 0
unres = 0
most = 0
total_ways = 0
for ln, o in zip(lines, out):
    n = int(ln.split()[0])
    w, big = ref[n]
    f = o.split()
    if int(f[0]) != n:
        bad += 1
        continue
    if f[1] == "unresolved":
        unres += 1
        if not big:
            bad += 1
            print("unresolved without reason:", n)
        continue
    got = [(int(f[2 + 2 * i]), int(f[3 + 2 * i])) for i in range(int(f[1]))]
    if big or got != w:
        bad += 1
        print("DIFFERENT:", n, "program", got[:6], "python", w[:6], "should be unresolved" if big else "")
    most = max(most, len(w))
    total_ways += len(w)
print("numbers %d, lines %d (with and without known divisors), unresolved %d, most ways %d, ways in all %d, differences %d   %s"
      % (len(ref), len(lines), unres, most, total_ways, bad, q.stderr.strip().replace("\n", " ")))
sys.exit(1 if bad else 0)
