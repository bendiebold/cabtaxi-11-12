#!/usr/bin/env python3
"""bigprime.py : exact way counts for the few numbers the two count programs leave open.

kcount.c and waysc12.c accept a prime only when Miller-Rabin with the first 13 primes as bases proves it, which holds
below 3.3e24 (Sorenson and Webster, 2015).  A number whose factoring needs a prime at or above their bound (33 * 2^76)
is reported as unresolved.  This script settles such numbers with a primality proof that does not depend on that bound:

  a number p is prime if some a has  a^(p-1) = 1 (mod p)  and  a^((p-1)/q) != 1 (mod p)  for every prime q dividing p - 1
  (Lucas).  The primes q are proved the same way, down to primes below 3.3e24, which the 13 bases prove.

  python3 bigprime.py N [N ...]      prints for each N: its factorization with a certificate for every prime at or above
                                     the bound, and its ways  "N k s t s t ..."
The certificate is a nested list [p, a, [[q, cert of q or "mr13"], ...]] that can be checked by anyone with the two
congruences above.
"""
import sys, math, json

MR13 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
MR13_BOUND = 3317044064679887385961981          # the first 13 primes as bases prove primality below this number
SMALL = [p for p in range(2, 5000) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def strong_probable_prime(n):
    if n < 2:
        return False
    for p in MR13:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR13:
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


def rho(n):
    if n % 2 == 0:
        return 2
    c = 1
    while True:
        x = y = 2
        g = 1
        while g == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            g = math.gcd(abs(x - y), n)
        if g != n:
            return g
        c += 1


def factor(n):
    """{prime: exponent}; every prime in it is a strong probable prime to 13 bases (proved when below the bound)."""
    f = {}
    for p in SMALL:
        if p * p > n:
            break
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if strong_probable_prime(m):
            f[m] = f.get(m, 0) + 1
        else:
            d = rho(m)
            st += [d, m // d]
    return f


def certify(p):
    """A proof that p is prime: "mr13" below the bound, else [p, a, [[q, proof of q], ...]] (Lucas).  Raises if p is not prime."""
    if not strong_probable_prime(p):
        raise ValueError("%d is not prime" % p)
    if p < MR13_BOUND:
        return "mr13"
    qs = sorted(factor(p - 1))
    for a in range(2, 2000):
        if pow(a, p - 1, p) != 1:
            raise ValueError("%d is not prime" % p)
        if all(pow(a, (p - 1) // q, p) != 1 for q in qs):
            return [p, a, [[q, certify(q)] for q in qs]]
    raise ValueError("no witness found for %d" % p)


def check_certificate(p, cert):
    """True when the certificate proves p prime."""
    if cert == "mr13":
        return p < MR13_BOUND and strong_probable_prime(p)
    pp, a, qs = cert
    if pp != p:
        return False
    m = p - 1
    for q, c in qs:
        if not check_certificate(q, c) or m % q:
            return False
        while m % q == 0:
            m //= q
    if m != 1:                                    # the primes listed must be all the primes of p - 1
        return False
    return pow(a, p - 1, p) == 1 and all(pow(a, (p - 1) // q, p) != 1 for q, _ in qs)


def icbrt(v):
    r = int(round(v ** (1 / 3)))
    while (r + 1) ** 3 <= v:
        r += 1
    while r ** 3 > v:
        r -= 1
    return r


def ways(n):
    """(list of (s, t), factorization, certificates of the primes at or above the bound)."""
    f = factor(n)
    certs = {}
    for p in f:
        c = certify(p)
        if not check_certificate(p, c):
            raise ValueError("certificate of %d does not check" % p)
        if c != "mr13":
            certs[p] = c
    prod = 1
    for p, e in f.items():
        prod *= p ** e
    assert prod == n
    smax = icbrt(4 * n)
    divs = [1]
    for p, e in f.items():
        cur, pk = list(divs), 1
        for _ in range(e):
            pk *= p
            if pk > smax:
                break
            divs += [d * pk for d in cur if d * pk <= smax]
    out = []
    for s in sorted(divs):
        w = 4 * (n // s) - s * s
        if w >= 0 and w % 3 == 0:
            t = math.isqrt(w // 3)
            if t * t == w // 3:
                out.append((s, t))
    return out, f, certs


if __name__ == "__main__":
    for a in sys.argv[1:]:
        n = int(a)
        w, f, certs = ways(n)
        print(n, len(w), " ".join("%d %d" % x for x in w))
        print("  factors:", " * ".join("%d^%d" % (p, e) if e > 1 else str(p) for p, e in sorted(f.items())))
        for p, c in certs.items():
            print("  proof that %d is prime:" % p, json.dumps(c))
