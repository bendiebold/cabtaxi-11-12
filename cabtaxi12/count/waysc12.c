/* waysc12.c : second, separate count of the ways of each candidate n (4n = s(s^2+3t^2), s | n, s <= (4n)^(1/3)).
   It grew out of waysc.c of the Cabtaxi(11) package and shares no line with ways2.c or kcount.c.
   Input (file named on the command line): records of 72 bytes
       u64 n low, u64 n high, u32 v, u32 0, u32 sum[12]      n < 2^95; the first min(v, 12) sums are divisors of n already seen
   The seen sums only help the factoring: their primes are taken out of n first.  Every prime used is proved prime by Miller-Rabin
   with the first 13 primes as bases, which is a proof below 3.3e24; a larger cofactor is not accepted and the number is reported
   as "big".  The product of the primes found must equal n.
   Output (stdout): "top n k s1 t1 s2 t2 ..." for every n with at least TOPK ways (TOPK = second argument, default 9),
                    "big n" for every number left open, "hist k count" lines, "digest A B C" and "done N".
   The digest is the sum over all numbers of a mix of (n, k), the same mix kcount.c uses: equal digests mean equal way counts
   for every number. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

typedef unsigned __int128 u128;
#define MAXF 96
#define MAXDIV 2000000
#define PROVEN (((u128)33) << 76)                        /* 2.49e24 < 3.3e24 */

static u128 mulmod(u128 a, u128 b, u128 m) {            /* a, b < m < 2^100: four 26-bit pieces keep every value < 2^127 */
    if (m < (((u128)1) << 63)) return a * b % m;         /* a, b < 2^63: the product fits */
    u128 r = 0;
    for (int sh = 78; sh >= 0; sh -= 26) {
        u128 c = (b >> sh) & ((((u128)1) << 26) - 1);
        r = ((r << 26) % m + a * c % m) % m;
    }
    return r;
}
static u128 powmod(u128 a, u128 e, u128 m) {
    u128 r = 1 % m;
    a %= m;
    while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
    return r;
}
static int is_prime(u128 n) {                            /* Miller-Rabin, first 13 primes: a proof for n < 3.3e24 */
    static const unsigned P[13] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41};
    if (n < 2) return 0;
    for (int i = 0; i < 13; i++) if (n % P[i] == 0) return n == P[i];
    u128 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 13; i++) {
        u128 x = powmod(P[i], d, n);
        if (x == 1 || x == n - 1) continue;
        int ok = 0;
        for (int j = 1; j < s; j++) { x = mulmod(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
static u128 gcd128(u128 a, u128 b) { while (b) { u128 t = a % b; a = b; b = t; } return a; }
static u128 rho(u128 n) {                                /* Brent's variant of Pollard rho */
    if ((n & 1) == 0) return 2;
    for (u128 c = 1;; c++) {
        u128 y = 2, x, ys = 2, q = 1, g = 1; uint64_t r = 1;
        do {
            x = y;
            for (uint64_t i = 0; i < r; i++) y = (mulmod(y, y, n) + c) % n;
            uint64_t k = 0;
            do {
                ys = y;
                for (uint64_t i = 0; i < 128 && i < r - k; i++) { y = (mulmod(y, y, n) + c) % n; q = mulmod(q, x > y ? x - y : y - x, n); }
                g = gcd128(q, n); k += 128;
            } while (k < r && g == 1);
            r <<= 1;
        } while (g == 1);
        if (g == n) {
            do { ys = (mulmod(ys, ys, n) + c) % n; g = gcd128(x > ys ? x - ys : ys - x, n); } while (g == 1);
        }
        if (g != n) return g;
    }
}
static int nf; static u128 fpr[MAXF]; static int fe[MAXF];
static void addf(u128 p) { for (int i = 0; i < nf; i++) if (fpr[i] == p) { fe[i]++; return; } if (nf >= MAXF) { fprintf(stderr, "too many prime factors\n"); exit(5); } fpr[nf] = p; fe[nf++] = 1; }
static unsigned PR[200]; static int npr;
/* the prime factors of m (any size below 2^95) onto a list; returns 0 if a cofactor at or above the proven bound turns up */
static int split(u128 m, u128 *out, int *no) {
    u128 st[MAXF]; int sp = 0;
    for (int ip = 0; ip < npr; ip++) { unsigned p = PR[ip]; if ((u128)p * p > m) break; while (m % p == 0) { out[(*no)++] = p; m /= p; } }
    if (m > 1) st[sp++] = m;
    while (sp) {
        u128 c = st[--sp];
        if (c == 1) continue;
        if (is_prime(c)) { if (c >= PROVEN) return 0; out[(*no)++] = c; continue; }
        if (c >= (((u128)1) << 95)) return 0;
        u128 d = rho(c);
        if (d <= 1 || d >= c || c % d) { fprintf(stderr, "rho gave no divisor\n"); exit(4); }
        st[sp++] = d; st[sp++] = c / d;
    }
    return 1;
}
static int factor(u128 n, const uint32_t *sum, int v) {
    u128 q = n, pl[MAXF]; int np;
    for (int a = 0; a < v; a++) {                        /* primes of the seen sums first */
        if (sum[a] < 2) continue;
        np = 0; if (!split(sum[a], pl, &np)) return 0;
        for (int i = 0; i < np; i++) while (q % pl[i] == 0) { addf(pl[i]); q /= pl[i]; }
    }
    np = 0; if (!split(q, pl, &np)) return 0;
    for (int i = 0; i < np; i++) addf(pl[i]);
    u128 chk = 1; for (int i = 0; i < nf; i++) for (int e = 0; e < fe[i]; e++) chk *= fpr[i];
    if (chk != n) { fprintf(stderr, "the primes found do not multiply to n\n"); exit(4); }
    return 1;
}
static u128 icbrt(u128 v) {
    u128 r = (u128)cbrtl((long double)v);
    while ((r + 1) * (r + 1) * (r + 1) <= v) r++;
    while (r * r * r > v) r--;
    return r;
}
static u128 isqrt128(u128 v) {
    u128 r = (u128)sqrtl((long double)v);
    while ((r + 1) * (r + 1) <= v) r++;
    while (r * r > v) r--;
    return r;
}
static void pr(u128 v) { char b[48]; int i = 47; b[i] = 0; if (!v) b[--i] = '0'; while (v) { b[--i] = '0' + (int)(v % 10); v /= 10; } fputs(b + i, stdout); }
static inline uint64_t mix(uint64_t x) { x ^= x >> 30; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 27; x *= 0x94D049BB133111EBULL; x ^= x >> 31; return x; }
static u128 divs[MAXDIV];
#define INV3 ((((u128)0xAAAAAAAAAAAAAAAAULL) << 64) | 0xAAAAAAAAAAAAAAABULL)     /* 3 * INV3 = 1 mod 2^128 */

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    int TOPK = argc > 2 ? atoi(argv[2]) : 9;
    FILE *f = fopen(argv[1], "rb");
    if (!f) return 2;
    for (unsigned p = 2; p < 1000; p++) { int isp = 1; for (unsigned q = 2; q * q <= p; q++) if (p % q == 0) { isp = 0; break; } if (isp) PR[npr++] = p; }
    static uint64_t hist[1024];
    static unsigned char sq4095[4095]; uint64_t SQ64 = 0;
    for (unsigned t = 0; t < 4095; t++) sq4095[t * t % 4095u] = 1;
    for (unsigned t = 0; t < 64; t++) SQ64 |= 1ULL << (t * t & 63u);
    struct { uint64_t lo, hi; uint32_t v, pad; uint32_t sum[12]; } rec;
    if (sizeof rec != 72) return 2;
    uint64_t N = 0, nbig = 0, d1 = 0, d2 = 0, dx = 0;
    u128 ws[1024], wt[1024];
    while (fread(&rec, 72, 1, f) == 1) {
        u128 n = ((u128)rec.hi << 64) | rec.lo;
        N++;
        if (n == 0 || n >= (((u128)1) << 95)) { fprintf(stderr, "n out of range\n"); return 3; }
        int v = rec.v < 12 ? (int)rec.v : 12;
        for (int a = 0; a < v; a++) if (rec.sum[a] == 0 || n % rec.sum[a]) { fprintf(stderr, "a seen sum does not divide n\n"); return 7; }
        nf = 0;
        if (!factor(n, rec.sum, v)) { nbig++; fputs("big ", stdout); pr(n); putchar('\n'); continue; }
        u128 smax = icbrt(4 * n);
        int nd = 1; divs[0] = 1;
        for (int i = 0; i < nf; i++) {
            int cur = nd; u128 pk = 1;
            for (int e = 0; e < fe[i]; e++) {
                pk *= fpr[i];
                if (pk > smax) break;
                for (int j = 0; j < cur; j++) { u128 d = divs[j] * pk; if (d <= smax) { if (nd >= MAXDIV) { fprintf(stderr, "too many divisors\n"); return 5; } divs[nd++] = d; } }
            }
        }
        int k = 0;
        /* A way has s = n (mod 6): 4n = s^3 + 3 s t^2 gives n = s (mod 3), and s | n forces s, t and n to have one parity.
           So divisors in other classes are passed over before the division.  After it, w = 4n/s - s^2 must be 3 z with z a
           square: w mod 3 is read from its two halves (2^64 = 1 mod 3), z = w/3 is taken by the inverse of 3 mod 2^128
           (exact when 3 | w), and z must be a square modulo 64 and modulo 4095 = 9*5*7*13 (2^64 = 16 mod 4095) before the
           square root is taken.  These tests only pass over numbers that cannot be squares. */
        unsigned n6 = (unsigned)(n % 6);
        for (int j = 0; j < nd; j++) {
            u128 s = divs[j];
            if ((unsigned)((uint64_t)s % 6) != n6) continue;
            u128 a = 4 * (n / s), b = s * s;
            if (a < b) continue;
            u128 w = a - b;
            if (((uint64_t)(w >> 64) % 3 + (uint64_t)w % 3) % 3) continue;
            u128 z = w * INV3;
            if (!((SQ64 >> ((unsigned)z & 63u)) & 1u)) continue;
            if (!sq4095[(unsigned)(((uint64_t)(z >> 64) % 4095u * 16u + (uint64_t)z % 4095u) % 4095u)]) continue;
            u128 t = isqrt128(z);
            if (t * t == z) {
                if (3 * z != w || s * (s * s + 3 * t * t) != 4 * n) { fprintf(stderr, "way check failed\n"); return 6; }
                if (k >= 1024) { fprintf(stderr, "too many ways\n"); return 5; } ws[k] = s; wt[k] = t; k++; }
        }
        for (int a = 0; a < v; a++) { int found = 0; for (int i = 0; i < k; i++) if (ws[i] == rec.sum[a]) { found = 1; break; } if (!found) { fprintf(stderr, "a seen sum is not the sum of a way\n"); return 8; } }
        for (int i = 1; i < k; i++) for (int j = i; j > 0 && ws[j - 1] > ws[j]; j--) { u128 t1 = ws[j]; ws[j] = ws[j - 1]; ws[j - 1] = t1; t1 = wt[j]; wt[j] = wt[j - 1]; wt[j - 1] = t1; }
        hist[k]++;
        { uint64_t a = mix(rec.lo ^ 0x9E3779B97F4A7C15ULL), b = mix(rec.hi + 0xD1B54A32D192ED03ULL), c = mix((uint64_t)k + 0x51ED27ULL);
          uint64_t h1 = mix(a + 2 * b + 3 * c), h2 = mix(a ^ (b << 1) ^ (c >> 1) ^ 0x632BE59BD9B4E019ULL);
          d1 += h1; d2 += h2; dx ^= h1; }
        if (k >= TOPK) {
            fputs("top ", stdout); pr(n); printf(" %d", k);
            for (int i = 0; i < k; i++) { putchar(' '); pr(ws[i]); putchar(' '); pr(wt[i]); }
            putchar('\n');
        }
    }
    for (int k = 0; k < 1024; k++) if (hist[k]) printf("hist %d %llu\n", k, (unsigned long long)hist[k]);
    printf("digest %llu %llu %llu\n", (unsigned long long)d1, (unsigned long long)d2, (unsigned long long)dx);
    printf("big_count %llu\n", (unsigned long long)nbig);
    printf("done %llu\n", (unsigned long long)N);
    return 0;
}
