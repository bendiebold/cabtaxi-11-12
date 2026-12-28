/* waysc.c : independent count of the ways of each n (4n = s(s^2+3t^2), s | n, s <= (4n)^(1/3)), by its own factoring.
   No line shared with ways2.c. Input: binary file of records {u64 lo, u64 hi} (n = hi*2^64 + lo, n < 2^100).
   Output (stdout): "hist k count" lines, then "top n k s1 t1 s2 t2 ..." for every n with >= TOPK ways, then "done N". */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

typedef unsigned __int128 u128;
#define TOPK 10
#define MAXF 64

static u128 mulmod(u128 a, u128 b, u128 m) {            /* a, b < m < 2^100: three 26-bit pieces keep every value < 2^127 */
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
static int is_prime(u128 n) {                            /* deterministic Miller-Rabin for n < 3.3e24 (first 13 primes) */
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
static int nf; static u128 fp[MAXF]; static int fe[MAXF];
static void addf(u128 p) { for (int i = 0; i < nf; i++) if (fp[i] == p) { fe[i]++; return; } fp[nf] = p; fe[nf++] = 1; }
static unsigned PR[200]; static int npr;
static void factor(u128 n) {
    if (!npr) for (unsigned p = 2; p < 1000; p++) { int isp = 1; for (unsigned q = 2; q * q <= p; q++) if (p % q == 0) { isp = 0; break; } if (isp) PR[npr++] = p; }
    for (int ip = 0; ip < npr; ip++) {
        unsigned p = PR[ip];
        if ((u128)p * p > n) break;
        while (n % p == 0) { addf(p); n /= p; }
    }
    u128 st[MAXF]; int sp = 0;
    if (n > 1) st[sp++] = n;
    while (sp) {
        u128 m = st[--sp];
        if (m == 1) continue;
        if (is_prime(m)) { addf(m); continue; }
        u128 d = rho(m);
        st[sp++] = d; st[sp++] = m / d;
    }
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

int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "rb");
    if (!f) return 2;
    static uint64_t hist[256];
    uint64_t rec[2], N = 0;
    u128 divs[200000], ws[256], wt[256];
    while (fread(rec, 8, 2, f) == 2) {
        u128 n = ((u128)rec[1] << 64) | rec[0];
        N++;
        nf = 0; factor(n);
        u128 smax = icbrt(4 * n);
        int nd = 1; divs[0] = 1;
        for (int i = 0; i < nf; i++) {
            int cur = nd; u128 pk = 1;
            for (int e = 0; e < fe[i]; e++) {
                pk *= fp[i];
                if (pk > smax) break;
                for (int j = 0; j < cur; j++) { u128 d = divs[j] * pk; if (d <= smax && nd < 200000) divs[nd++] = d; }
            }
        }
        int k = 0;
        for (int j = 0; j < nd; j++) {
            u128 s = divs[j];
            u128 a = 4 * (n / s), b = s * s;
            if (a < b) continue;
            u128 w = a - b;
            if (w % 3) continue;
            u128 t = isqrt128(w / 3);
            if (3 * t * t == w && k < 256) { ws[k] = s; wt[k] = t; k++; }
        }
        for (int i = 1; i < k; i++) for (int j = i; j > 0 && ws[j - 1] > ws[j]; j--) { u128 t1 = ws[j]; ws[j] = ws[j - 1]; ws[j - 1] = t1; t1 = wt[j]; wt[j] = wt[j - 1]; wt[j - 1] = t1; }
        hist[k]++;
        if (k >= TOPK) {
            fputs("top ", stdout); pr(n); printf(" %d", k);
            for (int i = 0; i < k; i++) { putchar(' '); pr(ws[i]); putchar(' '); pr(wt[i]); }
            putchar('\n');
        }
    }
    for (int k = 0; k < 256; k++) if (hist[k]) printf("hist %d %llu\n", k, (unsigned long long)hist[k]);
    printf("done %llu\n", (unsigned long long)N);
    return 0;
}
