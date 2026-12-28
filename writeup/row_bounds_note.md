# Row bounds for two ways of writing n as a sum of two cubes

> **Names.** This note was written on 23 December 2026, before the results were renamed. In the write-up
> (cabtaxi_11_12.md): Theorem A and Theorem C are the two-way and eleven-way cases of the **Cap Theorem**,
> Theorem B is the **Area Theorem**, and "Solving one row completely" (Proposition R) is the **Row Theorem**.
> The write-up has the general statements and the Lean proofs. This note is kept for its first written proofs
> and its test logs.

Ben Diebold, with Claude (Anthropic). 23 December 2026.

## What this note claims

Any two ways of writing a positive whole number n as a sum of two integer cubes, with negative numbers allowed, lie together on a row of size at most 0.8089 × n^(4/9) (Theorem A). In a second measure the row has size at most √(n/3) once n ≥ 40,000 (Theorem B).

A row is a pair of small coprime whole numbers that fixes a plane, and the two ways sit on that plane. The bounds matter for searching: to list every number up to N that has two or more ways, it is enough to walk the rows up to the bound for N. Number theorists would call these bounds on the parameters of a conic slice of the cubic surface.

A third result, Theorem C, is for numbers with at least eleven ways: some two of the ways share a row below 0.209 × n^(4/9). It is due to an outside AI referee and was checked here.

**Status.** The proofs were drafted with Claude (AI). An outside AI referee then checked every step, found both theorems correct, repeated the computer tests up to n = 10^7 with its own code, and supplied the sharper constant now used in Theorem A. Theorem C is that referee’s own result, checked here. Proposition R and the row scanner were added on 22 December. The same referee went through Proposition R step by step and reported every step as verified, and a search program of its own, built on different mathematics, reproduced the scanner’s output on four blocks of rows (45,029 pairs); the scanner has passed every computer test listed below, at small sizes and at the size of the 11-way search. No mathematician has checked any of it yet. Every lemma and both theorems were also tested by exact computer arithmetic on all 4,309,294 pairs of ways with n ≤ 1.4 × 10^14, with no exception. Whether the bounds are new is not established; see the last section.

## Setup

Everything is stated for two different ways of writing the same n, turned into four integers X0, X1, X2, X3 whose cubes add up to zero.

**A way.** Let n ≥ 1. A way is a pair of integers x ≥ y with x³ + y³ = n. Put s = x + y and t = x − y. Since x³ + y³ = (x + y)(x² − xy + y²) and x² − xy + y² = (s² + 3t²)/4 > 0:

```latex
4n = s\,(s^2 + 3t^2), \qquad s \ge 1,\quad t \ge 0,\quad s \equiv t \pmod 2 .
```

Four consequences are used later: s³ ≤ 4n; 3s·t² ≤ 4n; a way is determined by its s; and s ≡ n (mod 6), because k³ ≡ k (mod 6) for every integer k.

**Two ways.** Take two different ways (x1, y1) and (x2, y2) of the same n. Their sums differ, so name them with s1 > s2. Put

```latex
X_0 = x_1,\quad X_1 = y_1,\quad X_2 = -x_2,\quad X_3 = -y_2, \qquad \sigma = X_0 + X_1 + X_2 + X_3 = s_1 - s_2 .
```

Then X0³ + X1³ + X2³ + X3³ = 0, 0 < σ < s1, and 6 divides σ.

**Pairings, sides, rows.** The indices 0, 1, 2, 3 split into two pairs in three ways: {01|23}, {02|13}, {03|12}. For a pairing {ij|kl}, its two sides are the integers X\_i + X\_j and X\_k + X\_l. They add up to σ. Let g be their greatest common divisor, which is also gcd(X\_i + X\_j, σ). The reduced sides are |X\_i + X\_j|/g and |X\_k + X\_l|/g, and the reduced difference is d = σ/g.

No side is zero. The sides of {01|23} are s1 and −s2. The other four are x1 − x2, y1 − y2, x1 − y2 and y1 − x2. If one of them were zero the two ways would be the same; for example x1 = x2 forces y1³ = y2³.

The two sides of a pairing always have opposite signs, because u³ + v³ has the same sign as u + v and the two sums of cubes cancel. So the reduced difference d is the difference between the two reduced sides.

For each index i put

```latex
q_i = X_i^2 - \sigma X_i + \tfrac{1}{3}\sigma^2 = \bigl(X_i - \tfrac{\sigma}{2}\bigr)^2 + \tfrac{1}{12}\sigma^2 .
```

Each q\_i is a positive integer, because 3 divides σ.

## Three lemmas

Both theorems follow from one product formula, one divisibility fact and one exact identity.

**Lemma 1 (product formula).** Fix an index i. Exactly one side of each pairing does not contain X\_i. Call these three sides τ1, τ2, τ3. Then τ1 · τ2 · τ3 = σ · q\_i.

Proof. Let a, b, c be the three coordinates other than X\_i. The three sides are a + b, b + c and c + a. The identity (a + b + c)³ − a³ − b³ − c³ = 3(a + b)(b + c)(c + a), with a + b + c = σ − X\_i and a³ + b³ + c³ = −X\_i³, gives

```latex
3\,\tau_1\tau_2\tau_3 = (\sigma - X_i)^3 + X_i^3 = \sigma\,(\sigma^2 - 3\sigma X_i + 3X_i^2) = 3\,\sigma\,q_i .
```

This identity is not new. In other variables it is equation (5) of Wooley (1995) and equation (2.9) of Wooley (2000): with h = σ and y = σ − 2X\_i it reads 12·u1·u2·u3 = h(3y² + h²).

**Lemma 2 (the gcds absorb σ).** Let g1, g2, g3 be the gcds of the three pairings and d\_m = σ/g\_m. Then σ divides g1 · g2 · g3. Hence

```latex
d_1 d_2 d_3 \le \sigma^2, \qquad \frac{|\tau_1|}{g_1}\cdot\frac{|\tau_2|}{g_2}\cdot\frac{|\tau_3|}{g_3} \le q_i \quad\text{for every } i ,
```

where τ\_m is the side of pairing m that does not contain X\_i.

Proof. Fix i and a prime p, and let e be the exponent of p in σ. The exponent of p in g\_m is the smaller of e and the exponent of p in τ\_m. If some τ\_m is divisible by p^e, the three exponents add up to at least e. Otherwise they add up to the exponent of p in τ1τ2τ3, which by Lemma 1 is e plus the exponent of p in q\_i, so again at least e. So σ divides g1g2g3. Then d1d2d3 = σ³/(g1g2g3) ≤ σ², and the product of the |τ\_m|/g\_m equals σ·q\_i/(g1g2g3) ≤ q\_i.

This step is not new in essence. Wooley (1995) and Heath-Brown (1997, Section 4) distribute the factors of σ among the three sides by gcds in the same way.

**Lemma 3 (an exact identity).** Put P = s1·s2 and

```latex
E = n^2 - nP\,(s_1 + s_2) + P^2\,(s_1^2 - s_1 s_2 + s_2^2).
```

Then E > 0 and q0 · q1 · q2 · q3 = (E/(9P))².

Proof. Write q(z) = z² − σz + σ²/3 = (z − α)(z − ᾱ) with α = σ(3 + √−3)/6, so that α² = σα − σ²/3, the real part of α is σ/2 and |α|² = σ²/3. The numbers x1 and y1 are the roots of f(z) = z² − s1·z + p1, where p1 = x1·y1 = (s1³ − n)/(3s1). Hence q0·q1 = q(x1)·q(y1) = f(α)·f(ᾱ) = |f(α)|². Now f(α) = (σ − s1)α + p1 − σ²/3 = −s2·α + c with c = p1 − σ²/3, so |f(α)|² = s2²σ²/3 − s2σc + c². Put w = 3s1·c = P(2s1 − s2) − n. Then

```latex
9 s_1^2\, q_0 q_1 = w^2 - 3P\sigma w + 3P^2\sigma^2 = E ,
```

where the last step is a direct expansion using σ = s1 − s2.

The second way needs care with signs. The numbers −x2 and −y2 are the roots of z² + s2·z + p2, where p2 = x2·y2 = (s2³ − n)/(3s2). At α this polynomial equals s1·α + c2 with c2 = p2 − σ²/3. Put w2 = 3s2·c2 = P(2s2 − s1) − n. Then

```latex
9 s_2^2\, q_2 q_3 = w_2^2 + 3P\sigma w_2 + 3P^2\sigma^2 = E ,
```

with a plus sign in the middle term this time. Multiplying the two results gives the claim, and E > 0 because every q\_i > 0. Both expansions were confirmed by computer algebra.

## Theorem A: the bound with exponent 4/9

One of the three pairings has (reduced side) × (reduced difference) at most 0.8089 × n^(4/9).

**Theorem A.** Let τ1, τ2, τ3 be the three sides that do not contain X1 = y1 (the smaller number in the way with the larger sum), one from each pairing. For at least one pairing m,

```latex
\frac{|\tau_m|}{g_m}\cdot d_m \;\le\; \bigl(q_1\sigma^2\bigr)^{1/3} \;\le\; \Bigl(\frac{n\,s_1}{3}\Bigr)^{1/3} \;\le\; \frac{4^{1/9}}{3^{1/3}}\; n^{4/9} \;<\; 0.8089\; n^{4/9}.
```

Proof. Multiply the two inequalities of Lemma 2 for i = 1. The product over the three pairings of (|τ\_m|/g\_m)·d\_m is at most q1·σ², so the smallest of the three factors is at most the cube root of q1·σ².

It remains to show q1·σ² ≤ n·s1/3. Since X1 = (s1 − t1)/2 and σ = s1 − s2, we have X1 − σ/2 = (s2 − t1)/2, so

```latex
q_1\sigma^2 = \frac{\sigma^2}{4}\Bigl((s_2 - t_1)^2 + \frac{\sigma^2}{3}\Bigr).
```

Recall 0 < σ < s1, s2 ≥ 1, t1 ≥ 0 and 3s1·t1² = 4n − s1³. There are two cases.

1. t1 ≥ s2. Then (s2 − t1)² ≤ t1², so q1·σ² ≤ (s1²/4)(t1² + s1²/3) = (s1²/4)·(4n/(3s1)) = n·s1/3.
2. t1 < s2. Then (s2 − t1)² ≤ s2², so q1·σ² ≤ (3s2²σ² + σ⁴)/12 ≤ (s2 + σ)⁴/12 = s1⁴/12 ≤ n·s1/3, because every term in the expansion of (s2 + σ)⁴ is non-negative and s1³ ≤ 4n.

Finally s1 ≤ (4n)^(1/3) gives n·s1/3 ≤ (4^(1/3)/3)·n^(4/3), whose cube root is 0.80883 × n^(4/9).

The constant 0.8089 and this two-case argument are due to the outside referee; the first draft of this note had 1.3831. In the computer data the middle bound q1·σ² ≤ n·s1/3 is very nearly attained.

**What the row is.** Write v = |τ\_m|/g\_m and d = d\_m. They are coprime positive integers with v·d ≤ 0.8089 × n^(4/9), and the other reduced side of that pairing is v + d or v − d. If τ\_m = X\_i + X\_j, the theorem says

```latex
d\,(X_i + X_j) = \pm\, v\,(X_0 + X_1 + X_2 + X_3).
```

So the two ways lie on one of finitely many planes. Write r = ±v for the signed reduced side, so that X\_i + X\_j = rλ and X\_k + X\_l = (d − r)λ, and put U = X\_i − X\_j and V = X\_k − X\_l. The cubic equation becomes

```latex
\lambda\,\Bigl(\bigl[r^3 + (d-r)^3\bigr]\lambda^2 + 3r\,U^2 + 3(d-r)\,V^2\Bigr) = 0 .
```

The factor λ = 0 is the line X\_i + X\_j = X\_k + X\_l = 0, and the other factor is a conic. For all n ≤ N it is therefore enough to consider the coprime pairs (v, d) with v·d ≤ 0.8089 × N^(4/9) and the integer points of those conics. This reduces the search space. It does not by itself give a fast search.

## Theorem B: the bound √(n/3)

One of the three pairings has a product of reduced sides of at most √(n/3).

**Theorem B.** Let A\_m and B\_m be the two reduced sides of pairing m. If n ≥ 40,000, then A\_m·B\_m ≤ √(n/3) for at least one pairing m. For n < 40,000 the same inequality holds by direct computation (93 pairs of ways).

Proof. Multiply the second inequality of Lemma 2 over i = 0, 1, 2, 3. Each of the six reduced sides occurs in exactly two of the four products, so (A1B1 · A2B2 · A3B3)² ≤ q0·q1·q2·q3 = (E/(9P))² by Lemma 3. The pairing {01|23} has sides s1 and −s2, so its product of reduced sides is at most P. Hence

```latex
\min_m A_m B_m \;\le\; \min\Bigl(P,\ \bigl(E/(9P)\bigr)^{1/3}\Bigr).
```

Normalise: a = s1/n^(1/3) and b = s2/n^(1/3), both in the interval (0, 4^(1/3)\], and ε = n^(−1/6)/√3. Then P = ab·n^(2/3), √(n/3) = ε·n^(2/3), and

```latex
\frac{E}{9P} = \frac{n^{4/3}}{9}\,G, \qquad G = \frac{1}{ab} + H, \qquad H = ab\,(a^2 - ab + b^2) - (a + b).
```

The inequality (E/(9P))^(1/3) ≤ √(n/3) is the same as G ≤ 1/ε = √3·n^(1/6). There are three cases.

1. ab ≤ ε. Then P ≤ √(n/3).
2. ab > ε and H ≤ 0. Then G ≤ 1/(ab) < 1/ε.
3. ab > ε and H > 0. Multiplying H > 0 by a + b gives ab(a³ + b³) > (a + b)². Since (a + b)² ≥ 4ab, this forces a³ + b³ > 4, so the larger of a and b exceeds 2^(1/3). Since a³ + b³ ≤ 8, it also forces (a + b)² < 8ab, so the smaller of a and b is more than 3 − 2√2 times the larger. Together ab > (3 − 2√2)·2^(2/3) > 0.272, so 1/(ab) < 3.68. Also H < ab(a² − ab + b²) ≤ ab·max(a, b)² ≤ 4^(4/3) < 6.35. So G < 10.03, and 10.03 ≤ √3·n^(1/6) as soon as n ≥ 40,000.

**Remark.** The constant looks best possible. The largest value of (min A\_m·B\_m)/√n found by computer is 0.57674, at n = 117,156,306,385,027, against 1/√3 = 0.57735. This is an observation, not a proof.

## Theorem C: numbers with eleven ways

If n has at least eleven ways, two of them share a row about four times smaller than Theorem A allows for a single pair. The theorem and its proof are due to an outside AI referee (ChatGPT); the checks made here are listed after the proof.

**Theorem C.** Let n have at least eleven ways. For a pairing m write v\_m for the smaller of its two reduced sides and d\_m = σ/g\_m. Then some two of the ways, and some pairing m of them, satisfy

```latex
v_m\, d_m \;\le\; 4^{1/9}\,(F^{*})^{1/3}\, n^{4/9} \;<\; 0.209\; n^{4/9}, \qquad F^{*} = 0.0056729 .
```

Proof. Take two ways with sums s1 > s2 and the coordinate X1 = y1. The first step of Theorem A gives a pairing m with (|τ\_m|/g\_m) d\_m ≤ (q1 σ²)^(1/3), and the smaller side is at most |τ\_m|. Since y1 − σ/2 = (s2 − t1)/2,

```latex
q_1\sigma^2 = \tfrac14\,\sigma^2\left[(s_2 - t_1)^2 + \tfrac13\,\sigma^2\right].
```

Scale by (4n)^(1/3). Put a = s1/(4n)^(1/3) and b = s2/(4n)^(1/3), so 0 < b < a ≤ 1, and t1 = (4n)^(1/3) T(a) with T(a) = sqrt((1/a − a²)/3). Then

```latex
q_1\sigma^2 = 4^{1/3}\, n^{4/3}\, F(a,b), \qquad F(a,b) = (a-b)^2\left[(b - T(a))^2 + \tfrac13\,(a-b)^2\right].
```

For fixed a, F grows as b falls. With z = a − b and c = a − T(a),

```latex
\frac{\partial F}{\partial z} = 2z\left[\left(c - \tfrac32 z\right)^2 + \tfrac{5}{12}\, z^2\right] > 0 .
```

So if a and b both lie in an interval (L, H\], then F(a, b) ≤ F(a, L). At L = 0 this is F(a, 0) = a/3. Cut (0, 1\] into ten intervals with the edges 0, 0.017010, 0.044790, 0.083306, 0.133710, 0.198815, 0.285277, 0.414195, 0.762636, 0.918077, 1. On each interval the largest value of F(a, L) is at most F\*. Eleven sums give eleven points in ten intervals, so two share an interval, and for that pair v\_m d\_m ≤ (4^(1/3) n^(4/3) F\*)^(1/3). ∎

**Checks.** The referee certified F\* ≤ 0.00567287 with exact integer interval arithmetic, which gives the constant 0.2080479. That certificate was read but not re-run here. The same argument with r − 1 intervals shows that among any r ways of n some pair has a row with product below C\_r n^(4/9). For every r from 2 to 12, a partition of (0, 1\] and an upper bound for F on each of its intervals were computed and checked here in exact rational arithmetic, with a method and code separate from the referee’s. The constants are rounded up. For 11 ways, slightly different interval edges give 0.2080211:

| Ways r | Intervals | Constant C\_r |
| --- | --- | --- |
| 2 | 1 | 0.8088261 |
| 3 | 2 | 0.5647847 |
| 4 | 3 | 0.4526417 |
| 5 | 4 | 0.3694243 |
| 6 | 5 | 0.3178907 |
| 7 | 6 | 0.2836535 |
| 8 | 7 | 0.2595259 |
| 9 | 8 | 0.2408251 |
| 10 | 9 | 0.2231077 |
| 11 | 10 | 0.2080211 |
| 12 | 11 | 0.1956982 |

Real numbers sit far below these constants. Among all numbers up to 1.4 × 10^14 with exactly three ways, the largest value of (best row)/n^(4/9) is 0.107; with four ways it is 0.0076.

**What it buys.** For the 11-way value N = 261858398098545372249216 the row cap falls from 20,695,917,997 to 5,323,444,648. A scan of rows up to that cap finds at least one pair for every n < N with eleven ways. Each n found this way must then have its ways counted.

**Corollary (counting ways).** Let n ≤ N have at least m ways, and let 2 ≤ r ≤ m. Join two ways of n by an edge when their pair has a row with product below C\_r N^(4/9). Then every set of ways that meets all these edges has at least m + 1 − r members.

Proof. The ways outside such a set have no edge among them. Any r ways of n contain an edge, by the statement for r ways and n ≤ N. So fewer than r ways lie outside the set. ∎

This is how a capped search counts ways. Scan every row up to C\_r N^(4/9) and collect, for each n, the pairs found. A number with m ways must show pairs that need at least m + 1 − r ways to meet them all; ways that were never seen do not change that count. Only numbers that pass this test need an exact count of their ways. For the 11-way search with r = 9 the cap is 6,162,136,409 and the test value is 3, which only a number with at least four ways can reach.

**Two sharper statements, not certified here.** First, all three rows of a pair can be used at once. Their smaller sides are s2, (t2 − t1 − σ)/2 and (t2 + t1 − σ)/2, so Lemma 2 gives

```latex
\prod_{m=1}^{3} v_m\, d_m \;\le\; \tfrac14\; s_2\,\sigma\left[(t_2-\sigma)^2 - t_1^2\right].
```

This holds for every pair: 0 failures on all 4,309,294 pairs, with equality in 1,139,782 of them. The same pigeonhole with this product gives 0.198 for eleven ways (floating point). Second, an outside computer search that adds whole-number conditions on the gcds of the 55 pairs reports a cap of 4.1 × 10^9 for n below the 11-way value. Its inequalities were re-derived and checked here; the search itself has not been reproduced.

## Solving one row completely

A row can be solved exactly with Eisenstein integers, which turns a row bound into a finite search. This section is new and has had no outside check; the test of the resulting program is under Computer checks.

**Notation.** Let ω = (−1 + √−3)/2, with norm N(x + yω) = x² − xy + y² and trace Tr(x + yω) = 2x − y, and let θ = 1 + 2ω = √−3. Attach to an ordered pair of integers (Y0, Y1) the number α = Y1 + (Y1 − Y0)ω. Then

```latex
Y_0 + Y_1 = \mathrm{Tr}(\alpha), \qquad Y_0^3 + Y_1^3 = \mathrm{Tr}(\alpha)\, N(\alpha).
```

A quadruple (Y0, Y1, Y2, Y3) with zero sum of cubes lies on the row (A, B), for coprime 0 < A < B, when Y0 + Y1 = A h and Y2 + Y3 = −B h with an integer h ≠ 0. With α for (Y0, Y1) and β for (Y2, Y3) this says Tr α = A h, Tr β = −B h and A N(α) = B N(β).

**Proposition R.** Fix one a of norm A and one b of norm B in each class up to units. The quadruples on the row (A, B) are exactly those with

```latex
\alpha = j\, b\, c_0\, e, \qquad \beta = j\,\varepsilon\, a\, c_0\, \bar e, \qquad c_0 = \frac{L}{H}, \quad L = \theta\,\overline{P}, \quad P = B\,b\,e + \varepsilon A\, a\,\bar e ,
```

where a and b run over those representatives, ε = ±1, e is an Eisenstein integer divisible by no rational prime, H is the largest integer dividing L, and j is a nonzero integer. Choices that give h = 0 are dropped. Moreover H divides 3(B³ − A³).

Proof. Every such choice gives a quadruple on the row. First P ≠ 0, because N(B b e) = B³ N(e) differs from N(A a ē) = A³ N(e). Next Tr(c0 P) = N(P) Tr(θ)/H = 0, which reads B Tr α + A Tr β = 0, so Tr α = A h and Tr β = −B h for an integer h. Finally N(α)/N(β) = B/A, so the sum of cubes h (A N(α) − B N(β)) is zero.

Conversely take α, β on the row and let γ be their gcd in Z\[ω\], with α = γα′ and β = γβ′. Then A N(α′) = B N(β′), so N(α′) = Bk and N(β′) = Ak for an integer k ≥ 1. Let p be a prime dividing k. If p = 3 or p ≡ 2 mod 3, the single prime of Z\[ω\] above p would divide both α′ and β′, which are coprime. So p ≡ 1 mod 3 and p = π π̄; exactly one of the two, say π, divides α′, and then only π̄ divides β′.

Let e be the product of these π, each to the power v\_p(k). Then e divides α′, ē divides β′, N(e) = k, and no rational prime divides e. So α = γ b′ e and β = γ a′ ē with N(b′) = B and N(a′) = A. Write b′ = v b and a′ = v′ a with a, b the chosen representatives and units v, v′, and v′/v = ε ω^i. Replacing e by ω^i e and γ by c = γ v ω^(−i) gives α = c b e and β = ε c a ē.

The two trace conditions now say Tr(c P) = 0. The elements of trace zero are the integer multiples of θ, so c P = mθ and c = (m/N(P)) L. The rational multiples of L that lie in Z\[ω\] are the integer multiples of c0, so c = j c0.

Last, e ↦ L(e) is linear over the integers with determinant ±3(B³ − A³): the map e ↦ p e + q ē has determinant N(p) − N(q), conjugation has determinant −1, and multiplication by θ has determinant 3. If L(e) = H c0 with e primitive, then det(L) e = H adj(L) c0, so H divides det(L). ∎

**The search is finite.** Put Z = ε ā b e² and Φ = Tr Z, so |Φ| ≤ 2√(AB) N(e). With D = 3(B³ − A³), a direct computation gives

```latex
Y_0 - Y_1 = -\frac{j}{H}\left(2B^2 N(e) + A\,\Phi\right), \qquad H\,N(c_0) + \frac{D}{H}\,N(e) = \frac{3B\,|Y_0 - Y_1|}{|j|} .
```

So if every |Y\_i| is at most C, then N(e) ≤ C H/(B² − A^(3/2) B^(1/2)) and N(c0) ≤ 6BC/H. For two ways of n ≤ N one may take C = (1 + √(4N/3))/2. For each divisor H of D the candidates form a lattice: all e with L(e) ≡ 0 mod H, or, when H exceeds D/H, all c0 with adj(L) c0 ≡ 0 mod D/H. Each candidate is tested with exact integers.

## Computer checks

Every statement above was tested with exact integer arithmetic on all 4,309,294 pairs of ways with n ≤ 1.4 × 10^14, and none failed.

The pairs come from a plain search over all 3,562,451,748 representations x³ + y³ ≤ 1.4 × 10^14. The same search reproduces the known values Cabtaxi(2) to Cabtaxi(8).

| Statement | Cases checked | Result |
| --- | --- | --- |
| No side is zero; 6 divides σ | 4,309,294 | 0 failures |
| Lemma 1, all four indices | 17,237,176 | 0 failures |
| Lemma 2, σ divides g1·g2·g3 | 4,309,294 | 0 failures |
| Lemma 2, inequality, all four indices | 17,237,176 | 0 failures |
| Lemma 3, identity and E > 0 | 4,309,294 | 0 failures; also confirmed as a formal identity by computer algebra |
| Theorem A | 4,309,294 | 0 failures; largest observed value 0.7675 × n^(4/9), against the bound 0.8089 |
| Theorem B | 4,309,294 | 0 failures; largest observed value 0.57674 × √n, against the bound 0.57735 |

A computer check on finitely many cases supports the proofs but does not replace them.

An outside AI referee repeated every check up to n = 10^7 with its own code (58,919 representations, 2,012 pairs of ways, no failures). It reproduced the count of 93 pairs below 40,000 and the value 0.57674 at n = 117,156,306,385,027.

**Row scanner test.** A second program scans every row A < B with A(B − A) ≤ 0.808826 × N^(4/9) and solves each row as in Proposition R. By Theorem A it must output every pair of ways of every n ≤ N, and nothing else. Its output was compared, as a set, with the plain search that tries all sums and differences.

| N | Pairs in the plain search | Found by the row scanner | Missing | Extra |
| --- | --- | --- | --- | --- |
| 10^9 | 19,827 | 19,827 | 0 | 0 |
| 10^11 | 171,974 | 171,974 | 0 | 0 |
| 10^13 | 1,359,217 | 1,359,217 | 0 | 0 |
| 1.4 × 10^14 | 4,309,294 | 4,309,294 | 0 | 0 |

The last run solved 1,166,086 rows through 1.6 billion lattices in 2,722 processor-seconds. The agreement tests Theorem A and Proposition R together. The scanner is new code and has had no outside review. Its search region is the crude one of the last section, so it is a correctness test, not yet a fast method.

The new inequalities of the Theorem C section were also checked on all 4,309,294 pairs: the product bound for the three rows, the formulas for the smaller sides, and the rule that a prime p = 2 or p ≡ 2 mod 3 dividing one sum of n divides every sum of n, with exponents of equal parity (3,798,590 numbers, primes up to 59). No failures.

**Fast scanner and the 11-way size.** A faster version of the scanner, with elliptical search regions and an optional cap on the row product, was put through the same test. It was then tried at the size of the 11-way search, n below 261858398098545372249216. No full answer key exists there, so six windows of n just under that value, 2.4 × 10^16 wide in all, were searched by brute force (991 pairs), and the scanner was run on the rows of those pairs one row at a time.

| Check | Result |
| --- | --- |
| Every pair up to 1.4 × 10^14, full bound of Theorem A | 4,309,294 found, 0 missing, 0 extra |
| Same range, rows capped at 0.2080479 n^(4/9) with n = 1.4 × 10^14 | exactly the 4,304,397 pairs that have a row under the cap |
| 11-way size: rows of the window pairs, each row run alone | 1,749 pair-and-row cases, all found on that row |
| 11-way size: index of every lattice basis against its exact value | 66,571,496 lattices, all exact |
| Divisor lists of 268 large rows against a separate factoring | all agree |
| Among any r ways some pair has a row under C\_r n^(4/9): every number with at least three ways up to 1.4 × 10^14, r = 2 to 8 | 478,274 cases, no exception |

The row-by-row cases reach rows with larger side up to 4.3 × 10^9 and include 441 rows whose D exceeds 64 bits. The cheapest rows were run this way; rows with the most candidate points, which have small sides, were not run alone. An earlier pooled pass over 192 rows found all 114 window pairs lying on them.

One defect was found by reading the code and not by any test. In the mode used at the 11-way size, a row whose difference d is a product of two primes above 10^4 had its divisor list cut short. That is 148 of about 2.6 billion rows. It is fixed, and the divisor and index checks in the table were added because of it.

**Measured cost.** The job list of the 11-way search has 16,279 jobs under the cap 6,162,136,409 (Theorem C with r = 9). Whole jobs drawn at random from every kind of job were run on the processor type of the real run: about 4,150 processor-hours, give or take 400 (about 22 hours on 192 processor cores), and about 27 billion pair records, 0.65 terabytes. The record count comes from two measurements: the density of pairs that plain search finds just below N, and the growth of the pair count with n in the Cabtaxi(9) run. The cost table inside the job list, made from a uniform sample of rows, was right for most kinds of jobs and 2.5 to 6 times too low for those whose time sits in the number of lattices of a few heavy rows, which a uniform sample rarely meets. A plain search of the same range was measured at about 200,000 processor-hours on ordinary processors.

**Counting ways, end to end.** The whole chain was run on two known values: a capped scan, the pairs grouped by number, the test of the corollary, and an exact count of the ways of every number that passes (factor n, then try every divisor s with s³ ≤ 4n).

| Run | Cabtaxi(8) | Cabtaxi(9) |
| --- | --- | --- |
| Search limit N | 137513849003495 | 424910390480792999 |
| Cap on the row product | 610,943 | 19,386,752 |
| Certified constant the cap covers | C\_6 | C\_8 |
| Test value m + 1 − r | 3 | 2 |
| Processor time of the scan | 329 seconds | 6.2 hours |
| Numbers with at least one pair found | 3,767,354 | 117,908,607 |
| Numbers that pass the test, each counted exactly | 12,565 | 5,154,601 |
| Most ways of any number up to N | 7 | 8 |
| Ways of N + 1 | 8 | 9 |

For Cabtaxi(8), all 3,767,354 numbers were also counted, and every count equals the one in the plain-search list. For Cabtaxi(9) no full list exists, so a window of 2 × 10^13 just below N was searched by brute force; the scanner’s pairs for the numbers in that window are exactly the 2,534 window pairs that have a row under the cap. A second pass through a different route in the program (rows drawn from a table of norms, the plane cut into 5,682 jobs, each pair written once from its smallest row) gives the same output for Cabtaxi(8), byte for byte.

Both known values come out again. The two runs rest on the certified constants, on Proposition R and on the programs. None of the three has been checked by a person.

**Blind cross-check.** On 22 December four blocks of rows at the size of the 11-way search were scanned twice: here with the row scanner, and by the outside AI referee with a program of its own that solves each row through Pell equations, not through Proposition R. The referee had only the checksums of the expected files. Its four files agree with the scanner’s byte for byte: 45,029 pairs.

**Run kit.** One driver now runs the whole chain: the cap from the certificate by exact integer arithmetic, a frozen job list with a proof that the jobs cover every (A, d) once, the scan, an audit, the collate step and the exact counts. Cabtaxi(8) came out through it on two machines with identical job lists, candidate files and way files, also after a run was killed and resumed. Cabtaxi(9) came out through it on the second machine: 242 jobs, 281,911,826 pairs (A, d) covered, 129,063,177 distinct pairs of ways, 224,508 numbers that no two sums cover, and one number with nine ways, N itself. A second collate program agrees with the first on every line. An independent checker in Python, with its own grouping and its own factoring, agrees on all 224,508 numbers and their ways, and fails on three planted errors. Run again from scratch on 23 December with scanner version 11, Cabtaxi(9) came out with the same candidate lines and the same way lines, from 129,063,177 records with no repeat among them, and the independent checker passed again.

**Known-answer controls.** The Cabtaxi(9) run made with scanner version 11 was checked against lists that no row method produced. Plain search gives every pair of ways of every number below Cabtaxi(8): 4,275,693 pairs on 3,768,647 numbers. By Theorem A each of them has a row of size at most 1,554,407, far under the cap of the run, so the run must hold them all. It holds exactly these pairs, the same list by checksum; the count was worked out before the records were looked at. In the 8 × 10^12 numbers just below Cabtaxi(9), plain search finds 1,024 pairs, 3 of them with no row in the scanned region; the run holds exactly the other 1,021. Every record of the separate Cabtaxi(8) run is in it, and the 1,305 further records it holds in that range each have their smallest row above the cap of that run. The smallest numbers with at least 4, 5, 6, 7, 8 and 9 ways come out as the 4th to 9th terms of A047696. The controls fail on six planted errors. The 11-way search gets the same controls. By Theorem A its records must hold every pair of ways of every number up to 1.7 × 10^22, so they must reproduce the list below Cabtaxi(8), every record of the Cabtaxi(9) run and the known terms up to Cabtaxi(10). In the 2.4 × 10^16 numbers just below N they must be exactly the pairs that plain search found there.

**Scanner version 11.** The scanner meets each primitive solution of a row about eight times and wrote all its multiples each time. Collating drops the repeats, so no result depended on it, but at the size of the 11-way search the heaviest rows hold hundreds of millions of pairs, and on 23 December the repeats filled a disk. The scanner now keeps the set of primitive solutions already written from the row it is working on, with exact keys, and writes each one once. The set is emptied at every new row and doubles whenever it is 70 percent full. A first version with a set of fixed size failed at the real size: on the row (3,1) it caught no repeat and wrote 1.47 billion records, where the growing set writes 183 million. Version 11 writes the same set of pairs as the scanner of 22 December on all 57 jobs of the Cabtaxi(8) plan and on eight of the heaviest rows at N = 10^18, each run as in a real job, with a set forced to grow from four slots, and with tiny fixed caches. Over the whole Cabtaxi(9) run the two scanners wrote the same set of pairs in each of the 242 jobs, 129,063,177 pairs in all. On two jobs of the real job list version 11 wrote the same set as the scanner of 22 December, and on four jobs the fixed-set version did, which differs only in how the set is kept. The change has had no outside review yet.

**Checks at the size of the 11-way search.** Six windows of n just below the 11-way number N, 2.4 × 10^16 wide in all, were searched plainly: 941 numbers with two or more ways, 991 pairs of ways, lying on 2,769 rows. Scanner version 11 was run on one row at a time for the 2,147 rows with product at least 200,000 and had to return each pair from that very row. On the 2,133 rows that finished within a 60-second limit it found 2,139 of 2,139 pair-row incidences. In job mode, all 43 jobs of the real job list that must contain the 55 pairs of N have been run: they returned all 55 pairs, each once and each from the job predicted. The exact way counter and the independent checker’s recount by factoring reproduce the plain-search answer for all 941 numbers (1,907 ways) and give N its 11 known ways; the checker’s recount without factoring was run on N and on 12 of the 941. These are numbers above 64 bits, which no smaller run exercises. The longest job of the plan, the row (1,6), ran to the end: 372 million pairs, each written once. The job list of the search, made again from nothing with the final driver and scanner, is identical to the frozen one by checksum. Still open at this size: the heaviest rows of the windows, which the search checks on its own output (its records there must be exactly the plain-search pairs), and the count step on a full output.

**A second route: plain search on graphics cards.** David Curran’s program for sums of two coprime cubes ([Zenodo, 10.5281/zenodo.24971098](https://doi.org/10.5281/zenodo.24971098)) was given one switch that keeps the pairs with a common factor, which makes it a plain search for Cabtaxi numbers. Run on processors only, the changed program reproduces byte for byte the list of all n ≤ 1.4 × 10^14 with three or more ways and the list of all n with two or more ways in a window of 2.4 × 10^16 just below N. It has not been run on a graphics card here.

Reference code for Theorem B below 40,000 (Python, exact integers). It prints 93 0.

```python
from math import gcd
ways = {}
s = 1
while s**3 < 4*40000:
    t = s % 2
    while s*(s*s + 3*t*t) < 4*40000:
        ways.setdefault(s*(s*s + 3*t*t)//4, []).append((s, t))
        t += 2
    s += 1
pairs = fails = 0
for n, w in ways.items():
    w.sort(reverse=True)
    for i in range(len(w)):
        for j in range(i + 1, len(w)):
            (s1, t1), (s2, t2) = w[i], w[j]
            X = ((s1 + t1)//2, (s1 - t1)//2, -(s2 + t2)//2, -(s2 - t2)//2)
            areas = []
            for (i0, j0, k0, l0) in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
                p, r = X[i0] + X[j0], X[k0] + X[l0]
                g = gcd(p, r)
                areas.append(abs(p*r)//(g*g))
            pairs += 1
            fails += 3*min(areas)**2 > n
print(pairs, fails)
```

## What is not claimed, and sources

Novelty is not claimed. Lemma 1 is equation (5) of Wooley (1995) in other variables, and the gcd step of Lemma 2 is used by Wooley (1995) and by Heath-Brown (1997, Section 4). Heath-Brown bounds the conic parameters in terms of the size of the largest coordinate. That gives the exponent 4/9 for non-negative cubes, but only 2/3 when negative cubes are allowed, because the coordinates can then be as large as √n. What may be new is the bound in terms of n for cubes of either sign (Theorem A), and Lemma 3 with Theorem B.

An outside AI referee reports that it found neither bound in the papers it examined: Heath-Brown (1997), Wooley (1995, 2000), Hooley (1980, 2007), Browning (2002), Browning and Heath-Brown (2005) and Salberger (2008, 2023). Its assessment is that Theorem A is an elementary refinement of known machinery and that Theorem B is potentially original. This is not a priority determination, and no mathematician has reviewed the note.

Also not claimed: a count of the numbers up to x that have two ways, a search program that has finished the range of the next cabtaxi number, or any new cabtaxi number.

Open question for a reader who knows the literature: are Theorem A or Theorem B already known, or immediate from known results?

Sources. These three were read as automatic summaries of their full text, not the text itself. The other papers named above were examined only by the outside referee.

- [Wooley 1995](https://doi.org/10.1155/S1073792895000146), Sums of two cubes, International Mathematics Research Notices 1995, pages 181 to 185. Its equation (5) is Lemma 1. Its theorem is for non-negative cubes.
- [Heath-Brown 1997](https://doi.org/10.4064/aa-79-1-17-30), The density of rational points on cubic surfaces, Acta Arithmetica 79.
- [Wooley 2000](https://doi.org/10.1007/s006050050016), Sums and differences of two cubic polynomials, Monatshefte für Mathematik 129. It proves a bound with exponent 5/9 for the count of integers up to x that have two essentially different representations, with integers of either sign allowed. It states no bound for a single pair of representations.
