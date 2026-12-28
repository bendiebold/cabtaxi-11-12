# The theorems, stated

Proofs are in `writeup/cabtaxi_11_12.md`. Lean 4 proofs are in `lean/`. Every Lean name below is in the namespace
`Cab`. No mathematician has reviewed these statements or compared the Lean versions with the written ones.

## Setting

A **way** of a positive whole number n is a pair of integers x >= y with x^3 + y^3 = n. Write s = x + y.

Two ways with sums s1 > s2 give four numbers x1, y1, -x2, -y2 whose cubes add to zero. They split into two
pairs in three ways (**pairings**). The two pair sums of a pairing are its **sides**: (s1, -s2),
(x1 - x2, y1 - y2), (x1 - y2, y1 - x2). The sides of a pairing have opposite signs and add to s1 - s2.

For sides p, p' let g = gcd(|p|, |p'|), A = min(|p|, |p'|)/g, B = max(|p|, |p'|)/g and d = B - A. The pair lies
on the **row** (A, B), and A x d is the **row product**.

## The Cap Theorem

For r from 2 to 12 and every n >= 1: among any r ways of n, two lie on a row, in one of the three pairings,
with

    (A d)^9 <= C_r^9 n^4

| r | C_r | r | C_r |
| --- | --- | --- | --- |
| 2 | 0.8088261 | 8 | 0.2595259 |
| 3 | 0.5647847 | 9 | 0.2408251 |
| 4 | 0.4526417 | 10 | 0.2231077 |
| 5 | 0.3694243 | 11 | 0.2080211 |
| 6 | 0.3178907 | 12 | 0.1956982 |
| 7 | 0.2836535 | | |

For two ways the bound is exact: 27 (A d)^9 <= 4 n^4.

**At the size of the search.** Let N = 261858398098545372249216 and K = 6162136409. Among any nine ways of a
number n <= N, two lie on a row with A d <= K. So whichever two ways of an eleven-way number are set aside,
two of the others lie on a row under the cap.

Lean: `cap_theorem`, `pair_cap_exact`, `nine_cap_rows`, `ten_cover_two_rows`, `eleven_cover_three_rows`,
`cover_rows`. For the search for 12: `ten_cap_rows_12`, `eleven_cover_two_rows_12`, `twelve_cover_three_rows_12`.

## The Row Theorem

Let w = (-1 + sqrt(-3))/2, with norm N(x + y w) = x^2 - x y + y^2 and trace Tr(x + y w) = 2x - y, and let
theta = 1 + 2w. To a pair of integers (Y0, Y1) attach alpha = Y1 + (Y1 - Y0) w.

Four integers Y0, Y1, Y2, Y3 whose cubes add to zero lie on the row (A, B), for coprime 0 < A < B, when
Y0 + Y1 = A h and Y2 + Y3 = -B h with an integer h != 0. Let alpha belong to (Y0, Y1) and beta to (Y2, Y3).

Fix one a of norm A and one b of norm B in each class up to units. The quadruples on the row (A, B) are
exactly those with

    alpha = j b c0 e,    beta = j eps a c0 conj(e),    c0 = L / H,    L = theta conj(P),    P = B b e + eps A a conj(e)

where eps = +1 or -1, e is an Eisenstein integer divisible by no rational prime, H is the largest integer
dividing L, and j is a nonzero integer. Moreover H divides 3 (B^3 - A^3), and

    H (Y0 - Y1) = -j Qu(e),    Qu(e) = 2 B^2 N(e) + A eps Tr(conj(a) b e^2) > 0
    H^2 N(c0) + 3 (B^3 - A^3) N(e) = 3 B Qu(e)

So for each divisor H the candidates are the points of a lattice inside an ellipse. A row holds a solution only
when A and B are both norms.

Lean: `row_theorem` (every quadruple on a row has such parameters), `row_theorem_sound` (every such choice
gives a quadruple on the row), `RowParam.H_dvd`, `RowParam.ellipse`, `RowParam.second`, `Qu_pos`,
`RowParam.bound_e`, `RowParam.bound_c0`, `onRow_marked`.

## From the two theorems to the claim

Let `Rec` be the set of pairs the search recorded.

- `RowsSolved N K Rec`: on every row with A (B - A) <= K and (B - A)^3 < 4N, every quadruple that comes from two
  ways of some n <= N was found and its pair recorded.
- `CountClean N m Rec`: no n < N whose records have cover number at least 2 has m ways.

Lean proves: `RowsSolved N11 6162136409 Rec` and `CountClean N11 11 Rec` together give
`IsCabtaxi 11 N11` (theorem `cabtaxi11_of_rows`). The two hypotheses are statements about program output.
They are what the computation is for, and Lean does not check them.

The same reduction is proved for the second value: `cabtaxi12_of_rows`, with N12 = 1796086752557922708257372544
and the cap 289433581691. The run in `cabtaxi12/` is the computation its two hypotheses stand for.

## The Area Theorem

For every pair of ways of n, some pairing has A x B <= sqrt(n / 3). The written proof covers n >= 40,000 and a
direct check covers the 93 pairs below that. The search does not use this result, and it is not in Lean.

## Added on 27 December 2026

These are not used by the two claims. Written proofs: write-up, sections 7(b), 8, 9 and 10.

**Completeness by number of ways.** Let the scan be complete at (N, K), and let 2 <= r <= 12. A number n <= N
with r + 1 ways and C_r^9 n^4 <= K^9 has cover number at least 2 in the records. So the list of numbers with
r + 1 or more ways is complete up to any X <= N with C_r^9 X^4 <= K^9. Lean: `coverTwo_of_ways`,
`ways_list_complete`.

**Scaled-cover lemma.** Let n = g^3 m with g > 0, let 2 <= r <= 12, and let r + j ways of n be divisible by g.
If C_r^9 m^4 <= K^9 then, whichever j ways are set aside, two of the others lie on a row with A d <= K.
Lean: `scaled_cover`.

**Sums of two positive cubes.** Let X7 = 809766799448453918141249261, the largest whole number with
C_6^9 X^4 <= K^9 at K = 289433581691. If the scan for Cabtaxi(12) is complete and the count finds no candidate
up to X7 with seven ways in positive cubes, then no n <= X7 has seven such ways, and Taxicab(7) > X7.
Lean: `X7_cap`, `X7_sharp`, `no_seven_positive_ways`, `taxicab7_gt_of_scan`.

**Ways and points.** The ways of M j^3 are the rational points of x^3 + y^3 = M whose denominator divides j,
each multiplied by j (a point and its mirror image counted once). Written proof only.

**Upper bounds for Cabtaxi(13) to Cabtaxi(100).** For each r from 13 to 100 the number `cand r` has at least r
ways, so Cabtaxi(r) <= `cand r`. Lean: `hasWays_of_check`, `cand_hasWays`, `cabtaxi_le_cand`. That each number
is the least of its family is a computation and is not in Lean.
