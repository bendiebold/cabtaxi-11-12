# CabLean: the mathematics behind Cabtaxi(11) and Cabtaxi(12), checked in Lean 4

Claim: **Cabtaxi(11) = 261858398098545372249216**, the least positive whole number that is a sum of two
integer cubes (negative cubes and zero allowed) in eleven ways.

This folder holds the part of the claims that is mathematics. All 34 files (9,793 lines) compile with
`lake build` (Lean 4.38.0-rc2, Mathlib), with no `sorry` and no `native_decide`. `#print axioms` on each of the
47 headline theorems lists only `propext`, `Classical.choice` and `Quot.sound` (file `axioms.txt`).
The numbers with 13 to 100 ways are checked with `decide +kernel`: the kernel itself evaluates the test, and no
axiom is added.

The proofs were written by an AI (Claude) at Ben Diebold's direction. No mathematician has reviewed them.
Lean checks that the proofs prove the statements as written. A reader still has to check that the statements
say what the write-up claims. The definitions to read for that are listed below. They are short.

## What Lean proves, and what it assumes

**Proved.** The claim follows from two statements about what the search programs printed:

    theorem Cab.cabtaxi11_of_rows (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
        (hrows : RowsSolved N11 6162136409 Rec) (hcount : CountClean N11 11 Rec) :
        IsCabtaxi 11 N11

- `RowsSolved N K Rec`: on every row of the table (coprime 0 < A < B, A (B - A) <= K, (B - A)^3 < 4N), every
  quadruple that comes from two ways of some n <= N was found, and the pair was recorded in `Rec`.
- `CountClean N m Rec`: no n < N whose records have cover number at least 2 has m ways.

**Assumed.** Those two statements. They are about program output, and Lean does not check them. The Row Theorem
says exactly which parameters the row solver has to visit, so `RowsSolved` comes down to this: the C program
visits every one of them inside the proved bounds and writes down what it finds.

## The definitions to audit

    def IsWayC (n : ℤ) (w : ℤ × ℤ) : Prop := w.1 ^ 3 + w.2 ^ 3 = n ∧ 0 < w.1 + w.2 ∧ 0 ≤ w.1 - w.2

    def HasWays (n : ℤ) (r : ℕ) : Prop :=
      ∃ W : Finset (ℤ × ℤ), (∀ w ∈ W, IsWayC n w) ∧ r ≤ W.card

    def IsCabtaxi (m : ℕ) (n : ℤ) : Prop :=
      0 < n ∧ HasWays n m ∧ ∀ k : ℤ, 0 < k → k < n → ¬ HasWays k m

    def rowProd (p p' : ℤ) : ℕ :=
      (min p.natAbs p'.natAbs / Nat.gcd p.natAbs p'.natAbs)
        * ((max p.natAbs p'.natAbs - min p.natAbs p'.natAbs) / Nat.gcd p.natAbs p'.natAbs)

    def CoverTwo (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) (n : ℤ) : Prop :=
      ∀ w : ℤ × ℤ, ∃ w1 w2, Rec n w1 w2 ∧ w1 ≠ w ∧ w2 ≠ w

    def CountClean (N : ℤ) (m : ℕ) (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) : Prop :=
      ∀ n, 0 < n → n < N → CoverTwo Rec n → ¬ HasWays n m

    def OnRow (A B Y0 Y1 Y2 Y3 : ℤ) : Prop :=
      Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 = 0 ∧ ∃ h : ℤ, h ≠ 0 ∧ Y0 + Y1 = A * h ∧ Y2 + Y3 = -(B * h)

`IsPairing Y0 Y1 Y2 Y3 w1 w2` lists the six quadruples made from two ways (three pairings, two orders each), and
`RowsSolved` is stated with it. Both are in `CabLean/RowLink.lean`. `N11` and its ways are in `CabLean/Basic.lean`.
`IsWayC` is in `Cap10Main.lean`, `rowProd` in `Cap10Row.lean`, the rest in `Top.lean`.

`IsCabtaxi m n` says: n is the least positive whole number with at least m ways. N11 has exactly eleven
(divisor enumeration, `checks/check_claim.py`), so "at least" and "exactly" give the same answer here.

## The theorems

A *way* of n is a pair of integers (x, y) with x^3 + y^3 = n, x + y > 0 and x >= y. Two ways with sums s1 > s2
have three pairings, with sides (s1, -s2), (x1 - x2, y1 - y2), (x1 - y2, y1 - x2). `rowProd p p'` is the row
product the search program uses: with g = gcd(|p|, |p'|), A = min/g and B = max/g, it is A (B - A).

### The claim

| Theorem | Statement |
| --- | --- |
| `Cab.cabtaxi11_of_rows` | Rows solved and counts clean give Cabtaxi(11) = N11. |
| `Cab.cabtaxi11_of_scan` | The same from `ScanComplete` (every pair on a row under the cap is recorded). |
| `Cab.scanComplete_of_rowsSolved` | `RowsSolved` gives `ScanComplete`. |
| `Cab.ten_way_list_complete` | Under the same assumptions, a positive n <= N11 has ten ways exactly when it is one of the 37 listed numbers. |
| `Cab.cabtaxi12_of_rows` | The same reduction for N12 = 19^3 N11 at the cap 289433581691. The search was run from 25 to 27 December 2026 (`../cabtaxi12/`). |
| `Cab.hasWays_N11`, `Cab.hasWays_N12` | N11 has eleven ways. N12 has twelve. |
| `Cab.list37_hasWays` | Each of the 37 numbers has its listed ways (36 with ten, N11 with eleven). |

### The Cap Theorem (which rows matter)

| Theorem | Statement |
| --- | --- |
| `Cab.cap_theorem` | For 2 <= r <= 12 and every n: among any r ways, two lie on a row with p^9 <= C_r^9 n^4. |
| `Cab.pair_cap_exact` | Two ways: 27 p^9 <= 4 n^4. |
| `Cab.nine_cap_rows` | Nine ways of n <= N11: a row with product <= 6162136409. |
| `Cab.ten_cover_two_rows` | Ten ways of n <= N11: cover number at least 2. |
| `Cab.eleven_cover_three_rows` | Eleven ways of n <= N11: cover number at least 3. |
| `Cab.eleven_cover_two_rows` | Eleven ways of n <= N11: cover number at least 2, from the 31-box certificate alone. |
| `Cab.ten_cap_rows_12`, `Cab.eleven_cover_two_rows_12`, `Cab.twelve_cover_three_rows_12` | The same for n <= N12 and the cap 289433581691. |
| `Cab.cover_rows` | The cover-number rule for any certificate. |

Constants C_2 ... C_12: 0.8088261, 0.5647847, 0.4526417, 0.3694243, 0.3178907, 0.2836535, 0.2595259,
0.2408251, 0.2231077, 0.2080211, 0.1956982.

### The Row Theorem (each row is solved by a formula)

In the project's notes and letters this is "Proposition R", which is why the file is `PropR.lean`.

| Theorem | Statement |
| --- | --- |
| `Cab.row_theorem` (= `Cab.propR`) | Every quadruple on a row (A, B) is alpha = j b c0 e, beta = j eps a c0 conj(e), with N(a) = A, N(b) = B, e and c0 primitive, H c0 = theta conj(B b e + eps A a conj(e)); for every choice of a and b in their classes up to units. |
| `Cab.row_theorem_sound` (= `Cab.RowParam.sound`) | Every such choice of parameters gives a quadruple with zero sum of cubes and sides A h, -B h. |
| `Cab.RowParam.H_dvd` | H divides 3 (B^3 - A^3). |
| `Cab.RowParam.ellipse` | H (Y0 - Y1) = -j Qu(e), with Qu(e) = 2 B^2 N(e) + A eps Tr(conj(a) b e^2). |
| `Cab.RowParam.second` | H^2 N(c0) + 3 (B^3 - A^3) N(e) = 3 B Qu(e). |
| `Cab.Qu_pos` | Qu(e) > 0 for e != 0. |
| `Cab.RowParam.bound_e`, `Cab.RowParam.bound_c0` | The two regions the program walks. |
| `Cab.onRow_marked` | A row that holds any quadruple has A and B passing the rule of the norm table. |

### The lattice tree of the Cabtaxi(12) search program

These seven are not used by the Cabtaxi(11) claim. The program written for the Cabtaxi(12) search (`rerun/rs17.c`)
builds the lattices of a row as a tree over the divisors m of a number D, from m to m p with p prime, and skips
a branch when the lattice at its root has no vector short enough. The lattice of a node is
L(m) = { z in Z^2 : M z = 0 (mod m) } for a fixed 2 by 2 integer matrix M. A basis g1, g2 is carried with its
exact quotients q = M g / m.

| Theorem | Statement |
| --- | --- |
| `Cab.nodeLat_anti` | L(m') lies inside L(m) when m divides m'. |
| `Cab.child_iff` | x g1 + y g2 lies in L(m p) exactly when p divides x q1 + y q2, in both coordinates. This is the test the program makes modulo p. |
| `Cab.gen_child_same` | If p divides both quotients, the same basis generates L(m p). |
| `Cab.gen_child_full` | If p does not divide det(q1 q2), then p g1, p g2 generate L(m p). |
| `Cab.gen_child_row_zero`, `Cab.gen_child_row` | If membership is one condition p divides x t1 + y t2: when p divides t1, g1 and p g2 generate L(m p); otherwise p g1 and g2 + s g1 do, with s = -t2 / t1 (mod p). |
| `Cab.prune_branch` | If every nonzero vector of L(m) has f > T, then for every multiple m' of m and every T' <= T, every nonzero vector of L(m') has f > T'. With f the form of the ellipse and T the largest ellipse bound in the branch, no lattice of the branch has a point to find. |

In the two `gen_child_row` cases one new basis vector is assumed to lie in L(m p). The program checks exactly that
when it divides the vector's quotient by p and stops if the division is not exact. Lean does not check the
program: not that the C code computes these objects, and not its floating-point margins.

## Added on 27 December 2026

### Completeness by number of ways, and the scaled-cover lemma (`WaysComplete.lean`)

| Theorem | Statement |
| --- | --- |
| `Cab.coverTwo_of_ways` | With the scan complete at (N, K): a number n <= N with r + 1 ways (2 <= r <= 12) and C_r^9 n^4 <= K^9 has cover number at least 2 in the records, so the count treats it as a candidate. |
| `Cab.ways_list_complete` | So the list of numbers with r + 1 or more ways is complete up to any X <= N with C_r^9 X^4 <= K^9, given the scan and a count that lists every candidate with that many ways. |
| `Cab.scaled_cover` | The scaled-cover lemma. Let n = g^3 m with g > 0, and let r + j ways of n be divisible by g. If C_r^9 m^4 <= K^9 then, whichever j ways are set aside, two of the others lie on a row with product at most K. |
| `Cab.rowProd_mul_left` | A row product does not change when both sides are multiplied by the same positive number. |

### Sums of two positive cubes (`WaysComplete.lean`)

    def IsWayP (n : ℤ) (w : ℤ × ℤ) : Prop := IsWayC n w ∧ 0 < w.2

    def HasPosWays (n : ℤ) (r : ℕ) : Prop :=
      ∃ W : Finset (ℤ × ℤ), (∀ w ∈ W, IsWayP n w) ∧ r ≤ W.card

    def IsTaxicab (m : ℕ) (n : ℤ) : Prop :=
      0 < n ∧ HasPosWays n m ∧ ∀ k : ℤ, 0 < k → k < n → ¬ HasPosWays k m

    def X7 : ℤ := 809766799448453918141249261

| Theorem | Statement |
| --- | --- |
| `Cab.X7_cap`, `Cab.X7_sharp` | C_6^9 X7^4 <= K^9 at the cap K = 289433581691 of the Cabtaxi(12) search, and the inequality fails at X7 + 1. |
| `Cab.no_seven_positive_ways` | Given the scan for Cabtaxi(12), and a count that finds no candidate up to X7 with seven ways in positive cubes: no n <= X7 has seven such ways. |
| `Cab.taxicab7_gt_of_scan` | So Taxicab(7) > X7, under the same two assumptions. |

As in the claims, the scan and the count are assumptions about program output. Lean does not check them.

### Numbers with 13 to 100 ways (`WaysList.lean`, `Cand100.lean`)

    def waysListB (n : ℤ) (r : ℕ) (L : List (ℤ × ℤ)) : Bool :=
      allWaysB n L && sumsIncB L && decide (r ≤ L.length)

`allWaysB` tests x^3 + y^3 = n, x + y > 0 and x >= y for every pair of the list. `sumsIncB` tests that the sums
x + y strictly increase, so the ways are different.

| Theorem | Statement |
| --- | --- |
| `Cab.hasWays_of_check` | If `waysListB n r L` returns true, then n has at least r ways. |
| `Cab.cand_13` ... `Cab.cand_100` | Each of the 88 numbers of `candidates/` has at least r ways. The kernel runs the test on its list: 4,972 ways, numbers of up to 709 digits. |
| `Cab.cand_hasWays` | `cand r` has at least r ways, for 13 <= r <= 100. |
| `Cab.IsCabtaxi.le_of_hasWays`, `Cab.cabtaxi_le_cand` | A positive number with at least m ways is at least Cabtaxi(m). So Cabtaxi(r) <= `cand r` for 13 <= r <= 100. |

These are upper bounds only. Nothing here says that no smaller number has r ways.

## Files

| File | Lines | What it holds |
| --- | --- | --- |
| `Basic.lean` | 43 | N11 and its eleven ways |
| `Cap10Core.lean` | 102 | The kernel G, its monotonicity, one box |
| `Cap10Boxes.lean` | 299 | The 31 boxes of cert10.json (generated) |
| `Cap10Arith.lean` | 114 | Product formula, the gcd step |
| `Cap10Pair.lean` | 216 | The cap for one pair |
| `Cap10Main.lean` | 222 | Ways, classes, the ten-way cap from 31 boxes |
| `Cap10Row.lean` | 140 | The program's row product |
| `CapGen.lean` | 321 | The cap for any certificate, and the cover-number rule |
| `Cap9Boxes.lean`, `Cap9.lean` | 537, 61 | The sharp nine-way cap at K (157 boxes, generated) |
| `Cap12Boxes.lean`, `Cap12.lean` | 603, 88 | The cap for the Cabtaxi(12) search (176 boxes, generated), N12 and its twelve ways |
| `CapR3Boxes.lean` ... `CapR12Boxes.lean` | 4,098 | Certificates for C_3 ... C_12 (1,144 boxes, generated) |
| `CapTable.lean` | 199 | The Cap Theorem with its table |
| `Eis.lean` | 415 | Eisenstein integers as a Euclidean domain, built from scratch |
| `PropR.lean` | 515 | The Row Theorem |
| `Top.lean` | 109 | The top-level statements |
| `Cert37.lean` | 341 | The 37 numbers with ten or more ways (generated) |
| `RowLink.lean` | 206 | From rows to the scan assumption |
| `NormRule.lean` | 130 | The rule of the norm table |
| `Prune.lean` | 200 | The lattice tree of the Cabtaxi(12) search program |
| `WaysComplete.lean` | 229 | Completeness by number of ways, the scaled-cover lemma, Taxicab(7) above X7 |
| `WaysList.lean` | 75 | The Boolean test for long lists of ways, and the upper-bound lemma |
| `Cand100.lean` | 474 | The 88 numbers with 13 to 100 ways (generated) |
| `Check.lean` | 56 | `#print axioms` for the 47 headline theorems |

## Certificates (folder `certificates/`)

A certificate is a constant F, class edges, and boxes. Every box is one inequality between fractions.

| File | Statement | Classes | Boxes |
| --- | --- | --- | --- |
| `cert9.json` | Nine ways, n <= N11, cap 6162136409 | 8 | 157 |
| `cert10.json` | Ten ways, n <= N11, cap 6162136409 | 9 | 31 |
| `cert12.json` | Ten ways, n <= N12, cap 289433581691 | 9 | 176 |
| `certC3.json` ... `certC12.json` | r ways, every n | r - 1 | 5, 59, 86, 89, 115, 129, 157, 176, 166, 162 |
| `cert37.json` | The 37 numbers with their ways | | |
| `Cr_certificates.json` | Class edges for each r (input of `gen_cert.py`) | | |

- `gen_cert.py` writes a certificate. `verify_cert.py` checks one and shares no code with the generator.
- `gen_lean_cert.py` turns a certificate into a Lean file. Each box becomes one `box_final` call whose side
  goals are closed by `norm_num`, so the Lean kernel repeats every test.
- `gen_lean_cert37.py` turns the list of 37 numbers into `Cert37.lean`.
- `gen_lean_cand.py` turns `../candidates/candidates_13_to_100_ways.json.gz` into `Cand100.lean`, after checking
  every way itself.
- `cert10.py`, `verify_cert10.py`, `gen_lean_boxes.py` are the first versions, kept for the 31-box certificate.
- `ways.py` lists every way of N11 and N12 from their divisors. `check_identities.py` tests the identities of
  the Row Theorem on random cases (needs sympy).
- `regen.sh` rebuilds every certificate and every generated Lean file and compares them with the shipped files.

## Build

    lake exe cache get      # Mathlib binaries
    lake build              # a few minutes on two cores
    lake env lean CabLean/Check.lean      # prints the axioms, as in axioms.txt

    sh certificates/regen.sh              # every certificate and generated file reproduces
    python3 certificates/verify_cert.py certificates/cert9.json
                                          # classes: 8 | ways needed: 9 | boxes checked: 157 | result: ALL PASS
