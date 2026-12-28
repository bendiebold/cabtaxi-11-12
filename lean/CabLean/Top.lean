import CabLean.Cap9
import CabLean.Cap12

/-!
The top-level statements: what the computation is assumed to deliver, and what then follows.

`HasWays n r`        : `n` has at least `r` ways as a sum of two integer cubes.
`IsCabtaxi m n`      : `n` is the least positive integer with at least `m` ways.
`ScanComplete N K R` : assumption on the scan. Every pair of ways of every `n ≤ N` that lies on a row with
                       product at most `K` (in one of the three pairings) is among the records `R`.
`CoverTwo R n`       : in the records of `n`, no single way meets every recorded pair.
`CountClean N m R`   : assumption on the count. No `n < N` with `CoverTwo` has `m` ways.

`cabtaxi11_of_scan`  : ScanComplete and CountClean at (N11, 6162136409) give Cabtaxi(11) = N11.
`ten_ways_of_scan`   : the list of ten-way numbers up to N11 is complete, under the same assumptions.
`cabtaxi12_of_scan`  : the same reduction for the candidate N12 at the cap 289433581691 (search not yet run).

The two assumptions are statements about the output of programs.  Lean does not check them.
-/
namespace Cab

/-- `n` has at least `r` ways: pairs `(x, y)` with `x³ + y³ = n`, `x + y > 0`, `x ≥ y`. -/
def HasWays (n : ℤ) (r : ℕ) : Prop :=
  ∃ W : Finset (ℤ × ℤ), (∀ w ∈ W, IsWayC n w) ∧ r ≤ W.card

/-- `n` is the `m`-th cabtaxi number: the least positive integer with at least `m` ways. -/
def IsCabtaxi (m : ℕ) (n : ℤ) : Prop :=
  0 < n ∧ HasWays n m ∧ ∀ k : ℤ, 0 < k → k < n → ¬ HasWays k m

/-- The three row products of a pair of ways with sums `s₁ > s₂`: one of them is at most `K`. -/
def RowUnder (K : ℕ) (w1 w2 : ℤ × ℤ) : Prop :=
  rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ K ∨ rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ K ∨
    rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ K

/-- Assumption on the scan: every pair of ways of `n ≤ N` on a row under the cap is recorded. -/
def ScanComplete (N : ℤ) (K : ℕ) (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) : Prop :=
  ∀ n w1 w2, 0 < n → n ≤ N → IsWayC n w1 → IsWayC n w2 → w2.1 + w2.2 < w1.1 + w1.2 →
    RowUnder K w1 w2 → Rec n w1 w2

/-- Cover number at least 2 in the records of `n`: no single way meets every recorded pair. -/
def CoverTwo (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) (n : ℤ) : Prop :=
  ∀ w : ℤ × ℤ, ∃ w1 w2, Rec n w1 w2 ∧ w1 ≠ w ∧ w2 ≠ w

/-- Assumption on the count: no candidate below `N` has `m` ways. -/
def CountClean (N : ℤ) (m : ℕ) (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) : Prop :=
  ∀ n, 0 < n → n < N → CoverTwo Rec n → ¬ HasWays n m

theorem hasWays_of_list (n : ℤ) (L : List (ℤ × ℤ)) (hL : ∀ p ∈ L, IsWayC n p)
    (hnd : (L.map (fun p => p.1 + p.2)).Nodup) : HasWays n L.length := by
  classical
  refine ⟨L.toFinset, fun w hw => hL w (List.mem_toFinset.mp hw), ?_⟩
  rw [List.toFinset_card_of_nodup (List.Nodup.of_map _ hnd)]

theorem waysN11_canon : ∀ p ∈ waysN11, IsWayC N11 p := by
  intro p hp
  simp only [waysN11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [IsWayC, N11] <;> norm_num

theorem waysN12_canon : ∀ p ∈ waysN12, IsWayC N12 p := by
  intro p hp
  simp only [waysN12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [IsWayC, N12] <;> norm_num

/-- `N11` has eleven ways. -/
theorem hasWays_N11 : HasWays N11 11 := hasWays_of_list N11 waysN11 waysN11_canon waysN11_distinct

/-- `N12` has twelve ways. -/
theorem hasWays_N12 : HasWays N12 12 := hasWays_of_list N12 waysN12 waysN12_canon waysN12_distinct

/-- **Cabtaxi(11) = 261858398098545372249216, given the scan and the count.** -/
theorem cabtaxi11_of_scan (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hscan : ScanComplete N11 6162136409 Rec) (hcount : CountClean N11 11 Rec) :
    IsCabtaxi 11 N11 := by
  refine ⟨by simp only [N11]; norm_num, hasWays_N11, ?_⟩
  rintro k hk0 hk ⟨W, hW, hcard⟩
  refine hcount k hk0 hk ?_ ⟨W, hW, hcard⟩
  intro w
  obtain ⟨w1, h1, w2, h2, n1, n2, hlt, hr⟩ :=
    eleven_cover_two_rows k hk0.le hk.le W hW hcard w
  exact ⟨w1, w2, hscan k w1 w2 hk0 hk.le (hW w1 h1) (hW w2 h2) hlt hr, n1, n2⟩

/-- **The list of ten-way numbers up to N11 is complete, given the scan and the count.**
`L` is the list the count produced: every candidate with ten ways is in it. -/
theorem ten_ways_of_scan (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hscan : ScanComplete N11 6162136409 Rec) (L : Set ℤ)
    (hcount : ∀ n, 0 < n → n ≤ N11 → CoverTwo Rec n → HasWays n 10 → n ∈ L) :
    ∀ n, 0 < n → n ≤ N11 → HasWays n 10 → n ∈ L := by
  rintro n hn0 hn ⟨W, hW, hcard⟩
  refine hcount n hn0 hn ?_ ⟨W, hW, hcard⟩
  intro w
  obtain ⟨w1, h1, w2, h2, n1, n2, hlt, hr⟩ :=
    ten_cover_two_rows n hn0.le hn W hW hcard w
  exact ⟨w1, w2, hscan n w1 w2 hn0 hn (hW w1 h1) (hW w2 h2) hlt hr, n1, n2⟩

/-- **Cabtaxi(12) = 1796086752557922708257372544, given a scan and a count that have not been run.** -/
theorem cabtaxi12_of_scan (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hscan : ScanComplete N12 289433581691 Rec) (hcount : CountClean N12 12 Rec) :
    IsCabtaxi 12 N12 := by
  refine ⟨by simp only [N12]; norm_num, hasWays_N12, ?_⟩
  rintro k hk0 hk ⟨W, hW, hcard⟩
  refine hcount k hk0 hk ?_ ⟨W, hW, hcard⟩
  intro w
  obtain ⟨w1, h1, w2, h2, n1, n2, hlt, hr⟩ :=
    eleven_cover_two_rows_12 k hk0.le hk.le W hW (by omega) w
  exact ⟨w1, w2, hscan k w1 w2 hk0 hk.le (hW w1 h1) (hW w2 h2) hlt hr, n1, n2⟩

end Cab
