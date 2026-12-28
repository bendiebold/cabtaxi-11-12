import CabLean.CapTable
import CabLean.Top

/-!
Completeness by number of ways, and what it gives for sums of two positive cubes.

The scan records every pair of ways that lies on a row with product at most `K`.  The count treats a number as a
candidate when its records have cover number at least 2 (`CoverTwo`).  The Cap Theorem then says how far the
lists are complete for each number of ways:

`coverTwo_of_ways`     : if `n ≤ N` has `r + 1` ways (2 ≤ r ≤ 12) and `C_r⁹ n⁴ ≤ K⁹`, then `n` is a candidate.
`ways_list_complete`   : so the list of numbers with `r + 1` or more ways is complete up to any `X ≤ N` with
                         `C_r⁹ X⁴ ≤ K⁹`, given the scan and the count.
`scaled_cover`         : the scaled-cover lemma.  If `r + j` ways of `n` are divisible by `g`, then whichever
                         `j` ways are set aside, two of the others lie on a row with product at most `K`, as soon
                         as `C_r⁹ (n / g³)⁴ ≤ K⁹`.

Sums of two positive cubes:

`IsWayP`, `HasPosWays`, `IsTaxicab` : ways in positive cubes, and the taxicab numbers.
`X7`                                : 809766799448453918141249261, the largest `X` with `C_6⁹ X⁴ ≤ K⁹` at the cap
                                      of the Cabtaxi(12) search (`X7_cap`, `X7_sharp`).
`no_seven_positive_ways`            : given the scan for Cabtaxi(12) and a count that finds no candidate up to `X7`
                                      with seven ways in positive cubes, no `n ≤ X7` has seven such ways.
`taxicab7_gt_of_scan`               : so Taxicab(7) > `X7`.

As in `Top.lean`, the statements about the scan and the count are assumptions about program output.
-/
namespace Cab

/-- A row product is under the cap as soon as its ninth power is. -/
theorem le_of_pow9_le {p K : ℕ} (h : (p : ℚ) ^ 9 ≤ (K : ℚ) ^ 9) : p ≤ K := by
  by_contra hc
  have hc' : (K : ℚ) < (p : ℚ) := by exact_mod_cast not_le.mp hc
  have hK0 : (0 : ℚ) ≤ (K : ℚ) := by positivity
  have hpow : (K : ℚ) ^ 9 < (p : ℚ) ^ 9 := pow_lt_pow_left₀ hc' hK0 (by norm_num)
  linarith

/-- **Completeness by number of ways.** With the scan complete at `(N, K)`: a number `n ≤ N` with `r + 1` ways
and `C_r⁹ n⁴ ≤ K⁹` has cover number at least 2 in the records, so the count treats it as a candidate. -/
theorem coverTwo_of_ways (r : ℕ) (h2 : 2 ≤ r) (h12 : r ≤ 12) (N : ℤ) (K : ℕ)
    (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) (hscan : ScanComplete N K Rec)
    (n : ℤ) (hn0 : 0 < n) (hn : n ≤ N) (hK : capConst r ^ 9 * (n : ℚ) ^ 4 ≤ (K : ℚ) ^ 9)
    (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : r + 1 ≤ W.card) :
    CoverTwo Rec n := by
  classical
  intro w
  have hc : r ≤ (W.erase w).card := by
    have h := Finset.card_sub_one_le_card_erase (s := W) (a := w)
    omega
  obtain ⟨w1, h1, w2, h2', hlt, p, hp, hb⟩ :=
    cap_theorem r h2 h12 n (W.erase w) (fun x hx => hW x (Finset.mem_of_mem_erase hx)) hc
  have hpK : p ≤ K := le_of_pow9_le (le_trans hb hK)
  refine ⟨w1, w2, hscan n w1 w2 hn0 hn (hW w1 (Finset.mem_of_mem_erase h1))
    (hW w2 (Finset.mem_of_mem_erase h2')) hlt ?_, Finset.ne_of_mem_erase h1, Finset.ne_of_mem_erase h2'⟩
  rcases hp with h | h | h
  · exact Or.inl (h ▸ hpK)
  · exact Or.inr (Or.inl (h ▸ hpK))
  · exact Or.inr (Or.inr (h ▸ hpK))

/-- The cap condition passes from a bound `X` to every positive `n ≤ X`. -/
theorem cap_mono (r : ℕ) (K : ℕ) (X n : ℤ) (hn0 : 0 < n) (hn : n ≤ X)
    (hXK : capConst r ^ 9 * (X : ℚ) ^ 4 ≤ (K : ℚ) ^ 9) (hc : 0 ≤ capConst r) :
    capConst r ^ 9 * (n : ℚ) ^ 4 ≤ (K : ℚ) ^ 9 := by
  have h0 : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn0.le
  have h1 : (n : ℚ) ≤ (X : ℚ) := by exact_mod_cast hn
  have h4 : (n : ℚ) ^ 4 ≤ (X : ℚ) ^ 4 := pow_le_pow_left₀ h0 h1 4
  have hc9 : (0 : ℚ) ≤ capConst r ^ 9 := pow_nonneg hc 9
  exact le_trans (mul_le_mul_of_nonneg_left h4 hc9) hXK

theorem capConst_nonneg (r : ℕ) : 0 ≤ capConst r := by
  unfold capConst
  split <;> norm_num

/-- **The list of numbers with `r + 1` or more ways is complete up to `X`**, for any `X ≤ N` with
`C_r⁹ X⁴ ≤ K⁹`, given the scan and a count that puts every candidate with that many ways in the list `L`. -/
theorem ways_list_complete (r : ℕ) (h2 : 2 ≤ r) (h12 : r ≤ 12) (N X : ℤ) (K : ℕ)
    (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) (hscan : ScanComplete N K Rec) (hX : X ≤ N)
    (hXK : capConst r ^ 9 * (X : ℚ) ^ 4 ≤ (K : ℚ) ^ 9) (L : Set ℤ)
    (hcount : ∀ n, 0 < n → n ≤ X → CoverTwo Rec n → HasWays n (r + 1) → n ∈ L) :
    ∀ n, 0 < n → n ≤ X → HasWays n (r + 1) → n ∈ L := by
  rintro n hn0 hn ⟨W, hW, hcard⟩
  refine hcount n hn0 hn ?_ ⟨W, hW, hcard⟩
  exact coverTwo_of_ways r h2 h12 N K Rec hscan n hn0 (le_trans hn hX)
    (cap_mono r K X n hn0 hn hXK (capConst_nonneg r)) W hW hcard

/-! ### The scaled-cover lemma -/

/-- Row products do not change when both sides are multiplied by the same positive number. -/
theorem rowProd_mul_left (g : ℤ) (hg : 0 < g) (p p' : ℤ) : rowProd (g * p) (g * p') = rowProd p p' := by
  have hc : 0 < g.natAbs := Int.natAbs_pos.mpr (ne_of_gt hg)
  unfold rowProd
  rw [Int.natAbs_mul, Int.natAbs_mul]
  generalize g.natAbs = c at hc
  generalize p.natAbs = a
  generalize p'.natAbs = b
  rw [Nat.gcd_mul_left]
  rcases le_total a b with h | h
  · have h' : c * a ≤ c * b := Nat.mul_le_mul_left c h
    rw [min_eq_left h, max_eq_right h, min_eq_left h', max_eq_right h', ← Nat.mul_sub,
      Nat.mul_div_mul_left _ _ hc, Nat.mul_div_mul_left _ _ hc]
  · have h' : c * b ≤ c * a := Nat.mul_le_mul_left c h
    rw [min_eq_right h, max_eq_left h, min_eq_right h', max_eq_left h', ← Nat.mul_sub,
      Nat.mul_div_mul_left _ _ hc, Nat.mul_div_mul_left _ _ hc]

/-- **The scaled-cover lemma.** Let `n = g³ m` with `g > 0`, and let `W` be ways of `n` that are all divisible
by `g`, at least `r + j` of them (2 ≤ r ≤ 12).  If `C_r⁹ m⁴ ≤ K⁹` then, whichever set `S` of at most `j` ways is
set aside, two of the other ways lie on a row with product at most `K`.  So the cover number of `n` on the rows
up to `K` is at least `j + 1`, although `K` is measured against `m = n / g³` and not against `n`. -/
theorem scaled_cover (r : ℕ) (h2 : 2 ≤ r) (h12 : r ≤ 12) (n g m : ℤ) (hg : 0 < g) (hm : n = g ^ 3 * m)
    (K : ℕ) (hK : capConst r ^ 9 * (m : ℚ) ^ 4 ≤ (K : ℚ) ^ 9)
    (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hdiv : ∀ w ∈ W, g ∣ w.1 ∧ g ∣ w.2)
    (j : ℕ) (hcard : r + j ≤ W.card) (S : Finset (ℤ × ℤ)) (hS : S.card ≤ j) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ∉ S ∧ w2 ∉ S ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧ RowUnder K w1 w2 := by
  classical
  have hg0 : g ≠ 0 := ne_of_gt hg
  have hT : ∀ w ∈ W \ S, w ∈ W ∧ w ∉ S := fun w hw => Finset.mem_sdiff.mp hw
  have e1 : ∀ w ∈ W \ S, g * (w.1 / g) = w.1 := fun w hw => Int.mul_ediv_cancel' (hdiv w (hT w hw).1).1
  have e2 : ∀ w ∈ W \ S, g * (w.2 / g) = w.2 := fun w hw => Int.mul_ediv_cancel' (hdiv w (hT w hw).1).2
  have hinj : Set.InjOn (fun w : ℤ × ℤ => (w.1 / g, w.2 / g)) (W \ S : Finset (ℤ × ℤ)) := by
    intro a ha b hb hab
    have h1 : a.1 / g = b.1 / g := congrArg Prod.fst hab
    have h2 : a.2 / g = b.2 / g := congrArg Prod.snd hab
    have ha1 := e1 a ha; have ha2 := e2 a ha; have hb1 := e1 b hb; have hb2 := e2 b hb
    ext
    · rw [← ha1, ← hb1, h1]
    · rw [← ha2, ← hb2, h2]
  have hcardT : r ≤ ((W \ S).image (fun w : ℤ × ℤ => (w.1 / g, w.2 / g))).card := by
    rw [Finset.card_image_of_injOn hinj]
    have h1 := Finset.le_card_sdiff S W
    omega
  have hways : ∀ v ∈ (W \ S).image (fun w : ℤ × ℤ => (w.1 / g, w.2 / g)), IsWayC m v := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h1, h2', h3⟩ := hW w (hT w hw).1
    have f1 := e1 w hw; have f2 := e2 w hw
    have hc : g ^ 3 * ((w.1 / g) ^ 3 + (w.2 / g) ^ 3) = g ^ 3 * m := by
      have e : g ^ 3 * ((w.1 / g) ^ 3 + (w.2 / g) ^ 3) = (g * (w.1 / g)) ^ 3 + (g * (w.2 / g)) ^ 3 := by ring
      rw [e, f1, f2, h1, hm]
    have hs : 0 < g * (w.1 / g + w.2 / g) := by rw [mul_add, f1, f2]; exact h2'
    have hd : 0 ≤ g * (w.1 / g - w.2 / g) := by rw [mul_sub, f1, f2]; exact h3
    exact ⟨mul_left_cancel₀ (pow_ne_zero 3 hg0) hc, (mul_pos_iff_of_pos_left hg).mp hs,
      (mul_nonneg_iff_of_pos_left hg).mp hd⟩
  obtain ⟨v1, hv1, v2, hv2, hlt, p, hp, hb⟩ := cap_theorem r h2 h12 m _ hways hcardT
  obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hv1
  obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.mp hv2
  have hpK : p ≤ K := le_of_pow9_le (le_trans hb hK)
  have a1 := e1 w1 hw1; have a2 := e2 w1 hw1; have b1 := e1 w2 hw2; have b2 := e2 w2 hw2
  have hsum : w2.1 + w2.2 < w1.1 + w1.2 := by
    have h := mul_lt_mul_of_pos_left hlt hg
    simp only [mul_add] at h
    rw [a1, a2, b1, b2] at h
    exact h
  have r1 : rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2)
      = rowProd (-(w2.1 / g + w2.2 / g)) (w1.1 / g + w1.2 / g) := by
    have q1 : -(w2.1 + w2.2) = g * (-(w2.1 / g + w2.2 / g)) := by rw [mul_neg, mul_add, b1, b2]
    have q2 : w1.1 + w1.2 = g * (w1.1 / g + w1.2 / g) := by rw [mul_add, a1, a2]
    rw [q1, q2, rowProd_mul_left g hg]
  have r2 : rowProd (w1.1 - w2.1) (w1.2 - w2.2)
      = rowProd (w1.1 / g - w2.1 / g) (w1.2 / g - w2.2 / g) := by
    have q1 : w1.1 - w2.1 = g * (w1.1 / g - w2.1 / g) := by rw [mul_sub, a1, b1]
    have q2 : w1.2 - w2.2 = g * (w1.2 / g - w2.2 / g) := by rw [mul_sub, a2, b2]
    rw [q1, q2, rowProd_mul_left g hg]
  have r3 : rowProd (w1.1 - w2.2) (w1.2 - w2.1)
      = rowProd (w1.1 / g - w2.2 / g) (w1.2 / g - w2.1 / g) := by
    have q1 : w1.1 - w2.2 = g * (w1.1 / g - w2.2 / g) := by rw [mul_sub, a1, b2]
    have q2 : w1.2 - w2.1 = g * (w1.2 / g - w2.1 / g) := by rw [mul_sub, a2, b1]
    rw [q1, q2, rowProd_mul_left g hg]
  refine ⟨w1, (hT w1 hw1).1, w2, (hT w2 hw2).1, (hT w1 hw1).2, (hT w2 hw2).2, hsum, ?_⟩
  rcases hp with h | h | h
  · exact Or.inl (by rw [r1, ← h]; exact hpK)
  · exact Or.inr (Or.inl (by rw [r2, ← h]; exact hpK))
  · exact Or.inr (Or.inr (by rw [r3, ← h]; exact hpK))

/-! ### Sums of two positive cubes -/

/-- A way of `n` in positive cubes: a way in canonical form whose smaller term is positive. -/
def IsWayP (n : ℤ) (w : ℤ × ℤ) : Prop := IsWayC n w ∧ 0 < w.2

/-- `n` has at least `r` ways as a sum of two positive cubes. -/
def HasPosWays (n : ℤ) (r : ℕ) : Prop :=
  ∃ W : Finset (ℤ × ℤ), (∀ w ∈ W, IsWayP n w) ∧ r ≤ W.card

/-- `n` is the `m`-th taxicab number: the least positive integer with at least `m` ways in positive cubes. -/
def IsTaxicab (m : ℕ) (n : ℤ) : Prop :=
  0 < n ∧ HasPosWays n m ∧ ∀ k : ℤ, 0 < k → k < n → ¬ HasPosWays k m

theorem HasPosWays.hasWays {n : ℤ} {r : ℕ} (h : HasPosWays n r) : HasWays n r := by
  obtain ⟨W, hW, hc⟩ := h
  exact ⟨W, fun w hw => (hW w hw).1, hc⟩

/-- The bound up to which the Cabtaxi(12) search is complete for numbers with seven or more ways. -/
def X7 : ℤ := 809766799448453918141249261

theorem X7_le_N12 : X7 ≤ N12 := by
  simp only [X7, N12]; norm_num

/-- `C_6⁹ X7⁴ ≤ K⁹` at the cap `K = 289433581691` of the Cabtaxi(12) search. -/
theorem X7_cap : capConst 6 ^ 9 * (X7 : ℚ) ^ 4 ≤ ((289433581691 : ℕ) : ℚ) ^ 9 := by
  have e : capConst 6 = (3178907/10000000 : ℚ) := rfl
  rw [e]; simp only [X7]; norm_num

/-- `X7` is the largest such bound: the inequality fails at `X7 + 1`. -/
theorem X7_sharp : ((289433581691 : ℕ) : ℚ) ^ 9 < capConst 6 ^ 9 * ((X7 + 1 : ℤ) : ℚ) ^ 4 := by
  have e : capConst 6 = (3178907/10000000 : ℚ) := rfl
  rw [e]; simp only [X7]; norm_num

/-- **No number up to `X7` has seven ways in positive cubes**, given the scan for Cabtaxi(12) and a count that
finds no candidate up to `X7` with seven such ways. -/
theorem no_seven_positive_ways (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hscan : ScanComplete N12 289433581691 Rec)
    (hcount : ∀ n, 0 < n → n ≤ X7 → CoverTwo Rec n → ¬ HasPosWays n 7) :
    ∀ n, 0 < n → n ≤ X7 → ¬ HasPosWays n 7 := by
  intro n hn0 hn hp
  obtain ⟨W, hW, hcard⟩ := hp
  exact hcount n hn0 hn
    (coverTwo_of_ways 6 (by norm_num) (by norm_num) N12 289433581691 Rec hscan n hn0 (le_trans hn X7_le_N12)
      (cap_mono 6 289433581691 X7 n hn0 hn X7_cap (capConst_nonneg 6)) W (fun w hw => (hW w hw).1) hcard)
    ⟨W, hW, hcard⟩

/-- **Taxicab(7) > 809766799448453918141249261**, under the same two assumptions. -/
theorem taxicab7_gt_of_scan (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hscan : ScanComplete N12 289433581691 Rec)
    (hcount : ∀ n, 0 < n → n ≤ X7 → CoverTwo Rec n → ¬ HasPosWays n 7)
    (T : ℤ) (hT : IsTaxicab 7 T) : X7 < T := by
  by_contra h
  exact no_seven_positive_ways Rec hscan hcount T hT.1 (not_lt.mp h) hT.2.1

end Cab
