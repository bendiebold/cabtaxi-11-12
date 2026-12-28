import CabLean.Top

/-!
A checker for long lists of ways, run by the kernel.

`waysListB n r L` is a Boolean test of a list `L` of pairs: every pair is a way of `n` in canonical form, the sums
`x + y` strictly increase along the list (so the ways are different), and the list has at least `r` entries.

`hasWays_of_check`         : if the test returns `true`, then `n` has at least `r` ways.
`IsCabtaxi.le_of_hasWays`  : a positive number with at least `m` ways is an upper bound for Cabtaxi(m).

The test is evaluated by the Lean kernel in whole-number arithmetic (`decide +kernel`).  It is used for the
numbers with 13 to 100 ways in `Cand100.lean`, where a list has up to 100 pairs of numbers with up to 237 digits.
-/
namespace Cab

/-- Every pair of the list is a way of `n`: `x³ + y³ = n`, `x + y > 0`, `x ≥ y`. -/
def allWaysB (n : ℤ) (L : List (ℤ × ℤ)) : Bool :=
  L.all fun w => decide (w.1 * w.1 * w.1 + w.2 * w.2 * w.2 = n) && decide (0 < w.1 + w.2) && decide (0 ≤ w.1 - w.2)

/-- The sums `x + y` strictly increase along the list. -/
def sumsIncB : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | w :: w' :: t => decide (w.1 + w.2 < w'.1 + w'.2) && sumsIncB (w' :: t)

/-- The whole test: ways of `n`, strictly increasing sums, at least `r` entries. -/
def waysListB (n : ℤ) (r : ℕ) (L : List (ℤ × ℤ)) : Bool :=
  allWaysB n L && sumsIncB L && decide (r ≤ L.length)

theorem allWaysB_sound {n : ℤ} {L : List (ℤ × ℤ)} (h : allWaysB n L = true) : ∀ p ∈ L, IsWayC n p := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  refine ⟨?_, h1.1.2, h1.2⟩
  have e : p.1 ^ 3 + p.2 ^ 3 = p.1 * p.1 * p.1 + p.2 * p.2 * p.2 := by ring
  rw [e]; exact h1.1.1

theorem sumsIncB_pairwise : ∀ (L : List (ℤ × ℤ)), sumsIncB L = true →
    (L.map (fun p => p.1 + p.2)).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | w :: w' :: t, h => by
      simp only [sumsIncB, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := sumsIncB_pairwise (w' :: t) h.2
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro x hx
      rw [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1
      · rw [List.map_cons, List.pairwise_cons] at ih
        exact lt_trans h.1 (ih.1 x hx)

theorem sumsIncB_nodup {L : List (ℤ × ℤ)} (h : sumsIncB L = true) :
    (L.map (fun p => p.1 + p.2)).Nodup :=
  (sumsIncB_pairwise L h).imp (fun hab => ne_of_lt hab)

/-- **A list that passes the test gives `r` ways.** -/
theorem hasWays_of_check (n : ℤ) (r : ℕ) (L : List (ℤ × ℤ)) (h : waysListB n r L = true) : HasWays n r := by
  simp only [waysListB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨W, hW, hc⟩ := hasWays_of_list n L (allWaysB_sound h.1.1) (sumsIncB_nodup h.1.2)
  exact ⟨W, hW, le_trans h.2 hc⟩

/-- **Upper bound.** A positive number with at least `m` ways is at least Cabtaxi(m). -/
theorem IsCabtaxi.le_of_hasWays {m : ℕ} {c n : ℤ} (hc : IsCabtaxi m c) (hn : 0 < n) (h : HasWays n m) :
    c ≤ n := by
  by_contra hlt
  exact hc.2.2 n hn (not_le.mp hlt) h

/-- A small test of the checker on the two ways of 1729 and the three of 728. -/
example : HasWays 1729 2 := hasWays_of_check 1729 2 [(12, 1), (10, 9)] (by decide +kernel)
example : HasWays 728 3 := hasWays_of_check 728 3 [(12, -10), (9, -1), (8, 6)] (by decide +kernel)

end Cab
