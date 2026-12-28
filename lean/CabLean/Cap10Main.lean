import CabLean.Cap10Pair

/-!
The ten-way cap theorem and the corollary used for Cabtaxi(11).

`cap10`            : among any ten ways of n, two have a side whose reduced product v·d satisfies
                     (v d)⁹ ≤ 4 Fb³ n⁴, Fb = 87987/10⁷.
`eleven_cover_two` : if n ≤ N11 has eleven ways, then for every way w there are two other ways with
                     v·d ≤ 6162136409.  So the pairs found under the cap cannot all share one way:
                     the cover number is at least 2, and n is among the candidates that were factored.
-/
namespace Cab

/-- A way of n in canonical form: x³ + y³ = n with s = x + y > 0 and t = x − y ≥ 0. -/
def IsWayC (n : ℤ) (w : ℤ × ℤ) : Prop := w.1 ^ 3 + w.2 ^ 3 = n ∧ 0 < w.1 + w.2 ∧ 0 ≤ w.1 - w.2

theorem way_four (n : ℤ) (w : ℤ × ℤ) (h : IsWayC n w) :
    4 * n = (w.1 + w.2) * ((w.1 + w.2) ^ 2 + 3 * (w.1 - w.2) ^ 2) := by
  rw [← h.1]; ring

theorem way_cube_le (n : ℤ) (w : ℤ × ℤ) (h : IsWayC n w) : (w.1 + w.2) ^ 3 ≤ 4 * n := by
  rw [way_four n w h]
  nlinarith [mul_nonneg h.2.1.le (sq_nonneg (w.1 - w.2))]

/-- A way is determined by its sum. -/
theorem way_eq_of_sum_eq (n : ℤ) (a b : ℤ × ℤ) (ha : IsWayC n a) (hb : IsWayC n b)
    (hs : a.1 + a.2 = b.1 + b.2) : a = b := by
  have e1 := way_four n a ha
  have e2 := way_four n b hb
  rw [hs] at e1
  have hspos : 0 < b.1 + b.2 := hb.2.1
  have h3 : (b.1 + b.2) * (3 * (a.1 - a.2) ^ 2) = (b.1 + b.2) * (3 * (b.1 - b.2) ^ 2) := by
    linear_combination e2 - e1
  have h4 := mul_left_cancel₀ (ne_of_gt hspos) h3
  have hA := ha.2.2
  have hB := hb.2.2
  have ht : a.1 - a.2 = b.1 - b.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := mul_pos (sub_pos.mpr h) (show (0 : ℤ) < (b.1 - b.2) + (a.1 - a.2) by linarith)
      nlinarith
    · have := mul_pos (sub_pos.mpr h) (show (0 : ℤ) < (a.1 - a.2) + (b.1 - b.2) by linarith)
      nlinarith
  have h1 : a.1 = b.1 := by linarith
  have h2 : a.2 = b.2 := by linarith
  exact Prod.ext h1 h2

/-- Class index of a sum s: which of the nine intervals of the certificate holds s / (4n)^(1/3). -/
def cls (n s : ℤ) : ℕ :=
  if (s : ℚ) ^ 3 ≤ (6599/250000 : ℚ) ^ 3 * (4 * (n : ℚ)) then 0
  else if (s : ℚ) ^ 3 ≤ (169/2500 : ℚ) ^ 3 * (4 * (n : ℚ)) then 1
  else if (s : ℚ) ^ 3 ≤ (251/2000 : ℚ) ^ 3 * (4 * (n : ℚ)) then 2
  else if (s : ℚ) ^ 3 ≤ (2043/10000 : ℚ) ^ 3 * (4 * (n : ℚ)) then 3
  else if (s : ℚ) ^ 3 ≤ (3161/10000 : ℚ) ^ 3 * (4 * (n : ℚ)) then 4
  else if (s : ℚ) ^ 3 ≤ (1303/2500 : ℚ) ^ 3 * (4 * (n : ℚ)) then 5
  else if (s : ℚ) ^ 3 ≤ (8711/10000 : ℚ) ^ 3 * (4 * (n : ℚ)) then 6
  else if (s : ℚ) ^ 3 ≤ (618/625 : ℚ) ^ 3 * (4 * (n : ℚ)) then 7
  else 8

def lo : ℕ → ℚ
  | 0 => (0 : ℚ)
  | 1 => (6599/250000 : ℚ)
  | 2 => (169/2500 : ℚ)
  | 3 => (251/2000 : ℚ)
  | 4 => (2043/10000 : ℚ)
  | 5 => (3161/10000 : ℚ)
  | 6 => (1303/2500 : ℚ)
  | 7 => (8711/10000 : ℚ)
  | 8 => (618/625 : ℚ)
  | _ => 0

def hi : ℕ → ℚ
  | 0 => (6599/250000 : ℚ)
  | 1 => (169/2500 : ℚ)
  | 2 => (251/2000 : ℚ)
  | 3 => (2043/10000 : ℚ)
  | 4 => (3161/10000 : ℚ)
  | 5 => (1303/2500 : ℚ)
  | 6 => (8711/10000 : ℚ)
  | 7 => (618/625 : ℚ)
  | _ => 1

theorem lo_0 : lo 0 = (0 : ℚ) := rfl
theorem hi_0 : hi 0 = (6599/250000 : ℚ) := rfl
theorem lo_1 : lo 1 = (6599/250000 : ℚ) := rfl
theorem hi_1 : hi 1 = (169/2500 : ℚ) := rfl
theorem lo_2 : lo 2 = (169/2500 : ℚ) := rfl
theorem hi_2 : hi 2 = (251/2000 : ℚ) := rfl
theorem lo_3 : lo 3 = (251/2000 : ℚ) := rfl
theorem hi_3 : hi 3 = (2043/10000 : ℚ) := rfl
theorem lo_4 : lo 4 = (2043/10000 : ℚ) := rfl
theorem hi_4 : hi 4 = (3161/10000 : ℚ) := rfl
theorem lo_5 : lo 5 = (3161/10000 : ℚ) := rfl
theorem hi_5 : hi 5 = (1303/2500 : ℚ) := rfl
theorem lo_6 : lo 6 = (1303/2500 : ℚ) := rfl
theorem hi_6 : hi 6 = (8711/10000 : ℚ) := rfl
theorem lo_7 : lo 7 = (8711/10000 : ℚ) := rfl
theorem hi_7 : hi 7 = (618/625 : ℚ) := rfl
theorem lo_8 : lo 8 = (618/625 : ℚ) := rfl
theorem hi_8 : hi 8 = (1 : ℚ) := rfl

theorem cls_spec (n s : ℤ) (hs : 0 < s) (h4 : s ^ 3 ≤ 4 * n) :
    cls n s < 9 ∧ lo (cls n s) ^ 3 * (4 * (n : ℚ)) < (s : ℚ) ^ 3 ∧
      (s : ℚ) ^ 3 ≤ hi (cls n s) ^ 3 * (4 * (n : ℚ)) := by
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hcast : (s : ℚ) ^ 3 ≤ 4 * (n : ℚ) := by exact_mod_cast h4
  unfold cls
  by_cases h1 : (s : ℚ) ^ 3 ≤ (6599/250000 : ℚ) ^ 3 * (4 * (n : ℚ))
  · rw [ite_eq_left h1]
    refine ⟨by norm_num, ?_, ?_⟩
    · rw [lo_0]
      have h0 : (0 : ℚ) ^ 3 * (4 * (n : ℚ)) = 0 := by ring
      rw [h0]; exact pow_pos hsq 3
    · rw [hi_0]; exact h1
  · rw [ite_eq_right h1]
    by_cases h2 : (s : ℚ) ^ 3 ≤ (169/2500 : ℚ) ^ 3 * (4 * (n : ℚ))
    · rw [ite_eq_left h2]
      refine ⟨by norm_num, ?_, ?_⟩
      · rw [lo_1]; exact not_le.mp h1
      · rw [hi_1]; exact h2
    · rw [ite_eq_right h2]
      by_cases h3 : (s : ℚ) ^ 3 ≤ (251/2000 : ℚ) ^ 3 * (4 * (n : ℚ))
      · rw [ite_eq_left h3]
        refine ⟨by norm_num, ?_, ?_⟩
        · rw [lo_2]; exact not_le.mp h2
        · rw [hi_2]; exact h3
      · rw [ite_eq_right h3]
        by_cases h4 : (s : ℚ) ^ 3 ≤ (2043/10000 : ℚ) ^ 3 * (4 * (n : ℚ))
        · rw [ite_eq_left h4]
          refine ⟨by norm_num, ?_, ?_⟩
          · rw [lo_3]; exact not_le.mp h3
          · rw [hi_3]; exact h4
        · rw [ite_eq_right h4]
          by_cases h5 : (s : ℚ) ^ 3 ≤ (3161/10000 : ℚ) ^ 3 * (4 * (n : ℚ))
          · rw [ite_eq_left h5]
            refine ⟨by norm_num, ?_, ?_⟩
            · rw [lo_4]; exact not_le.mp h4
            · rw [hi_4]; exact h5
          · rw [ite_eq_right h5]
            by_cases h6 : (s : ℚ) ^ 3 ≤ (1303/2500 : ℚ) ^ 3 * (4 * (n : ℚ))
            · rw [ite_eq_left h6]
              refine ⟨by norm_num, ?_, ?_⟩
              · rw [lo_5]; exact not_le.mp h5
              · rw [hi_5]; exact h6
            · rw [ite_eq_right h6]
              by_cases h7 : (s : ℚ) ^ 3 ≤ (8711/10000 : ℚ) ^ 3 * (4 * (n : ℚ))
              · rw [ite_eq_left h7]
                refine ⟨by norm_num, ?_, ?_⟩
                · rw [lo_6]; exact not_le.mp h6
                · rw [hi_6]; exact h7
              · rw [ite_eq_right h7]
                by_cases h8 : (s : ℚ) ^ 3 ≤ (618/625 : ℚ) ^ 3 * (4 * (n : ℚ))
                · rw [ite_eq_left h8]
                  refine ⟨by norm_num, ?_, ?_⟩
                  · rw [lo_7]; exact not_le.mp h7
                  · rw [hi_7]; exact h8
                · rw [ite_eq_right h8]
                  refine ⟨by norm_num, ?_, ?_⟩
                  · rw [lo_8]; exact not_le.mp h8
                  · rw [hi_8]
                    have h1' : (1 : ℚ) ^ 3 * (4 * (n : ℚ)) = 4 * (n : ℚ) := by ring
                    rw [h1']; exact hcast

theorem classOK_all (k : ℕ) (hk : k < 9) : ClassOK (lo k) (hi k) := by
  interval_cases k
  · rw [lo_0, hi_0]; exact classOK_1
  · rw [lo_1, hi_1]; exact classOK_2
  · rw [lo_2, hi_2]; exact classOK_3
  · rw [lo_3, hi_3]; exact classOK_4
  · rw [lo_4, hi_4]; exact classOK_5
  · rw [lo_5, hi_5]; exact classOK_6
  · rw [lo_6, hi_6]; exact classOK_7
  · rw [lo_7, hi_7]; exact classOK_8
  · rw [lo_8, hi_8]; exact classOK_9

/-- The ten-way cap theorem (coarse form). -/
theorem cap10 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 10 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧
      ∃ τ : ℤ, (τ = w1.1 - w2.1 ∨ τ = -(w2.1 + w2.2) ∨ τ = w1.1 - w2.2) ∧
        ((vd (w1.1 + w1.2 - w2.1 - w2.2) τ : ℕ) : ℚ) ^ 9
          ≤ 4 * (87987 / 10000000 : ℚ) ^ 3 * (n : ℚ) ^ 4 := by
  have spec : ∀ w ∈ W, cls n (w.1 + w.2) < 9 ∧
      lo (cls n (w.1 + w.2)) ^ 3 * (4 * (n : ℚ)) < ((w.1 + w.2 : ℤ) : ℚ) ^ 3 ∧
      ((w.1 + w.2 : ℤ) : ℚ) ^ 3 ≤ hi (cls n (w.1 + w.2)) ^ 3 * (4 * (n : ℚ)) :=
    fun w hw => cls_spec n (w.1 + w.2) (hW w hw).2.1 (way_cube_le n w (hW w hw))
  have hmaps : ∀ w ∈ W, cls n (w.1 + w.2) ∈ Finset.range 9 :=
    fun w hw => Finset.mem_range.mpr (spec w hw).1
  have hlt : (Finset.range 9).card < W.card := by rw [Finset.card_range]; omega
  obtain ⟨a, ha, b, hb, hab, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hne : a.1 + a.2 ≠ b.1 + b.2 :=
    fun heq => hab (way_eq_of_sum_eq n a b (hW a ha) (hW b hb) heq)
  have step : ∀ p ∈ W, ∀ r ∈ W, cls n (p.1 + p.2) = cls n (r.1 + r.2) → r.1 + r.2 < p.1 + p.2 →
      ∃ τ : ℤ, (τ = p.1 - r.1 ∨ τ = -(r.1 + r.2) ∨ τ = p.1 - r.2) ∧
        ((vd (p.1 + p.2 - r.1 - r.2) τ : ℕ) : ℚ) ^ 9
          ≤ 4 * (87987 / 10000000 : ℚ) ^ 3 * (n : ℚ) ^ 4 := by
    intro p hp r hr hc hsum
    have Sp := spec p hp
    have Sr := spec r hr
    rw [← hc] at Sr
    exact pair_cap n p.1 p.2 r.1 r.2 (hW p hp).1 (hW r hr).1 (hW r hr).2.1 hsum (hW p hp).2.2
      _ _ (classOK_all _ Sp.1) Sp.2.2 Sp.2.1 Sr.2.1
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨b, hb, a, ha, h, step b hb a ha hf.symm h⟩
  · exact ⟨a, ha, b, hb, h, step a ha b hb hf h⟩

/-- Corollary for Cabtaxi(11): an eleven-way number n ≤ N11 has cover number at least 2 in the
graph of pairs under the cap: whichever way is removed, two of the others still give a pair with
v·d ≤ 6162136409. -/
theorem eleven_cover_two (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N11) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 11 ≤ W.card) (w : ℤ × ℤ) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w ∧ w2 ≠ w ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧
      ∃ τ : ℤ, (τ = w1.1 - w2.1 ∨ τ = -(w2.1 + w2.2) ∨ τ = w1.1 - w2.2) ∧
        vd (w1.1 + w1.2 - w2.1 - w2.2) τ ≤ 6162136409 := by
  have hc : 10 ≤ (W.erase w).card := by
    have := Finset.card_sub_one_le_card_erase (s := W) (a := w)
    omega
  obtain ⟨w1, h1, w2, h2, hlt, τ, hτ, hb⟩ :=
    cap10 n (W.erase w) (fun v hv => hW v (Finset.mem_of_mem_erase hv)) hc
  exact ⟨w1, Finset.mem_of_mem_erase h1, w2, Finset.mem_of_mem_erase h2,
    Finset.ne_of_mem_erase h1, Finset.ne_of_mem_erase h2, hlt, τ, hτ, cap_le_K _ n hn0 hN hb⟩

end Cab
