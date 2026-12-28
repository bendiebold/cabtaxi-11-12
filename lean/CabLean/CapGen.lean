import CabLean.Cap10Row

/-!
The cap theorem for any box certificate.

A certificate is a constant `Fb`, a number of classes `m`, and edges `edge 0 = 0 < … < edge m = 1` such that
every class `(edge k, edge (k+1)]` satisfies the kernel bound `ClassOKF Fb`.

`capF`        : among any `m + 1` ways of `n`, two have a side with `(v d)⁹ ≤ 4 Fb³ n⁴`.
`cap_le_KF`   : if `4 Fb³ N⁴ ≤ K⁹` and `0 ≤ n ≤ N`, that gives `v d ≤ K`.
`cover_rows`  : hence, for `n ≤ N` with at least `m + 1 + j` ways, after any `j` ways are set aside two of the
                others still lie on a row with `rowProd ≤ K`: the cover number of `n` is at least `j + 1`.
-/
namespace Cab

/-- A class `(l, h]` of normalised sums on which the kernel bound holds with constant `Fb`. -/
def ClassOKF (Fb l h : ℚ) : Prop :=
  ∀ β ρ : ℚ, 0 ≤ ρ → 0 < β → β ≤ 1 → 1 ≤ h ^ 3 * (1 + 3 * ρ ^ 2) → l ^ 3 * (1 + 3 * ρ ^ 2) < 1 →
    l ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3 → G β ρ ^ 3 ≤ 27 * Fb ^ 3 * (1 + 3 * ρ ^ 2) ^ 4

/-- The first class `(0, h]`: there `G ≤ u`, and `h ≤ 3 Fb` is enough. -/
theorem classOKF_first (Fb h : ℚ) (he : h ^ 3 ≤ 27 * Fb ^ 3) : ClassOKF Fb 0 h := by
  intro β ρ _ hβ hβ1 hhi _ _
  have m := kernel_mono (1 - ρ) (1 - β) 1 (by linarith) (by linarith)
  have hG : G β ρ ≤ 1 + 3 * ρ ^ 2 := by
    unfold G
    nlinarith [m]
  have hu : (0 : ℚ) ≤ 1 + 3 * ρ ^ 2 := by positivity
  have h3 : G β ρ ^ 3 ≤ (1 + 3 * ρ ^ 2) ^ 3 := pow_le_pow_left₀ (G_nonneg β ρ) hG 3
  have hk : 1 ≤ 27 * Fb ^ 3 * (1 + 3 * ρ ^ 2) := by
    have := mul_le_mul_of_nonneg_right he hu
    linarith
  have hu3 : (0 : ℚ) ≤ (1 + 3 * ρ ^ 2) ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_right hk hu3
  calc G β ρ ^ 3 ≤ (1 + 3 * ρ ^ 2) ^ 3 := h3
    _ = 1 * (1 + 3 * ρ ^ 2) ^ 3 := by ring
    _ ≤ 27 * Fb ^ 3 * (1 + 3 * ρ ^ 2) * (1 + 3 * ρ ^ 2) ^ 3 := this
    _ = 27 * Fb ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by ring

theorem analytic_pairF (Fb S s T n l h : ℚ) (hS : 0 < S) (hs : 0 < s) (hsS : s ≤ S) (hT : 0 ≤ T)
    (hn : 4 * n = S * (S ^ 2 + 3 * T ^ 2)) (H : ClassOKF Fb l h)
    (ha_hi : S ^ 3 ≤ h ^ 3 * (4 * n)) (ha_lo : l ^ 3 * (4 * n) < S ^ 3)
    (hb_lo : l ^ 3 * (4 * n) < s ^ 3) :
    ((3 * (s - T) ^ 2 + (S - s) ^ 2) * (S - s) ^ 2) ^ 3 ≤ 6912 * Fb ^ 3 * n ^ 4 := by
  have hS3 : 0 < S ^ 3 := by positivity
  have hSne : S ≠ 0 := ne_of_gt hS
  obtain ⟨β, hβS⟩ : ∃ β : ℚ, β * S = s := ⟨s / S, div_mul_cancel₀ s hSne⟩
  obtain ⟨ρ, hρS⟩ : ∃ ρ : ℚ, ρ * S = T := ⟨T / S, div_mul_cancel₀ T hSne⟩
  have hu : (1 + 3 * ρ ^ 2) * S ^ 3 = 4 * n := by
    have e : (1 + 3 * ρ ^ 2) * S ^ 3 = S * (S ^ 2 + 3 * (ρ * S) ^ 2) := by ring
    rw [e, hρS, ← hn]
  have hβ3 : β ^ 3 * S ^ 3 = s ^ 3 := by
    have e : β ^ 3 * S ^ 3 = (β * S) ^ 3 := by ring
    rw [e, hβS]
  have hβpos : 0 < β := by
    by_contra hc
    have hc' : β ≤ 0 := not_lt.mp hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc') hS.le]
  have hβ1 : β ≤ 1 := by
    have : β * S ≤ 1 * S := by rw [hβS]; linarith
    exact le_of_mul_le_mul_right this hS
  have hρ0 : 0 ≤ ρ := by
    by_contra hc
    have hc' : ρ < 0 := not_le.mp hc
    nlinarith [mul_pos (neg_pos.mpr hc') hS]
  have c1 : 1 ≤ h ^ 3 * (1 + 3 * ρ ^ 2) := by
    have : 1 * S ^ 3 ≤ h ^ 3 * (1 + 3 * ρ ^ 2) * S ^ 3 := by
      rw [mul_assoc, hu]; linarith
    exact le_of_mul_le_mul_right this hS3
  have c2 : l ^ 3 * (1 + 3 * ρ ^ 2) < 1 := by
    have : l ^ 3 * (1 + 3 * ρ ^ 2) * S ^ 3 < 1 * S ^ 3 := by
      rw [mul_assoc, hu]; linarith
    exact lt_of_mul_lt_mul_right this hS3.le
  have c3 : l ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3 := by
    have : l ^ 3 * (1 + 3 * ρ ^ 2) * S ^ 3 < β ^ 3 * S ^ 3 := by
      rw [mul_assoc, hu, hβ3]; exact hb_lo
    exact lt_of_mul_lt_mul_right this hS3.le
  have hGb := H β ρ hρ0 hβpos hβ1 c1 c2 c3
  have hG : G β ρ * S ^ 4 = (3 * (s - T) ^ 2 + (S - s) ^ 2) * (S - s) ^ 2 := by
    have e : G β ρ * S ^ 4
        = (3 * (β * S - ρ * S) ^ 2 + (S - β * S) ^ 2) * (S - β * S) ^ 2 := by
      unfold G; ring
    rw [e, hβS, hρS]
  have hS12 : (0 : ℚ) ≤ S ^ 12 := by positivity
  calc ((3 * (s - T) ^ 2 + (S - s) ^ 2) * (S - s) ^ 2) ^ 3 = G β ρ ^ 3 * S ^ 12 := by
        rw [← hG]; ring
    _ ≤ 27 * Fb ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 * S ^ 12 := mul_le_mul_of_nonneg_right hGb hS12
    _ = 27 * Fb ^ 3 * ((1 + 3 * ρ ^ 2) * S ^ 3) ^ 4 := by ring
    _ = 27 * Fb ^ 3 * (4 * n) ^ 4 := by rw [hu]
    _ = 6912 * Fb ^ 3 * n ^ 4 := by ring

/-- The cap for one pair: two ways of `n` whose sums `s₁ > s₂` lie in one class `(l, h]`. -/
theorem pair_capF (Fb : ℚ) (n x1 y1 x2 y2 : ℤ) (h1 : x1 ^ 3 + y1 ^ 3 = n)
    (h2 : x2 ^ 3 + y2 ^ 3 = n) (hs2 : 0 < x2 + y2) (hlt : x2 + y2 < x1 + y1) (ht1 : 0 ≤ x1 - y1)
    (l h : ℚ) (H : ClassOKF Fb l h)
    (ha_hi : ((x1 + y1 : ℤ) : ℚ) ^ 3 ≤ h ^ 3 * (4 * (n : ℚ)))
    (ha_lo : l ^ 3 * (4 * (n : ℚ)) < ((x1 + y1 : ℤ) : ℚ) ^ 3)
    (hb_lo : l ^ 3 * (4 * (n : ℚ)) < ((x2 + y2 : ℤ) : ℚ) ^ 3) :
    ∃ τ : ℤ, (τ = x1 - x2 ∨ τ = -(x2 + y2) ∨ τ = x1 - y2) ∧
      ((vd (x1 + y1 - x2 - y2) τ : ℕ) : ℚ) ^ 9 ≤ 4 * Fb ^ 3 * (n : ℚ) ^ 4 := by
  have hσ : 0 < x1 + y1 - x2 - y2 := by linarith
  have hcube : x1 ^ 3 + y1 ^ 3 = x2 ^ 3 + y2 ^ 3 := by rw [h1, h2]
  have h4n : 4 * (n : ℚ) = ((x1 + y1 : ℤ) : ℚ)
      * (((x1 + y1 : ℤ) : ℚ) ^ 2 + 3 * ((x1 - y1 : ℤ) : ℚ) ^ 2) := by
    have hz : 4 * n = (x1 + y1) * ((x1 + y1) ^ 2 + 3 * (x1 - y1) ^ 2) := by rw [← h1]; ring
    exact_mod_cast hz
  have hS : (0 : ℚ) < ((x1 + y1 : ℤ) : ℚ) := by
    have : (0 : ℤ) < x1 + y1 := by linarith
    exact_mod_cast this
  have hs : (0 : ℚ) < ((x2 + y2 : ℤ) : ℚ) := by exact_mod_cast hs2
  have hsS : ((x2 + y2 : ℤ) : ℚ) ≤ ((x1 + y1 : ℤ) : ℚ) := by exact_mod_cast hlt.le
  have hT : (0 : ℚ) ≤ ((x1 - y1 : ℤ) : ℚ) := by exact_mod_cast ht1
  have A := analytic_pairF Fb _ _ _ _ l h hS hs hsS hT h4n H ha_hi ha_lo hb_lo
  have hPsi : ((Psi x1 y1 x2 y2 : ℤ) : ℚ)
      = (3 * (((x2 + y2 : ℤ) : ℚ) - ((x1 - y1 : ℤ) : ℚ)) ^ 2
          + (((x1 + y1 : ℤ) : ℚ) - ((x2 + y2 : ℤ) : ℚ)) ^ 2)
        * (((x1 + y1 : ℤ) : ℚ) - ((x2 + y2 : ℤ) : ℚ)) ^ 2 := by
    unfold Psi; push_cast; ring
  have key : ∀ V : ℕ, 12 * (V : ℤ) ^ 3 ≤ Psi x1 y1 x2 y2 →
      (V : ℚ) ^ 9 ≤ 4 * Fb ^ 3 * (n : ℚ) ^ 4 := by
    intro V hV
    have hVq : 12 * (V : ℚ) ^ 3 ≤ ((Psi x1 y1 x2 y2 : ℤ) : ℚ) := by exact_mod_cast hV
    have h0 : (0 : ℚ) ≤ 12 * (V : ℚ) ^ 3 := by positivity
    have h3 : (12 * (V : ℚ) ^ 3) ^ 3 ≤ ((Psi x1 y1 x2 y2 : ℤ) : ℚ) ^ 3 :=
      pow_le_pow_left₀ h0 hVq 3
    rw [hPsi] at h3
    have e : (12 * (V : ℚ) ^ 3) ^ 3 = 1728 * (V : ℚ) ^ 9 := by ring
    rw [e] at h3
    linarith [A]
  rcases nt_pair x1 y1 x2 y2 hcube hσ with c | c | c
  · exact ⟨x1 - x2, Or.inl rfl, key _ c⟩
  · exact ⟨-(x2 + y2), Or.inr (Or.inl rfl), key _ c⟩
  · exact ⟨x1 - y2, Or.inr (Or.inr rfl), key _ c⟩

/-- For `0 ≤ n ≤ N` and `4 Fb³ N⁴ ≤ K⁹`, the bound `(v d)⁹ ≤ 4 Fb³ n⁴` puts `v d` under `K`. -/
theorem cap_le_KF (Fb : ℚ) (hFb : 0 ≤ Fb) (N K : ℕ)
    (hnum : 4 * Fb ^ 3 * (N : ℚ) ^ 4 ≤ (K : ℚ) ^ 9) (V : ℕ) (n : ℤ) (hn0 : 0 ≤ n)
    (hn : n ≤ (N : ℤ)) (hV : (V : ℚ) ^ 9 ≤ 4 * Fb ^ 3 * (n : ℚ) ^ 4) : V ≤ K := by
  by_contra hc
  have hc' : (K : ℚ) < (V : ℚ) := by exact_mod_cast not_le.mp hc
  have hK0 : (0 : ℚ) ≤ (K : ℚ) := Nat.cast_nonneg K
  have hpow : (K : ℚ) ^ 9 < (V : ℚ) ^ 9 := pow_lt_pow_left₀ hc' hK0 (by norm_num)
  have hnq : (n : ℚ) ≤ (N : ℚ) := by exact_mod_cast hn
  have hn0q : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn0
  have hn4 : (n : ℚ) ^ 4 ≤ (N : ℚ) ^ 4 := pow_le_pow_left₀ hn0q hnq 4
  have hmul : 4 * Fb ^ 3 * (n : ℚ) ^ 4 ≤ 4 * Fb ^ 3 * (N : ℚ) ^ 4 :=
    mul_le_mul_of_nonneg_left hn4 (by positivity)
  linarith

/-- A box certificate with `m` classes. -/
structure CapCert (Fb : ℚ) (m : ℕ) (edge : ℕ → ℚ) : Prop where
  e0 : edge 0 = 0
  em : edge m = 1
  ok : ∀ k < m, ClassOKF Fb (edge k) (edge (k + 1))

/-- Every sum of a way falls in one class of the certificate. -/
theorem exists_class {Fb : ℚ} {m : ℕ} {edge : ℕ → ℚ} (C : CapCert Fb m edge) (n s : ℤ)
    (hs : 0 < s) (h4 : s ^ 3 ≤ 4 * n) :
    ∃ k, k < m ∧ edge k ^ 3 * (4 * (n : ℚ)) < (s : ℚ) ^ 3 ∧
      (s : ℚ) ^ 3 ≤ edge (k + 1) ^ 3 * (4 * (n : ℚ)) := by
  have hsq : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hcast : (s : ℚ) ^ 3 ≤ 4 * (n : ℚ) := by exact_mod_cast h4
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have e1 := C.e0
      have e2 := C.em
      rw [h0] at e2
      rw [e1] at e2
      exact absurd e2 (by norm_num)
    · exact h0
  have hex : ∃ k, (s : ℚ) ^ 3 ≤ edge (k + 1) ^ 3 * (4 * (n : ℚ)) := by
    refine ⟨m - 1, ?_⟩
    have e : m - 1 + 1 = m := by omega
    rw [e, C.em]
    linarith
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have hle : Nat.find hex ≤ m - 1 := by
      apply Nat.find_min'
      have e : m - 1 + 1 = m := by omega
      rw [e, C.em]
      linarith
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, C.e0]
      have e : (0 : ℚ) ^ 3 * (4 * (n : ℚ)) = 0 := by ring
      rw [e]
      exact pow_pos hsq 3
    · have hlt : Nat.find hex - 1 < Nat.find hex := by omega
      have hmin := Nat.find_min hex hlt
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at hmin
      exact not_le.mp hmin

/-- **The cap theorem for a certificate.** Among any `m + 1` ways of `n`, two have a side whose reduced
product satisfies `(v d)⁹ ≤ 4 Fb³ n⁴`. -/
theorem capF {Fb : ℚ} {m : ℕ} {edge : ℕ → ℚ} (C : CapCert Fb m edge) (n : ℤ)
    (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : m + 1 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧
      ∃ τ : ℤ, (τ = w1.1 - w2.1 ∨ τ = -(w2.1 + w2.2) ∨ τ = w1.1 - w2.2) ∧
        ((vd (w1.1 + w1.2 - w2.1 - w2.2) τ : ℕ) : ℚ) ^ 9 ≤ 4 * Fb ^ 3 * (n : ℚ) ^ 4 := by
  classical
  have spec : ∀ w ∈ W, ∃ k, k < m ∧
      edge k ^ 3 * (4 * (n : ℚ)) < ((w.1 + w.2 : ℤ) : ℚ) ^ 3 ∧
      ((w.1 + w.2 : ℤ) : ℚ) ^ 3 ≤ edge (k + 1) ^ 3 * (4 * (n : ℚ)) :=
    fun w hw => exists_class C n (w.1 + w.2) (hW w hw).2.1 (way_cube_le n w (hW w hw))
  -- choose a class for every way
  let f : (ℤ × ℤ) → ℕ := fun w => if hw : w ∈ W then (spec w hw).choose else 0
  have hf : ∀ w (hw : w ∈ W), f w = (spec w hw).choose := fun w hw => by simp [f, hw]
  have hfspec : ∀ w ∈ W, f w < m ∧
      edge (f w) ^ 3 * (4 * (n : ℚ)) < ((w.1 + w.2 : ℤ) : ℚ) ^ 3 ∧
      ((w.1 + w.2 : ℤ) : ℚ) ^ 3 ≤ edge (f w + 1) ^ 3 * (4 * (n : ℚ)) := by
    intro w hw
    rw [hf w hw]
    exact (spec w hw).choose_spec
  have hmaps : ∀ w ∈ W, f w ∈ Finset.range m :=
    fun w hw => Finset.mem_range.mpr (hfspec w hw).1
  have hlt : (Finset.range m).card < W.card := by rw [Finset.card_range]; omega
  obtain ⟨a, ha, b, hb, hab, hfab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hne : a.1 + a.2 ≠ b.1 + b.2 :=
    fun heq => hab (way_eq_of_sum_eq n a b (hW a ha) (hW b hb) heq)
  have step : ∀ p ∈ W, ∀ r ∈ W, f p = f r → r.1 + r.2 < p.1 + p.2 →
      ∃ τ : ℤ, (τ = p.1 - r.1 ∨ τ = -(r.1 + r.2) ∨ τ = p.1 - r.2) ∧
        ((vd (p.1 + p.2 - r.1 - r.2) τ : ℕ) : ℚ) ^ 9 ≤ 4 * Fb ^ 3 * (n : ℚ) ^ 4 := by
    intro p hp r hr hc hsum
    have Sp := hfspec p hp
    have Sr := hfspec r hr
    rw [← hc] at Sr
    exact pair_capF Fb n p.1 p.2 r.1 r.2 (hW p hp).1 (hW r hr).1 (hW r hr).2.1 hsum
      (hW p hp).2.2 _ _ (C.ok _ Sp.1) Sp.2.2 Sp.2.1 Sr.2.1
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨b, hb, a, ha, h, step b hb a ha hfab.symm h⟩
  · exact ⟨a, ha, b, hb, h, step a ha b hb hfab h⟩

/-- From a side with small `vd` to a row with small `rowProd`, in one of the three pairings. -/
theorem row_of_side (n : ℤ) (w1 w2 : ℤ × ℤ) (h1 : IsWayC n w1) (h2 : IsWayC n w2)
    (hlt : w2.1 + w2.2 < w1.1 + w1.2) (τ : ℤ)
    (hτ : τ = w1.1 - w2.1 ∨ τ = -(w2.1 + w2.2) ∨ τ = w1.1 - w2.2) (K : ℕ)
    (hb : vd (w1.1 + w1.2 - w2.1 - w2.2) τ ≤ K) :
    rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ K ∨
    rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ K ∨
    rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ K := by
  have hσ : 0 < w1.1 + w1.2 - w2.1 - w2.2 := by linarith
  have hc1 := h1.1
  have hc2 := h2.1
  have hs2 := h2.2.1
  have hs1 : 0 < w1.1 + w1.2 := by linarith
  rcases hτ with e | e | e
  · right; left
    have hopp := opp_sides w1.1 w1.2 w2.1 w2.2 (by rw [hc1, hc2]) hσ
    have r := rowProd_le_vd _ _ hσ hopp
    have e2 : (w1.1 + w1.2 - w2.1 - w2.2) - (w1.1 - w2.1) = w1.2 - w2.2 := by ring
    rw [e2] at r
    rw [e] at hb
    exact le_trans r hb
  · left
    have hopp : (-(w2.1 + w2.2)) * ((w1.1 + w1.2 - w2.1 - w2.2) - (-(w2.1 + w2.2))) < 0 := by
      have e2 : (w1.1 + w1.2 - w2.1 - w2.2) - (-(w2.1 + w2.2)) = w1.1 + w1.2 := by ring
      rw [e2]
      nlinarith [mul_pos hs2 hs1]
    have r := rowProd_le_vd _ _ hσ hopp
    have e2 : (w1.1 + w1.2 - w2.1 - w2.2) - (-(w2.1 + w2.2)) = w1.1 + w1.2 := by ring
    rw [e2] at r
    rw [e] at hb
    exact le_trans r hb
  · right; right
    have hσ' : 0 < w1.1 + w1.2 - w2.2 - w2.1 := by linarith
    have hopp := opp_sides w1.1 w1.2 w2.2 w2.1 (by rw [hc1, ← hc2]; ring) hσ'
    have r := rowProd_le_vd _ _ hσ' hopp
    have e2 : (w1.1 + w1.2 - w2.2 - w2.1) - (w1.1 - w2.2) = w1.2 - w2.1 := by ring
    rw [e2] at r
    have e3 : w1.1 + w1.2 - w2.2 - w2.1 = w1.1 + w1.2 - w2.1 - w2.2 := by ring
    rw [e3] at r
    rw [e] at hb
    exact le_trans r hb

/-- The cap for a certificate, stated with the row product of one of the three pairings. -/
theorem capF_rows {Fb : ℚ} {m : ℕ} {edge : ℕ → ℚ} (C : CapCert Fb m edge) (n : ℤ)
    (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : m + 1 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ 4 * Fb ^ 3 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, τ, hτ, hb⟩ := capF C n W hW hcard
  refine ⟨w1, h1, w2, h2, hlt, ?_⟩
  have key : ∀ p : ℕ, p ≤ vd (w1.1 + w1.2 - w2.1 - w2.2) τ →
      (p : ℚ) ^ 9 ≤ 4 * Fb ^ 3 * (n : ℚ) ^ 4 := by
    intro p hp
    have h0 : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
    have hpq : (p : ℚ) ≤ ((vd (w1.1 + w1.2 - w2.1 - w2.2) τ : ℕ) : ℚ) := by exact_mod_cast hp
    exact le_trans (pow_le_pow_left₀ h0 hpq 9) hb
  rcases row_of_side n w1 w2 (hW w1 h1) (hW w2 h2) hlt τ hτ _ (le_refl _) with r | r | r
  · exact ⟨_, Or.inl rfl, key _ r⟩
  · exact ⟨_, Or.inr (Or.inl rfl), key _ r⟩
  · exact ⟨_, Or.inr (Or.inr rfl), key _ r⟩

/-- **Cover number.** Let the certificate have `m` classes and `4 Fb³ N⁴ ≤ K⁹`. If `0 ≤ n ≤ N` has at
least `m + 1 + j` ways then, whichever set `S` of at most `j` ways is set aside, two of the other ways
lie on a row with `rowProd ≤ K` in one of the three pairings.  So no `j` ways meet every pair under the
cap: the cover number of `n` is at least `j + 1`. -/
theorem cover_rows {Fb : ℚ} {m : ℕ} {edge : ℕ → ℚ} (C : CapCert Fb m edge) (hFb : 0 ≤ Fb)
    (N K : ℕ) (hnum : 4 * Fb ^ 3 * (N : ℚ) ^ 4 ≤ (K : ℚ) ^ 9) (n : ℤ) (hn0 : 0 ≤ n)
    (hN : n ≤ (N : ℤ)) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (j : ℕ)
    (hcard : m + 1 + j ≤ W.card) (S : Finset (ℤ × ℤ)) (hS : S.card ≤ j) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ∉ S ∧ w2 ∉ S ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ K ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ K ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ K) := by
  classical
  have hc : m + 1 ≤ (W \ S).card := by
    have h1 := Finset.le_card_sdiff S W
    omega
  obtain ⟨w1, h1, w2, h2, hlt, τ, hτ, hb⟩ :=
    capF C n (W \ S) (fun v hv => hW v (Finset.mem_sdiff.mp hv).1) hc
  have m1 := Finset.mem_sdiff.mp h1
  have m2 := Finset.mem_sdiff.mp h2
  have hV := cap_le_KF Fb hFb N K hnum _ n hn0 hN hb
  exact ⟨w1, m1.1, w2, m2.1, m1.2, m2.2, hlt,
    row_of_side n w1 w2 (hW w1 m1.1) (hW w2 m2.1) hlt τ hτ K hV⟩

end Cab
