import CabLean.Cap10Boxes
import CabLean.Cap10Arith
import CabLean.Basic

/-!
The cap for one pair of ways.

`nt_pair`       : for two ways with sums s₁ > s₂, one of the three sides τ that avoid y₁ has
                  12 (v d)³ ≤ Ψ, where v d = `vd σ τ` and Ψ = (3 (s₂ − t₁)² + σ²) σ²   (Lemmas 1, 2).
`analytic_pair` : if the two sums lie in one class (l, h], then Ψ³ ≤ 6912 Fb³ n⁴          (31 boxes).
`pair_cap`      : hence (v d)⁹ ≤ 4 Fb³ n⁴ for that side.
`cap_le_K`      : for n ≤ N11 this gives v d ≤ 6162136409, the cap of the search.
-/
namespace Cab

/-- Reduced product of the side τ against σ: (|τ| / g) · (σ / g) with g = gcd(σ, |τ|). -/
def vd (σ τ : ℤ) : ℕ :=
  τ.natAbs / Nat.gcd σ.natAbs τ.natAbs * (σ.natAbs / Nat.gcd σ.natAbs τ.natAbs)

/-- Ψ = 12 q₁ σ² = (3 (s₂ − t₁)² + σ²) σ². -/
def Psi (x1 y1 x2 y2 : ℤ) : ℤ :=
  (3 * ((x2 + y2) - (x1 - y1)) ^ 2 + (x1 + y1 - x2 - y2) ^ 2) * (x1 + y1 - x2 - y2) ^ 2

theorem cast_step (V : ℕ) (q σ Ψ : ℤ) (hq : 0 ≤ q) (hσ : 0 ≤ σ) (hΨ : 12 * (q * σ ^ 2) = Ψ)
    (hV : V ^ 3 ≤ q.natAbs * σ.natAbs ^ 2) : 12 * (V : ℤ) ^ 3 ≤ Ψ := by
  have h1 : ((V ^ 3 : ℕ) : ℤ) ≤ ((q.natAbs * σ.natAbs ^ 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hV
  have e1 : ((q.natAbs * σ.natAbs ^ 2 : ℕ) : ℤ) = q * σ ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Int.natAbs_of_nonneg hq, Int.natAbs_of_nonneg hσ]
  have e2 : ((V ^ 3 : ℕ) : ℤ) = (V : ℤ) ^ 3 := Nat.cast_pow V 3
  rw [e1, e2] at h1
  linarith

theorem nt_pair (x1 y1 x2 y2 : ℤ) (h : x1 ^ 3 + y1 ^ 3 = x2 ^ 3 + y2 ^ 3)
    (hσ : 0 < x1 + y1 - x2 - y2) :
    12 * (vd (x1 + y1 - x2 - y2) (x1 - x2) : ℤ) ^ 3 ≤ Psi x1 y1 x2 y2 ∨
    12 * (vd (x1 + y1 - x2 - y2) (-(x2 + y2)) : ℤ) ^ 3 ≤ Psi x1 y1 x2 y2 ∨
    12 * (vd (x1 + y1 - x2 - y2) (x1 - y2) : ℤ) ^ 3 ≤ Psi x1 y1 x2 y2 := by
  obtain ⟨k, hk⟩ := three_dvd_sigma x1 y1 x2 y2 h
  have hkpos : 0 < k := by omega
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = y1 ^ 2 - 3 * k * y1 + 3 * k ^ 2 := ⟨_, rfl⟩
  have hq3 : 3 * y1 ^ 2 - 3 * (x1 + y1 - x2 - y2) * y1 + (x1 + y1 - x2 - y2) ^ 2 = 3 * q := by
    rw [hk, hq]; ring
  have hprod : (x1 - x2) * (-(x2 + y2)) * (x1 - y2) = (x1 + y1 - x2 - y2) * q := by
    have L := lemma1 x1 y1 x2 y2 h
    rw [hq3] at L
    have L2 : 3 * ((x1 - x2) * (-(x2 + y2)) * (x1 - y2)) = 3 * ((x1 + y1 - x2 - y2) * q) := by
      rw [L]; ring
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) L2
  have hqpos : 0 < q := by
    rw [hq]; nlinarith [sq_nonneg (2 * y1 - 3 * k), mul_pos hkpos hkpos]
  have hnat : (x1 - x2).natAbs * (-(x2 + y2)).natAbs * (x1 - y2).natAbs
      = (x1 + y1 - x2 - y2).natAbs * q.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, ← Int.natAbs_mul, hprod]
  have hσn : 0 < (x1 + y1 - x2 - y2).natAbs := Int.natAbs_pos.mpr (ne_of_gt hσ)
  have B := prod_reduced_le _ _ _ _ _ hσn hnat
  have C := exists_cube_le _ _ _ _ B
  have hΨ : 12 * (q * (x1 + y1 - x2 - y2) ^ 2) = Psi x1 y1 x2 y2 := by
    unfold Psi
    have t := twelve_q x1 y1 x2 y2
    rw [hq3] at t
    rw [← t]; ring
  rcases C with c | c | c
  · left; exact cast_step (vd (x1 + y1 - x2 - y2) (x1 - x2)) q _ _ hqpos.le hσ.le hΨ c
  · right; left; exact cast_step (vd (x1 + y1 - x2 - y2) (-(x2 + y2))) q _ _ hqpos.le hσ.le hΨ c
  · right; right; exact cast_step (vd (x1 + y1 - x2 - y2) (x1 - y2)) q _ _ hqpos.le hσ.le hΨ c

/-- A class (l, h] of normalised sums on which the 31-box bound holds. -/
def ClassOK (l h : ℚ) : Prop :=
  ∀ β ρ : ℚ, 0 ≤ ρ → 0 < β → β ≤ 1 → 1 ≤ h ^ 3 * (1 + 3 * ρ ^ 2) → l ^ 3 * (1 + 3 * ρ ^ 2) < 1 →
    l ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3 →
    G β ρ ^ 3 ≤ 27 * (87987 / 10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4

theorem classOK_1 : ClassOK 0 (6599/250000 : ℚ) :=
  fun β ρ _ hβ hβ1 hhi _ _ => class1_u β ρ hβ.le hβ1 hhi

theorem classOK_2 : ClassOK (6599/250000 : ℚ) (169/2500 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class2_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem classOK_3 : ClassOK (169/2500 : ℚ) (251/2000 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class3_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem classOK_4 : ClassOK (251/2000 : ℚ) (2043/10000 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class4_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem classOK_5 : ClassOK (2043/10000 : ℚ) (3161/10000 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class5_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem classOK_6 : ClassOK (3161/10000 : ℚ) (1303/2500 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class6_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem classOK_7 : ClassOK (1303/2500 : ℚ) (8711/10000 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class7_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem classOK_8 : ClassOK (8711/10000 : ℚ) (618/625 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class8_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem classOK_9 : ClassOK (618/625 : ℚ) (1 : ℚ) :=
  fun β ρ hρ hβ hβ1 hhi hlo hl => class9_u β ρ hρ hβ.le hβ1 hhi hlo hl

theorem analytic_pair (S s T n l h : ℚ) (hS : 0 < S) (hs : 0 < s) (hsS : s ≤ S) (hT : 0 ≤ T)
    (hn : 4 * n = S * (S ^ 2 + 3 * T ^ 2)) (H : ClassOK l h)
    (ha_hi : S ^ 3 ≤ h ^ 3 * (4 * n)) (ha_lo : l ^ 3 * (4 * n) < S ^ 3)
    (hb_lo : l ^ 3 * (4 * n) < s ^ 3) :
    ((3 * (s - T) ^ 2 + (S - s) ^ 2) * (S - s) ^ 2) ^ 3
      ≤ 6912 * (87987 / 10000000 : ℚ) ^ 3 * n ^ 4 := by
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
    _ ≤ 27 * (87987 / 10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 * S ^ 12 :=
        mul_le_mul_of_nonneg_right hGb hS12
    _ = 27 * (87987 / 10000000 : ℚ) ^ 3 * ((1 + 3 * ρ ^ 2) * S ^ 3) ^ 4 := by ring
    _ = 27 * (87987 / 10000000 : ℚ) ^ 3 * (4 * n) ^ 4 := by rw [hu]
    _ = 6912 * (87987 / 10000000 : ℚ) ^ 3 * n ^ 4 := by ring

/-- The cap for one pair: two ways of n whose sums s₁ > s₂ lie in one class (l, h]. -/
theorem pair_cap (n x1 y1 x2 y2 : ℤ) (h1 : x1 ^ 3 + y1 ^ 3 = n) (h2 : x2 ^ 3 + y2 ^ 3 = n)
    (hs2 : 0 < x2 + y2) (hlt : x2 + y2 < x1 + y1) (ht1 : 0 ≤ x1 - y1) (l h : ℚ) (H : ClassOK l h)
    (ha_hi : ((x1 + y1 : ℤ) : ℚ) ^ 3 ≤ h ^ 3 * (4 * (n : ℚ)))
    (ha_lo : l ^ 3 * (4 * (n : ℚ)) < ((x1 + y1 : ℤ) : ℚ) ^ 3)
    (hb_lo : l ^ 3 * (4 * (n : ℚ)) < ((x2 + y2 : ℤ) : ℚ) ^ 3) :
    ∃ τ : ℤ, (τ = x1 - x2 ∨ τ = -(x2 + y2) ∨ τ = x1 - y2) ∧
      ((vd (x1 + y1 - x2 - y2) τ : ℕ) : ℚ) ^ 9
        ≤ 4 * (87987 / 10000000 : ℚ) ^ 3 * (n : ℚ) ^ 4 := by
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
  have A := analytic_pair _ _ _ _ l h hS hs hsS hT h4n H ha_hi ha_lo hb_lo
  have hPsi : ((Psi x1 y1 x2 y2 : ℤ) : ℚ)
      = (3 * (((x2 + y2 : ℤ) : ℚ) - ((x1 - y1 : ℤ) : ℚ)) ^ 2
          + (((x1 + y1 : ℤ) : ℚ) - ((x2 + y2 : ℤ) : ℚ)) ^ 2)
        * (((x1 + y1 : ℤ) : ℚ) - ((x2 + y2 : ℤ) : ℚ)) ^ 2 := by
    unfold Psi; push_cast; ring
  have key : ∀ V : ℕ, 12 * (V : ℤ) ^ 3 ≤ Psi x1 y1 x2 y2 →
      (V : ℚ) ^ 9 ≤ 4 * (87987 / 10000000 : ℚ) ^ 3 * (n : ℚ) ^ 4 := by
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

/-- For n ≤ N11 the bound (v d)⁹ ≤ 4 Fb³ n⁴ puts v d under the cap K = 6162136409 of the search. -/
theorem cap_le_K (V : ℕ) (n : ℤ) (hn0 : 0 ≤ n) (hn : n ≤ N11)
    (hV : (V : ℚ) ^ 9 ≤ 4 * (87987 / 10000000 : ℚ) ^ 3 * (n : ℚ) ^ 4) : V ≤ 6162136409 := by
  by_contra hc
  have hc' : (6162136409 : ℚ) < (V : ℚ) := by exact_mod_cast not_le.mp hc
  have hpow : (6162136409 : ℚ) ^ 9 < (V : ℚ) ^ 9 :=
    pow_lt_pow_left₀ hc' (by norm_num) (by norm_num)
  have hnq : (n : ℚ) ≤ (261858398098545372249216 : ℚ) := by
    have : n ≤ (261858398098545372249216 : ℤ) := hn
    exact_mod_cast this
  have hn0q : (0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn0
  have hn4 : (n : ℚ) ^ 4 ≤ (261858398098545372249216 : ℚ) ^ 4 := pow_le_pow_left₀ hn0q hnq 4
  have hnum : 4 * (87987 / 10000000 : ℚ) ^ 3 * (261858398098545372249216 : ℚ) ^ 4
      ≤ (6162136409 : ℚ) ^ 9 := by norm_num
  have hmul : 4 * (87987 / 10000000 : ℚ) ^ 3 * (n : ℚ) ^ 4
      ≤ 4 * (87987 / 10000000 : ℚ) ^ 3 * (261858398098545372249216 : ℚ) ^ 4 :=
    mul_le_mul_of_nonneg_left hn4 (by norm_num)
  linarith

end Cab
