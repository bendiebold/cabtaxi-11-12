import Mathlib

/-!
Analytic core of the ten-way cap theorem (coarse form, r = 10).

`kernel_mono` : z ↦ z²(3(c − z)² + z²) is nondecreasing for z ≥ 0.
`box`         : on a box β ∈ [β0, 1], ρ ∈ [ρ0, ρ1] the kernel
                G(β, ρ) = (3(β − ρ)² + (1 − β)²)(1 − β)² is at most its value at β0 with (β0 − ρ)² replaced by W.
`box_final`   : hence G³ ≤ 27 Fb³ (1 + 3ρ²)⁴ on the box, given one rational inequality at the corner.
No sqrt, no reals: everything is over ℚ.
-/
namespace Cab

theorem kernel_mono (c z1 z2 : ℚ) (h0 : 0 ≤ z1) (h : z1 ≤ z2) :
    z1 ^ 2 * (3 * (c - z1) ^ 2 + z1 ^ 2) ≤ z2 ^ 2 * (3 * (c - z2) ^ 2 + z2 ^ 2) := by
  have hz2 : 0 ≤ z2 := le_trans h0 h
  have e2 : z2 ^ 2 * (3 * (c - z2) ^ 2 + z2 ^ 2) - z1 ^ 2 * (3 * (c - z1) ^ 2 + z1 ^ 2)
      = (z2 - z1) * (4 * (z2 ^ 3 + z2 ^ 2 * z1 + z2 * z1 ^ 2 + z1 ^ 3)
          - 6 * c * (z2 ^ 2 + z2 * z1 + z1 ^ 2) + 3 * c ^ 2 * (z2 + z1)) := by ring
  rcases eq_or_lt_of_le (add_nonneg h0 hz2) with hp | hp
  · have h1 : z1 = 0 := by linarith
    have h2 : z2 = 0 := by linarith
    rw [h1, h2]
  · have hq : 0 ≤ z1 ^ 4 + 2 * z1 ^ 3 * z2 - z1 ^ 2 * z2 ^ 2 + 2 * z1 * z2 ^ 3 + z2 ^ 4 := by
      have a1 : 0 ≤ z1 ^ 3 * z2 := mul_nonneg (pow_nonneg h0 3) hz2
      have a2 : 0 ≤ z1 * z2 ^ 3 := mul_nonneg h0 (pow_nonneg hz2 3)
      nlinarith [sq_nonneg (z1 ^ 2 - z2 ^ 2), sq_nonneg (z1 * z2)]
    have e : (z1 + z2) * (4 * (z2 ^ 3 + z2 ^ 2 * z1 + z2 * z1 ^ 2 + z1 ^ 3)
          - 6 * c * (z2 ^ 2 + z2 * z1 + z1 ^ 2) + 3 * c ^ 2 * (z2 + z1))
        = 3 * ((z1 + z2) * c - (z1 ^ 2 + z1 * z2 + z2 ^ 2)) ^ 2
          + (z1 ^ 4 + 2 * z1 ^ 3 * z2 - z1 ^ 2 * z2 ^ 2 + 2 * z1 * z2 ^ 3 + z2 ^ 4) := by ring
    have hpE : 0 ≤ (z1 + z2) * (4 * (z2 ^ 3 + z2 ^ 2 * z1 + z2 * z1 ^ 2 + z1 ^ 3)
          - 6 * c * (z2 ^ 2 + z2 * z1 + z1 ^ 2) + 3 * c ^ 2 * (z2 + z1)) := by
      rw [e]
      have := sq_nonneg ((z1 + z2) * c - (z1 ^ 2 + z1 * z2 + z2 ^ 2))
      linarith
    have hE : 0 ≤ 4 * (z2 ^ 3 + z2 ^ 2 * z1 + z2 * z1 ^ 2 + z1 ^ 3)
          - 6 * c * (z2 ^ 2 + z2 * z1 + z1 ^ 2) + 3 * c ^ 2 * (z2 + z1) := by
      by_contra hneg
      have hneg := not_le.mp hneg
      have := mul_neg_of_pos_of_neg hp hneg
      linarith
    have h3 := mul_nonneg (sub_nonneg.2 h) hE
    rw [← e2] at h3
    linarith

theorem sq_le_of_between (b ρ ρ0 ρ1 W : ℚ) (hρ0 : ρ0 ≤ ρ) (hρ1 : ρ ≤ ρ1)
    (hW0 : (b - ρ0) ^ 2 ≤ W) (hW1 : (b - ρ1) ^ 2 ≤ W) : (b - ρ) ^ 2 ≤ W := by
  rcases le_total ρ b with h | h
  · have : 0 ≤ (ρ - ρ0) * ((b - ρ) + (b - ρ0)) :=
      mul_nonneg (sub_nonneg.2 hρ0) (add_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (le_trans hρ0 h)))
    nlinarith
  · have : 0 ≤ (ρ1 - ρ) * ((ρ - b) + (ρ1 - b)) :=
      mul_nonneg (sub_nonneg.2 hρ1) (add_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (le_trans h hρ1)))
    nlinarith

/-- The kernel of the cap inequality in the scale-free variables β = s₂/s₁, ρ = t₁/s₁. -/
def G (β ρ : ℚ) : ℚ := (3 * (β - ρ) ^ 2 + (1 - β) ^ 2) * (1 - β) ^ 2

theorem G_nonneg (β ρ : ℚ) : 0 ≤ G β ρ := by
  unfold G; positivity

theorem box (β ρ β0 ρ0 ρ1 W : ℚ) (hβ0 : β0 ≤ β) (hβ1 : β ≤ 1) (hρ0 : ρ0 ≤ ρ) (hρ1 : ρ ≤ ρ1)
    (hW0 : (β0 - ρ0) ^ 2 ≤ W) (hW1 : (β0 - ρ1) ^ 2 ≤ W) :
    G β ρ ≤ (3 * W + (1 - β0) ^ 2) * (1 - β0) ^ 2 := by
  have m := kernel_mono (1 - ρ) (1 - β) (1 - β0) (by linarith) (by linarith)
  have hW := sq_le_of_between β0 ρ ρ0 ρ1 W hρ0 hρ1 hW0 hW1
  have hs : 0 ≤ (1 - β0) ^ 2 := sq_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hW hs
  unfold G
  have e1 : (3 * (β - ρ) ^ 2 + (1 - β) ^ 2) * (1 - β) ^ 2
      = (1 - β) ^ 2 * (3 * ((1 - ρ) - (1 - β)) ^ 2 + (1 - β) ^ 2) := by ring
  have e3 : (1 - β0) ^ 2 * (3 * ((1 - ρ) - (1 - β0)) ^ 2 + (1 - β0) ^ 2)
      = (3 * (β0 - ρ) ^ 2 + (1 - β0) ^ 2) * (1 - β0) ^ 2 := by ring
  rw [e1]
  nlinarith [m, h4, e3]

/-- One box of the certificate: the corner inequality `hnum` is a rational computation. -/
theorem box_final (Fb l β ρ r0 r1 b0 W : ℚ) (hFb : 0 ≤ Fb) (hl : 0 ≤ l) (hr0 : 0 ≤ r0)
    (hρ0 : r0 ≤ ρ) (hρ1 : ρ ≤ r1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hb0 : 0 ≤ b0)
    (hb : b0 ^ 3 ≤ l ^ 3 * (1 + 3 * r0 ^ 2)) (hlβ : l ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3)
    (hW0 : (b0 - r0) ^ 2 ≤ W) (hW1 : (b0 - r1) ^ 2 ≤ W)
    (hnum : ((3 * W + (1 - b0) ^ 2) * (1 - b0) ^ 2) ^ 3 ≤ 27 * Fb ^ 3 * (1 + 3 * r0 ^ 2) ^ 4) :
    G β ρ ^ 3 ≤ 27 * Fb ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have hρ : 0 ≤ ρ := le_trans hr0 hρ0
  have hsq : r0 ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr0 hρ0 2
  have hu : 1 + 3 * r0 ^ 2 ≤ 1 + 3 * ρ ^ 2 := by linarith
  have hu0 : 0 ≤ 1 + 3 * r0 ^ 2 := by positivity
  have hl3 : 0 ≤ l ^ 3 := pow_nonneg hl 3
  have h1 : b0 ^ 3 < β ^ 3 :=
    lt_of_le_of_lt (le_trans hb (mul_le_mul_of_nonneg_left hu hl3)) hlβ
  have hb0β : b0 ≤ β := le_of_lt (lt_of_pow_lt_pow_left₀ 3 hβ h1)
  have hG := box β ρ b0 r0 r1 W hb0β hβ1 hρ0 hρ1 hW0 hW1
  have h2 : G β ρ ^ 3 ≤ ((3 * W + (1 - b0) ^ 2) * (1 - b0) ^ 2) ^ 3 :=
    pow_le_pow_left₀ (G_nonneg β ρ) hG 3
  have h3 : (1 + 3 * r0 ^ 2) ^ 4 ≤ (1 + 3 * ρ ^ 2) ^ 4 := pow_le_pow_left₀ hu0 hu 4
  have h4 : 0 ≤ 27 * Fb ^ 3 := by positivity
  calc G β ρ ^ 3 ≤ ((3 * W + (1 - b0) ^ 2) * (1 - b0) ^ 2) ^ 3 := h2
    _ ≤ 27 * Fb ^ 3 * (1 + 3 * r0 ^ 2) ^ 4 := hnum
    _ ≤ 27 * Fb ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := mul_le_mul_of_nonneg_left h3 h4

end Cab
