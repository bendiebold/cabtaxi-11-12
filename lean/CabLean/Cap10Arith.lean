import Mathlib

/-!
Arithmetic core of the cap theorem (Lemmas 1 and 2 of the note, and "least of three is at most the cube root").
All statements are about integers or natural numbers; no analysis.
-/
namespace Cab

/-- If σ divides a product of three numbers, it divides the product of the three gcds with σ. -/
theorem dvd_gcd_prod (σ t1 t2 t3 : ℕ) (h : σ ∣ t1 * t2 * t3) :
    σ ∣ Nat.gcd σ t1 * Nat.gcd σ t2 * Nat.gcd σ t3 := by
  have h1 : Nat.gcd σ (t1 * t2 * t3) = σ := Nat.gcd_eq_left h
  have h2 : Nat.gcd σ (t1 * t2 * t3) ∣ Nat.gcd σ (t1 * t2) * Nat.gcd σ t3 :=
    Nat.gcd_mul_right_dvd_mul_gcd σ (t1 * t2) t3
  have h3 : Nat.gcd σ (t1 * t2) ∣ Nat.gcd σ t1 * Nat.gcd σ t2 :=
    Nat.gcd_mul_right_dvd_mul_gcd σ t1 t2
  rw [h1] at h2
  exact dvd_trans h2 (Nat.mul_dvd_mul_right h3 _)

/-- Lemma 2 in product form: with tᵢ = vᵢ gᵢ, σ = dᵢ gᵢ, t₁t₂t₃ = σ q and σ ≤ g₁g₂g₃,
the three reduced products multiply to at most q σ². -/
theorem prod_bound_aux (σ q v1 v2 v3 d1 d2 d3 g1 g2 g3 : ℕ) (hσ : 0 < σ)
    (e1 : σ = d1 * g1) (e2 : σ = d2 * g2) (e3 : σ = d3 * g3)
    (h : (v1 * g1) * (v2 * g2) * (v3 * g3) = σ * q) (hG : σ ≤ g1 * g2 * g3) :
    (v1 * d1) * (v2 * d2) * (v3 * d3) ≤ q * σ ^ 2 := by
  have key : (v1 * d1) * (v2 * d2) * (v3 * d3) * (g1 * g2 * g3) ^ 2
      = ((v1 * g1) * (v2 * g2) * (v3 * g3)) * ((d1 * g1) * (d2 * g2) * (d3 * g3)) := by ring
  rw [h, ← e1, ← e2, ← e3] at key
  have hsq : σ ^ 2 ≤ (g1 * g2 * g3) ^ 2 := Nat.pow_le_pow_left hG 2
  have h5 : (v1 * d1) * (v2 * d2) * (v3 * d3) * σ ^ 2 ≤ q * σ ^ 2 * σ ^ 2 := by
    calc (v1 * d1) * (v2 * d2) * (v3 * d3) * σ ^ 2
        ≤ (v1 * d1) * (v2 * d2) * (v3 * d3) * (g1 * g2 * g3) ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = σ * q * (σ * σ * σ) := key
      _ = q * σ ^ 2 * σ ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right h5 (by positivity)

/-- Lemma 2 for actual gcds: for positive σ and t₁t₂t₃ = σ q, the reduced products
(tᵢ / gᵢ)(σ / gᵢ), gᵢ = gcd(σ, tᵢ), multiply to at most q σ². -/
theorem prod_reduced_le (σ q t1 t2 t3 : ℕ) (hσ : 0 < σ) (h : t1 * t2 * t3 = σ * q) :
    (t1 / Nat.gcd σ t1 * (σ / Nat.gcd σ t1)) * (t2 / Nat.gcd σ t2 * (σ / Nat.gcd σ t2))
      * (t3 / Nat.gcd σ t3 * (σ / Nat.gcd σ t3)) ≤ q * σ ^ 2 := by
  have hd : σ ∣ t1 * t2 * t3 := ⟨q, h⟩
  have hG : σ ≤ Nat.gcd σ t1 * Nat.gcd σ t2 * Nat.gcd σ t3 :=
    Nat.le_of_dvd
      (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hσ) (Nat.gcd_pos_of_pos_left _ hσ))
        (Nat.gcd_pos_of_pos_left _ hσ))
      (dvd_gcd_prod σ t1 t2 t3 hd)
  apply prod_bound_aux σ q _ _ _ _ _ _ (Nat.gcd σ t1) (Nat.gcd σ t2) (Nat.gcd σ t3) hσ
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left σ t1)).symm
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left σ t2)).symm
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_left σ t3)).symm
  · rw [Nat.div_mul_cancel (Nat.gcd_dvd_right σ t1), Nat.div_mul_cancel (Nat.gcd_dvd_right σ t2),
      Nat.div_mul_cancel (Nat.gcd_dvd_right σ t3)]
    exact h
  · exact hG

/-- The least of three numbers is at most the cube root of their product. -/
theorem exists_cube_le (a b c M : ℕ) (h : a * b * c ≤ M) :
    a ^ 3 ≤ M ∨ b ^ 3 ≤ M ∨ c ^ 3 ≤ M := by
  rcases le_total a b with hab | hba
  · rcases le_total a c with hac | hca
    · left
      calc a ^ 3 = a * a * a := by ring
        _ ≤ a * b * c := by gcongr
        _ ≤ M := h
    · right; right
      have hcb : c ≤ b := le_trans hca hab
      calc c ^ 3 = c * c * c := by ring
        _ ≤ a * b * c := by gcongr
        _ ≤ M := h
  · rcases le_total b c with hbc | hcb
    · right; left
      calc b ^ 3 = b * b * b := by ring
        _ ≤ a * b * c := by gcongr
        _ ≤ M := h
    · right; right
      have hca : c ≤ a := le_trans hcb hba
      calc c ^ 3 = c * c * c := by ring
        _ ≤ a * b * c := by gcongr
        _ ≤ M := h

/-- Lemma 1 (Wooley 1995, eq. (5)) for the three sides that avoid y₁. -/
theorem lemma1 (x1 y1 x2 y2 : ℤ) (h : x1 ^ 3 + y1 ^ 3 = x2 ^ 3 + y2 ^ 3) :
    3 * ((x1 - x2) * (-(x2 + y2)) * (x1 - y2))
      = (x1 + y1 - x2 - y2)
        * (3 * y1 ^ 2 - 3 * (x1 + y1 - x2 - y2) * y1 + (x1 + y1 - x2 - y2) ^ 2) := by
  linear_combination (-1 : ℤ) * h

/-- 12 q₁ = 3 (s₂ − t₁)² + σ². -/
theorem twelve_q (x1 y1 x2 y2 : ℤ) :
    4 * (3 * y1 ^ 2 - 3 * (x1 + y1 - x2 - y2) * y1 + (x1 + y1 - x2 - y2) ^ 2)
      = 3 * ((x2 + y2) - (x1 - y1)) ^ 2 + (x1 + y1 - x2 - y2) ^ 2 := by
  ring

theorem three_dvd_cube_sub (z : ℤ) : (3 : ℤ) ∣ z ^ 3 - z := by
  have e : z ^ 3 - z = (z - 1) * z * (z + 1) := by ring
  rw [e]
  have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hz with h | h | h
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero h) _) _
  · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero (by omega)) _) _
  · exact Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (by omega)) _

/-- σ = s₁ − s₂ is divisible by 3. -/
theorem three_dvd_sigma (x1 y1 x2 y2 : ℤ) (h : x1 ^ 3 + y1 ^ 3 = x2 ^ 3 + y2 ^ 3) :
    (3 : ℤ) ∣ x1 + y1 - x2 - y2 := by
  have e : x1 + y1 - x2 - y2
      = -((x1 ^ 3 - x1) + (y1 ^ 3 - y1) - (x2 ^ 3 - x2) - (y2 ^ 3 - y2)) := by
    linear_combination h
  rw [e]
  exact (dvd_neg.mpr (dvd_sub (dvd_sub (dvd_add (three_dvd_cube_sub x1) (three_dvd_cube_sub y1))
    (three_dvd_cube_sub x2)) (three_dvd_cube_sub y2)))

end Cab
