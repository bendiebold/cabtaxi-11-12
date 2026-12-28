import CabLean.Cap10Main

/-!
From the reduced product `vd` to the scanner's own row product.

`rowProd p p'` is the quantity the scanner minimises to choose the row of a pair (function `is_canon` in rs14.c):
with g = gcd(|p|, |p'|), A = min/g, B = max/g, it is A (B − A).  A row (A, d) is scanned when A d ≤ K.
`rowProd_le_vd`         : for sides of opposite sign with p + p' = σ > 0, rowProd ≤ vd.
`eleven_cover_two_rows` : the corollary for Cabtaxi(11), stated with `rowProd`.
-/
namespace Cab

def rowProd (p p' : ℤ) : ℕ :=
  (min p.natAbs p'.natAbs / Nat.gcd p.natAbs p'.natAbs)
    * ((max p.natAbs p'.natAbs - min p.natAbs p'.natAbs) / Nat.gcd p.natAbs p'.natAbs)

theorem rowProd_le_vd (σ τ : ℤ) (hσ : 0 < σ) (hopp : τ * (σ - τ) < 0) :
    rowProd τ (σ - τ) ≤ vd σ τ := by
  rcases lt_trichotomy τ 0 with h | h | h
  · obtain ⟨P, hP⟩ : ∃ P : ℕ, τ = -(P : ℤ) := ⟨τ.natAbs, by omega⟩
    obtain ⟨S, hS⟩ : ∃ S : ℕ, σ = (S : ℤ) := ⟨σ.natAbs, by omega⟩
    subst hP; subst hS
    have e1 : (-(P : ℤ)).natAbs = P := by omega
    have e2 : ((S : ℤ) - -(P : ℤ)).natAbs = S + P := by omega
    have e3 : ((S : ℤ)).natAbs = S := by omega
    unfold rowProd vd
    rw [e1, e2, e3]
    have m1 : min P (S + P) = P := by omega
    have m2 : max P (S + P) - P = S := by omega
    have g1 : Nat.gcd P (S + P) = Nat.gcd S P := by rw [Nat.gcd_add_self_right, Nat.gcd_comm]
    rw [m1, m2, g1]
  · rw [h] at hopp
    simp at hopp
  · have h2 : σ - τ < 0 := by
      by_contra hc
      have := mul_nonneg h.le (not_lt.mp hc)
      linarith
    obtain ⟨S, hS⟩ : ∃ S : ℕ, σ = (S : ℤ) := ⟨σ.natAbs, by omega⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, τ = (S : ℤ) + (Q : ℤ) := ⟨(τ - σ).natAbs, by omega⟩
    subst hS; subst hQ
    have e1 : ((S : ℤ) + (Q : ℤ)).natAbs = S + Q := by omega
    have e2 : ((S : ℤ) - ((S : ℤ) + (Q : ℤ))).natAbs = Q := by omega
    have e3 : ((S : ℤ)).natAbs = S := by omega
    unfold rowProd vd
    rw [e1, e2, e3]
    have m1 : min (S + Q) Q = Q := by omega
    have m2 : max (S + Q) Q - Q = S := by omega
    have g1 : Nat.gcd (S + Q) Q = Nat.gcd S Q := by
      rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
    have g2 : Nat.gcd S (S + Q) = Nat.gcd S Q := by
      rw [Nat.add_comm, Nat.gcd_add_self_right]
    rw [m1, m2, g1, g2]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))

theorem cube_lt (a b : ℤ) (h : a < b) : a ^ 3 < b ^ 3 := by
  have hd : 0 < b - a := sub_pos.mpr h
  have hq : 0 < a ^ 2 + a * b + b ^ 2 := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), mul_pos hd hd]
  nlinarith [mul_pos hd hq]

theorem cube_inj (a b : ℤ) (h : a ^ 3 = b ^ 3) : a = b := by
  rcases lt_trichotomy a b with l | e | g
  · have := cube_lt a b l; omega
  · exact e
  · have := cube_lt b a g; omega

/-- In a pairing {a₁, −a₂ | b₁, −b₂} of two ways with positive total, the two sides have opposite signs. -/
theorem opp_sides (a1 b1 a2 b2 : ℤ) (h : a1 ^ 3 + b1 ^ 3 = a2 ^ 3 + b2 ^ 3)
    (hσ : 0 < a1 + b1 - a2 - b2) : (a1 - a2) * ((a1 + b1 - a2 - b2) - (a1 - a2)) < 0 := by
  have e : (a1 + b1 - a2 - b2) - (a1 - a2) = b1 - b2 := by ring
  rw [e]
  rcases lt_trichotomy a1 a2 with ha | ha | ha
  · have c1 := cube_lt a1 a2 ha
    have hb : b2 < b1 := by
      by_contra hb
      rcases eq_or_lt_of_le (not_lt.mp hb) with e2 | l
      · rw [e2] at h; omega
      · have c2 := cube_lt b1 b2 l; omega
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
  · rw [ha] at h
    have hb : b1 = b2 := cube_inj b1 b2 (by omega)
    rw [ha, hb] at hσ
    omega
  · have c1 := cube_lt a2 a1 ha
    have hb : b1 < b2 := by
      by_contra hb
      rcases eq_or_lt_of_le (not_lt.mp hb) with e2 | l
      · rw [e2] at h; omega
      · have c2 := cube_lt b2 b1 l; omega
    nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

/-- Corollary for Cabtaxi(11) in the scanner's terms: if n ≤ N11 has eleven ways then, whichever way w is
set aside, two of the other ways lie on a row (in one of the three pairings) with product at most
6162136409, the cap of the search.  Hence the pairs found under the cap are not all through one way. -/
theorem eleven_cover_two_rows (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N11) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 11 ≤ W.card) (w : ℤ × ℤ) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w ∧ w2 ≠ w ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ 6162136409) := by
  obtain ⟨w1, h1, w2, h2, hw1, hw2, hlt, τ, hτ, hb⟩ := eleven_cover_two n hn0 hN W hW hcard w
  refine ⟨w1, h1, w2, h2, hw1, hw2, hlt, ?_⟩
  have hσ : 0 < w1.1 + w1.2 - w2.1 - w2.2 := by linarith
  have hc1 := (hW w1 h1).1
  have hc2 := (hW w2 h2).1
  have hs2 := (hW w2 h2).2.1
  have hs1 : 0 < w1.1 + w1.2 := by linarith
  rcases hτ with e | e | e
  · -- τ = x₁ − x₂, the other side is y₁ − y₂
    right; left
    have hopp := opp_sides w1.1 w1.2 w2.1 w2.2 (by rw [hc1, hc2]) hσ
    have r := rowProd_le_vd _ _ hσ hopp
    have e2 : (w1.1 + w1.2 - w2.1 - w2.2) - (w1.1 - w2.1) = w1.2 - w2.2 := by ring
    rw [e2] at r
    rw [e] at hb
    exact le_trans r hb
  · -- τ = −s₂, the other side is s₁
    left
    have hopp : (-(w2.1 + w2.2)) * ((w1.1 + w1.2 - w2.1 - w2.2) - (-(w2.1 + w2.2))) < 0 := by
      have e2 : (w1.1 + w1.2 - w2.1 - w2.2) - (-(w2.1 + w2.2)) = w1.1 + w1.2 := by ring
      rw [e2]
      nlinarith [mul_pos hs2 hs1]
    have r := rowProd_le_vd _ _ hσ hopp
    have e2 : (w1.1 + w1.2 - w2.1 - w2.2) - (-(w2.1 + w2.2)) = w1.1 + w1.2 := by ring
    rw [e2] at r
    rw [e] at hb
    exact le_trans r hb
  · -- τ = x₁ − y₂, the other side is y₁ − x₂
    right; right
    have hσ' : 0 < w1.1 + w1.2 - w2.2 - w2.1 := by linarith
    have hopp := opp_sides w1.1 w1.2 w2.2 w2.1 (by rw [hc1, ← hc2]; ring) hσ'
    have r := rowProd_le_vd _ _ hσ' hopp
    have e2 : (w1.1 + w1.2 - w2.2 - w2.1) - (w1.1 - w2.2) = w1.2 - w2.1 := by ring
    rw [e2] at r
    have e3 : w1.1 + w1.2 - w2.2 - w2.1 = w1.1 + w1.2 - w2.1 - w2.2 := by ring
    rw [e3] at r
    rw [e] at hb
    exact le_trans r hb

end Cab
