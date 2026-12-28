import CabLean.CapR3Boxes
import CabLean.CapR4Boxes
import CabLean.CapR5Boxes
import CabLean.CapR6Boxes
import CabLean.CapR7Boxes
import CabLean.CapR8Boxes
import CabLean.CapR9Boxes
import CabLean.CapR10Boxes
import CabLean.CapR11Boxes
import CabLean.CapR12Boxes

/-!
The Cap Theorem with its table of constants, for every n.

Among any r ways of n (2 ≤ r ≤ 12), two lie on a row (in one of the three pairings) whose product p = A·d satisfies
    p⁹ ≤ C_r⁹ n⁴,      that is      A·d ≤ C_r n^(4/9),
with C_2 … C_12 = 0.8088261, 0.5647847, 0.4526417, 0.3694243, 0.3178907, 0.2836535, 0.2595259, 0.2408251,
0.2231077, 0.2080211, 0.1956982.

`pair_cap_exact` : the two-way case in exact form, 27 p⁹ ≤ 4 n⁴   (constant 4^(1/9) / 3^(1/3)).
`cap_theorem`  : all r from 2 to 12.
Each r ≥ 3 has its own box certificate certC<r>.json (scale-free form: 4 F³ ≤ C_r⁹).
-/
set_option linter.style.longLine false

namespace Cab

/-- Edges of the one-class certificate behind the pair cap. -/
def pair_edge : ℕ → ℚ
  | 0 => 0
  | _ => 1

theorem pair_cert : CapCert (1/3 : ℚ) 1 pair_edge where
  e0 := rfl
  em := rfl
  ok := by
    intro k hk
    interval_cases k
    exact classOKF_first (1/3 : ℚ) 1 (by norm_num)

/-- **Pair cap, exact form.** Any two ways of `n` lie on a row with `27 p⁹ ≤ 4 n⁴`. -/
theorem pair_cap_exact (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 2 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      27 * (p : ℚ) ^ 9 ≤ 4 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows pair_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have e : 4 * (1 / 3 : ℚ) ^ 3 * (n : ℚ) ^ 4 = 4 / 27 * (n : ℚ) ^ 4 := by ring
  rw [e] at hb
  linarith

theorem cap_r3 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 3 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (5647847/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r3_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r3_num hn4)

theorem cap_r4 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 4 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (4526417/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r4_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r4_num hn4)

theorem cap_r5 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 5 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (3694243/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r5_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r5_num hn4)

theorem cap_r6 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 6 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (3178907/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r6_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r6_num hn4)

theorem cap_r7 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 7 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (2836535/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r7_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  have e : (2836535/10000000 : ℚ) = (567307/2000000 : ℚ) := by norm_num
  rw [e]
  exact le_trans hb (mul_le_mul_of_nonneg_right r7_num hn4)

theorem cap_r8 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 8 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (2595259/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r8_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r8_num hn4)

theorem cap_r9 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 9 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (2408251/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r9_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r9_num hn4)

theorem cap_r10 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 10 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (2231077/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r10_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r10_num hn4)

theorem cap_r11 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 11 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (2080211/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r11_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  exact le_trans hb (mul_le_mul_of_nonneg_right r11_num hn4)

theorem cap_r12 (n : ℤ) (W : Finset (ℤ × ℤ)) (hW : ∀ w ∈ W, IsWayC n w) (hcard : 12 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ (1956982/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4 := by
  obtain ⟨w1, h1, w2, h2, hlt, p, hp, hb⟩ := capF_rows r12_cert n W hW (by omega)
  refine ⟨w1, h1, w2, h2, hlt, p, hp, ?_⟩
  have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
  have e : (1956982/10000000 : ℚ) = (978491/5000000 : ℚ) := by norm_num
  rw [e]
  exact le_trans hb (mul_le_mul_of_nonneg_right r12_num hn4)

/-- The constants of the Cap Theorem. -/
def capConst : ℕ → ℚ
  | 2 => (8088261/10000000 : ℚ)
  | 3 => (5647847/10000000 : ℚ)
  | 4 => (4526417/10000000 : ℚ)
  | 5 => (3694243/10000000 : ℚ)
  | 6 => (3178907/10000000 : ℚ)
  | 7 => (2836535/10000000 : ℚ)
  | 8 => (2595259/10000000 : ℚ)
  | 9 => (2408251/10000000 : ℚ)
  | 10 => (2231077/10000000 : ℚ)
  | 11 => (2080211/10000000 : ℚ)
  | 12 => (1956982/10000000 : ℚ)
  | _ => 1

/-- **The Cap Theorem.** For `2 ≤ r ≤ 12`: among any `r` ways of `n`, two lie on a row whose product `p`
satisfies `p⁹ ≤ C_r⁹ n⁴`. -/
theorem cap_theorem (r : ℕ) (h2 : 2 ≤ r) (h12 : r ≤ 12) (n : ℤ) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : r ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧ ∃ p : ℕ,
      (p = rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ∨ p = rowProd (w1.1 - w2.1) (w1.2 - w2.2) ∨
        p = rowProd (w1.1 - w2.2) (w1.2 - w2.1)) ∧
      (p : ℚ) ^ 9 ≤ capConst r ^ 9 * (n : ℚ) ^ 4 := by
  interval_cases r
  · obtain ⟨w1, h1, w2, h2', hlt, p, hp, hb⟩ := pair_cap_exact n W hW hcard
    refine ⟨w1, h1, w2, h2', hlt, p, hp, ?_⟩
    have hn4 : (0 : ℚ) ≤ (n : ℚ) ^ 4 := by positivity
    have hc : (4 / 27 : ℚ) ≤ (8088261/10000000 : ℚ) ^ 9 := by norm_num
    have h3 := mul_le_mul_of_nonneg_right hc hn4
    show (p : ℚ) ^ 9 ≤ (8088261/10000000 : ℚ) ^ 9 * (n : ℚ) ^ 4
    linarith
  · exact cap_r3 n W hW hcard
  · exact cap_r4 n W hW hcard
  · exact cap_r5 n W hW hcard
  · exact cap_r6 n W hW hcard
  · exact cap_r7 n W hW hcard
  · exact cap_r8 n W hW hcard
  · exact cap_r9 n W hW hcard
  · exact cap_r10 n W hW hcard
  · exact cap_r11 n W hW hcard
  · exact cap_r12 n W hW hcard

end Cab
