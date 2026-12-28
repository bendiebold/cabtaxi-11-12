import CabLean.Eis

/-!
Proposition R: the complete solution of one row.

Four integers `Y0, Y1, Y2, Y3` with `Y0³ + Y1³ + Y2³ + Y3³ = 0` lie on the row `(A, B)` (coprime, `0 < A < B`)
when `Y0 + Y1 = A h` and `Y2 + Y3 = −B h` for an integer `h ≠ 0`.  With `α = Y1 + (Y1 − Y0) ω` and
`β = Y3 + (Y3 − Y2) ω` this says `Tr α = A h`, `Tr β = −B h`, `A N(α) = B N(β)`.

`propR`            : every such quadruple is `α = j b c0 e`, `β = j ε a c0 ē` with `N(a) = A`, `N(b) = B`,
                     `ε = ±1`, `e` primitive, `c0 = L / H`, `L = θ · conj (B b e + ε A a ē)`, `H` the content of `L`;
                     and this holds for every choice of `a`, `b` inside their classes up to units.
`RowParam.sound`   : conversely every such choice of parameters gives a quadruple on the row.
`RowParam.H_dvd`   : `H ∣ 3 (B³ − A³)`.
`RowParam.ellipse` : `H (Y0 − Y1) = −j Qu(e)`, `Qu(e) = 2B² N(e) + A ε Tr(ā b e²) > 0`.
`RowParam.second`  : `H² N(c0) + 3 (B³ − A³) N(e) = 3 B Qu(e)`.
`RowParam.bound_e`, `RowParam.bound_c0` : the two search regions the scanner walks.
-/
set_option linter.style.longLine false

namespace Cab

open Eis

/-- The Eisenstein integer attached to an ordered pair: `Y1 + (Y1 − Y0) ω`. -/
def pairE (Y0 Y1 : ℤ) : Eis := ⟨Y1, Y1 - Y0⟩

theorem tr_pairE (Y0 Y1 : ℤ) : tr (pairE Y0 Y1) = Y0 + Y1 := by
  simp only [pairE, tr]; ring

theorem Eis.norm_pairE (Y0 Y1 : ℤ) : Eis.norm (pairE Y0 Y1) = Y0 ^ 2 - Y0 * Y1 + Y1 ^ 2 := by
  simp only [pairE, Eis.norm]; ring

theorem cube_pairE (Y0 Y1 : ℤ) :
    Y0 ^ 3 + Y1 ^ 3 = tr (pairE Y0 Y1) * Eis.norm (pairE Y0 Y1) := by
  rw [tr_pairE, Eis.norm_pairE]; ring

theorem im_pairE (Y0 Y1 : ℤ) : (pairE Y0 Y1).im = Y1 - Y0 := rfl

/-! ### Step 1: divide out the gcd -/

theorem exists_coprime_split (α β : Eis) (hα : α ≠ 0) :
    ∃ γ α' β' : Eis, γ ≠ 0 ∧ α = γ * α' ∧ β = γ * β' ∧ IsCoprime α' β' := by
  have hγ : EuclideanDomain.gcd α β ≠ 0 := by
    intro h
    exact hα (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  obtain ⟨α', hα'⟩ := EuclideanDomain.gcd_dvd_left α β
  obtain ⟨β', hβ'⟩ := EuclideanDomain.gcd_dvd_right α β
  obtain ⟨x, y, hxy⟩ : ∃ x y : Eis, EuclideanDomain.gcd α β = α * x + β * y :=
    ⟨_, _, EuclideanDomain.gcd_eq_gcd_ab α β⟩
  generalize EuclideanDomain.gcd α β = γ at *
  refine ⟨γ, α', β', hγ, hα', hβ', x, y, ?_⟩
  have h1 : γ * (x * α' + y * β') = γ * 1 := by
    rw [mul_one]
    calc γ * (x * α' + y * β') = (γ * α') * x + (γ * β') * y := by ring
      _ = α * x + β * y := by rw [← hα', ← hβ']
      _ = γ := hxy.symm
  exact mul_left_cancel₀ hγ h1

/-! ### Step 2: the element `e` -/

theorem exists_e (α' β' : Eis) (hcop : IsCoprime α' β') (A B k : ℤ) (hk : 0 < k)
    (hα : Eis.norm α' = B * k) (hβ : Eis.norm β' = A * k) :
    ∃ e b' a' : Eis, α' = b' * e ∧ β' = a' * conj e ∧ Eis.norm e = k ∧ Primitive e := by
  have hcop' : IsCoprime (conj α') (conj β') := by
    simpa using hcop.map conjHom
  have hkβ : (k : Eis) ∣ β' * conj β' := by
    rw [Eis.mul_conj, hβ]
    exact ⟨(A : Eis), by push_cast; ring⟩
  -- a common divisor of α', its conjugate and k is a unit
  have K2 : ∀ d : Eis, d ∣ α' → d ∣ conj α' → d ∣ (k : Eis) → IsUnit d := by
    intro d h1 h2 h3
    have hdβ : IsCoprime d β' := hcop.of_isCoprime_of_dvd_left h1
    have h4 : d ∣ conj β' := hdβ.dvd_of_dvd_mul_left (h3.trans hkβ)
    exact hcop'.isUnit_of_dvd' h2 h4
  obtain ⟨x, y, hxy⟩ :
      ∃ x y : Eis, EuclideanDomain.gcd α' (k : Eis) = α' * x + (k : Eis) * y :=
    ⟨_, _, EuclideanDomain.gcd_eq_gcd_ab α' (k : Eis)⟩
  have he1 : EuclideanDomain.gcd α' (k : Eis) ∣ α' := EuclideanDomain.gcd_dvd_left _ _
  have he2 : EuclideanDomain.gcd α' (k : Eis) ∣ (k : Eis) := EuclideanDomain.gcd_dvd_right _ _
  generalize EuclideanDomain.gcd α' (k : Eis) = e at *
  have hce1 : conj e ∣ conj α' := conj_dvd he1
  have hce2 : conj e ∣ (k : Eis) := by simpa using conj_dvd he2
  -- e and its conjugate are coprime
  have hee : IsCoprime e (conj e) := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    have g1 := EuclideanDomain.gcd_dvd_left e (conj e)
    have g2 := EuclideanDomain.gcd_dvd_right e (conj e)
    exact K2 _ (g1.trans he1) (g2.trans hce1) (g1.trans he2)
  -- N(e) divides k
  have hN1 : Eis.norm e ∣ k := by
    have h : e * conj e ∣ (k : Eis) := hee.mul_dvd he2 hce2
    rw [Eis.mul_conj] at h
    exact intCast_dvd_intCast.mp h
  -- k divides N(e)
  have hN2 : k ∣ Eis.norm e := by
    have hαn : α' * conj α' = (B : Eis) * (k : Eis) := by
      rw [Eis.mul_conj, hα]; push_cast; ring
    have h : (Eis.norm e : Eis) = (k : Eis) * ((B : Eis) * (x * conj x) + α' * x * conj y
        + y * conj α' * conj x + (k : Eis) * y * conj y) := by
      rw [← Eis.mul_conj e, hxy]
      simp only [conj_add, conj_mul, conj_intCast]
      linear_combination (x * conj x) * hαn
    exact intCast_dvd_intCast.mp ⟨_, h⟩
  have hNe : Eis.norm e = k := Int.dvd_antisymm (Eis.norm_nonneg e) hk.le hN1 hN2
  -- conj e divides β'
  have hceβ : conj e ∣ β' := by
    have hc : IsCoprime (conj e) (conj β') := hcop'.of_isCoprime_of_dvd_left hce1
    exact hc.dvd_of_dvd_mul_right (hce2.trans hkβ)
  -- e is primitive
  have hprim : Primitive e := by
    have hge : ((Int.gcd e.re e.im : ℤ) : Eis) ∣ e :=
      intCast_dvd_iff.mpr ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩
    have h2 : ((Int.gcd e.re e.im : ℤ) : Eis) ∣ conj α' := by
      have h := conj_dvd (hge.trans he1)
      rwa [conj_intCast] at h
    have hu := K2 _ (hge.trans he1) h2 (hge.trans he2)
    rw [Eis.isUnit_iff, Eis.norm_intCast] at hu
    have h1 : (Int.gcd e.re e.im : ℤ) = 1 :=
      (pow_eq_one_iff_of_nonneg (Int.natCast_nonneg _) two_ne_zero).mp hu
    unfold Primitive
    exact_mod_cast h1
  obtain ⟨b', hb'⟩ := he1
  obtain ⟨a', ha'⟩ := hceβ
  exact ⟨e, b', a', by rw [hb', mul_comm], by rw [ha', mul_comm], hNe, hprim⟩

/-! ### Step 3: units -/

/-- Every unit is `±w` with `w` a cube root of unity: `w w̄ = 1` and `w̄² = w`. -/
theorem unit_decomp {u : Eis} (h : IsUnit u) :
    ∃ (ε : ℤ) (w : Eis), (ε = 1 ∨ ε = -1) ∧ u = (ε : Eis) * w ∧ w * conj w = 1
      ∧ conj w * conj w = w := by
  rcases unit_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 1, Or.inl rfl, by decide, by decide, by decide⟩
  · exact ⟨-1, 1, Or.inr rfl, by decide, by decide, by decide⟩
  · exact ⟨1, ω, Or.inl rfl, by decide, by decide, by decide⟩
  · exact ⟨-1, ω, Or.inr rfl, by decide, by decide, by decide⟩
  · exact ⟨1, ω * ω, Or.inl rfl, by decide, by decide, by decide⟩
  · exact ⟨-1, ω * ω, Or.inr rfl, by decide, by decide, by decide⟩

/-! ### Step 4: a multiple of a primitive element -/

theorem eq_intCast_mul_of_primitive {N M : ℤ} (hN : N ≠ 0) {c c0 : Eis}
    (h : (N : Eis) * c = (M : Eis) * c0) (hc0 : Primitive c0) : ∃ j : ℤ, c = (j : Eis) * c0 := by
  obtain ⟨u, v, huv⟩ := hc0.bezout
  have hre : N * c.re = M * c0.re := by
    have h' := congrArg Eis.re h
    rwa [intCast_mul_re, intCast_mul_re] at h'
  have him : N * c.im = M * c0.im := by
    have h' := congrArg Eis.im h
    rwa [intCast_mul_im, intCast_mul_im] at h'
  have hM : N * (u * c.re + v * c.im) = M := by
    linear_combination u * hre + v * him + M * huv
  refine ⟨u * c.re + v * c.im, ?_⟩
  ext
  · rw [intCast_mul_re]
    apply mul_left_cancel₀ hN
    linear_combination hre - c0.re * hM
  · rw [intCast_mul_im]
    apply mul_left_cancel₀ hN
    linear_combination him - c0.im * hM


/-! ### The parameters of a row solution -/

/-- `P = B b e + ε A a ē`. -/
def Pel (A B ε : ℤ) (a b e : Eis) : Eis :=
  (B : Eis) * b * e + (ε : Eis) * (A : Eis) * a * conj e

/-- Parameters of Proposition R that produce the quadruple `(Y0, Y1, Y2, Y3)` on the row `(A, B)`:
`α = j b c0 e`, `β = j ε a c0 ē`, `H c0 = θ · conj P`, with `e` and `c0` primitive. -/
structure RowParam (A B Y0 Y1 Y2 Y3 : ℤ) (a b : Eis) (ε : ℤ) (e : Eis) (j H : ℤ) (c0 : Eis) :
    Prop where
  eps : ε = 1 ∨ ε = -1
  prim : Primitive e
  jne : j ≠ 0
  Hpos : 0 < H
  c0prim : Primitive c0
  L_eq : θ * conj (Pel A B ε a b e) = (H : Eis) * c0
  alpha : pairE Y0 Y1 = (j : Eis) * (b * c0 * e)
  beta : pairE Y2 Y3 = (j : Eis) * (ε : Eis) * (a * c0 * conj e)

theorem eps_sq {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ε ^ 2 = 1 := by
  rcases hε with h | h <;> rw [h] <;> norm_num

theorem Pel_ne_zero {A B ε : ℤ} (hA : 0 < A) (hAB : A < B) (hε : ε = 1 ∨ ε = -1) {a b e : Eis}
    (ha : Eis.norm a = A) (hb : Eis.norm b = B) (he : e ≠ 0) : Pel A B ε a b e ≠ 0 := by
  intro h
  have h1 : (B : Eis) * b * e = -((ε : Eis) * (A : Eis) * a * conj e) := by
    unfold Pel at h
    exact eq_neg_of_add_eq_zero_left h
  have h2 := congrArg Eis.norm h1
  simp only [Eis.norm_mul, Eis.norm_neg, Eis.norm_intCast, Eis.norm_conj, ha, hb] at h2
  have hε2 := eps_sq hε
  have hNe : 0 < Eis.norm e := Eis.norm_pos.mpr he
  have h3 : (B ^ 3 - A ^ 3) * Eis.norm e = 0 := by
    rw [hε2] at h2
    linear_combination h2
  have h4 : A ^ 3 < B ^ 3 := pow_lt_pow_left₀ hAB hA.le (by norm_num)
  rcases mul_eq_zero.mp h3 with h5 | h5
  · linarith
  · exact absurd h5 hNe.ne'

/-- The trace conditions force `c = j c0`. -/
theorem propR_core {A B : ℤ} (hA : 0 < A) (hAB : A < B) {α β : Eis} {h : ℤ} (hh : h ≠ 0)
    (htα : tr α = A * h) (htβ : tr β = -(B * h))
    {a b e c : Eis} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (ha : Eis.norm a = A) (hb : Eis.norm b = B)
    (he : Primitive e) (hα : α = c * b * e) (hβ : β = (ε : Eis) * c * a * conj e) :
    ∃ (j H : ℤ) (c0 : Eis), j ≠ 0 ∧ 0 < H ∧ Primitive c0 ∧
      θ * conj (Pel A B ε a b e) = (H : Eis) * c0 ∧ c = (j : Eis) * c0 := by
  have hP : Pel A B ε a b e ≠ 0 := Pel_ne_zero hA hAB hε ha hb he.ne_zero
  have hL : θ * conj (Pel A B ε a b e) ≠ 0 := by
    apply mul_ne_zero θ_ne_zero
    intro h0
    apply hP
    have h1 := congrArg conj h0
    simpa using h1
  obtain ⟨H, c0, hH, hLeq, hc0⟩ := exists_content hL
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, tr_zero] at htα
    exact mul_ne_zero hA.ne' hh htα.symm
  have hc : c ≠ 0 := by
    intro h0
    apply hα0
    rw [hα, h0]; simp
  have hcP : c * Pel A B ε a b e = (B : Eis) * α + (A : Eis) * β := by
    rw [hα, hβ]; unfold Pel; ring
  have htr : tr (c * Pel A B ε a b e) = 0 := by
    rw [hcP, tr_add, tr_intCast_mul, tr_intCast_mul, htα, htβ]; ring
  have hθ := eq_mul_θ_of_tr_eq_zero htr
  have hkey : ((Eis.norm (Pel A B ε a b e) : ℤ) : Eis) * c
      = (((c * Pel A B ε a b e).re * H : ℤ) : Eis) * c0 := by
    rw [← Eis.mul_conj]
    calc Pel A B ε a b e * conj (Pel A B ε a b e) * c
        = (c * Pel A B ε a b e) * conj (Pel A B ε a b e) := by ring
      _ = (((c * Pel A B ε a b e).re : ℤ) : Eis) * θ * conj (Pel A B ε a b e) := by
          conv_lhs => rw [hθ]
      _ = (((c * Pel A B ε a b e).re : ℤ) : Eis) * (θ * conj (Pel A B ε a b e)) := by ring
      _ = (((c * Pel A B ε a b e).re : ℤ) : Eis) * ((H : Eis) * c0) := by rw [hLeq]
      _ = (((c * Pel A B ε a b e).re * H : ℤ) : Eis) * c0 := by push_cast; ring
  obtain ⟨j, hj⟩ := eq_intCast_mul_of_primitive (Eis.norm_pos.mpr hP).ne' hkey hc0
  refine ⟨j, H, c0, ?_, hH, hc0, hLeq, hj⟩
  intro h0
  apply hc
  rw [hj, h0]; simp

/-- **Proposition R (every solution has parameters).** -/
theorem propR {A B : ℤ} (hA : 0 < A) (hAB : A < B) (hcop : IsCoprime A B)
    {Y0 Y1 Y2 Y3 h : ℤ} (hh : h ≠ 0) (h01 : Y0 + Y1 = A * h) (h23 : Y2 + Y3 = -(B * h))
    (hcube : Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 = 0) :
    ∃ a' b' : Eis, Eis.norm a' = A ∧ Eis.norm b' = B ∧
      ∀ a b : Eis, Associated a a' → Associated b b' →
        ∃ (ε : ℤ) (e : Eis) (j H : ℤ) (c0 : Eis), RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0 := by
  have hB : 0 < B := hA.trans hAB
  have htα : tr (pairE Y0 Y1) = A * h := by rw [tr_pairE, h01]
  have htβ : tr (pairE Y2 Y3) = -(B * h) := by rw [tr_pairE, h23]
  have hα0 : pairE Y0 Y1 ≠ 0 := by
    intro h0
    rw [h0, tr_zero] at htα
    exact mul_ne_zero hA.ne' hh htα.symm
  -- A N(α) = B N(β)
  have hnorm : A * Eis.norm (pairE Y0 Y1) = B * Eis.norm (pairE Y2 Y3) := by
    have h1 : (Y0 ^ 3 + Y1 ^ 3) + (Y2 ^ 3 + Y3 ^ 3) = 0 := by linarith
    rw [cube_pairE Y0 Y1, cube_pairE Y2 Y3, htα, htβ] at h1
    have h2 : h * (A * Eis.norm (pairE Y0 Y1) - B * Eis.norm (pairE Y2 Y3)) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hh
    · linarith
  obtain ⟨γ, α', β', hγ, hα', hβ', hcop'⟩ :=
    exists_coprime_split (pairE Y0 Y1) (pairE Y2 Y3) hα0
  have hNγ : 0 < Eis.norm γ := Eis.norm_pos.mpr hγ
  have hnorm' : A * Eis.norm α' = B * Eis.norm β' := by
    rw [hα', hβ', Eis.norm_mul, Eis.norm_mul] at hnorm
    have h2 : Eis.norm γ * (A * Eis.norm α' - B * Eis.norm β') = 0 := by
      linear_combination hnorm
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hNγ.ne'
    · linarith
  have hα'0 : α' ≠ 0 := by
    intro h0
    apply hα0
    rw [hα', h0]; simp
  obtain ⟨k, hk⟩ : B ∣ Eis.norm α' := hcop.symm.dvd_of_dvd_mul_left ⟨Eis.norm β', hnorm'⟩
  have hβk : Eis.norm β' = A * k := by
    have h2 : B * (Eis.norm β' - A * k) = 0 := by
      rw [hk] at hnorm'
      linear_combination -hnorm'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hB.ne'
    · linarith
  have hk0 : 0 < k := by
    have h1 : 0 < Eis.norm α' := Eis.norm_pos.mpr hα'0
    rw [hk] at h1
    exact (mul_pos_iff_of_pos_left hB).mp h1
  obtain ⟨e, b', a', hαe, hβe, hNe, hprim⟩ := exists_e α' β' hcop' A B k hk0 hk hβk
  have hNb : Eis.norm b' = B := by
    have h1 : Eis.norm b' * k = B * k := by rw [← hk, hαe, Eis.norm_mul, hNe]
    exact mul_right_cancel₀ hk0.ne' h1
  have hNa : Eis.norm a' = A := by
    have h1 : Eis.norm a' * k = A * k := by rw [← hβk, hβe, Eis.norm_mul, Eis.norm_conj, hNe]
    exact mul_right_cancel₀ hk0.ne' h1
  refine ⟨a', b', hNa, hNb, ?_⟩
  intro a b haa hbb
  obtain ⟨u, hu⟩ := haa
  obtain ⟨v, hv⟩ := hbb
  obtain ⟨ε, w, hε, hrw, hw1, hw2⟩ := unit_decomp (u * v⁻¹).isUnit
  have huv : (v : Eis) * ((ε : Eis) * w) = (u : Eis) := by
    rw [← hrw, Units.val_mul, mul_comm (u : Eis), ← mul_assoc, Units.mul_inv, one_mul]
  have hwu : IsUnit w := IsUnit.of_mul_eq_one (conj w) hw1
  have ha : Eis.norm a = A := by
    rw [← hNa, ← hu, Eis.norm_mul, Eis.isUnit_iff.mp u.isUnit, mul_one]
  have hb : Eis.norm b = B := by
    rw [← hNb, ← hv, Eis.norm_mul, Eis.isUnit_iff.mp v.isUnit, mul_one]
  have he2 : Primitive (w * e) := hprim.unit_mul hwu
  have hα2 : pairE Y0 Y1 = (γ * (v : Eis) * conj w) * b * (w * e) := by
    rw [hα', hαe, ← hv]
    linear_combination (-(γ * b * (v : Eis) * e)) * hw1
  have hβ2 : pairE Y2 Y3 = (ε : Eis) * (γ * (v : Eis) * conj w) * a * conj (w * e) := by
    rw [hβ', hβe, ← hu, ← huv, conj_mul]
    linear_combination (-(γ * a * (v : Eis) * (ε : Eis) * conj e)) * hw2
  obtain ⟨j, H, c0, hj, hH, hc0, hLeq, hcj⟩ :=
    propR_core hA hAB hh htα htβ hε ha hb he2 hα2 hβ2
  refine ⟨ε, w * e, j, H, c0, ⟨hε, he2, hj, hH, hc0, hLeq, ?_, ?_⟩⟩
  · rw [hα2, hcj]; ring
  · rw [hβ2, hcj]; ring

/-! ### What the parameters satisfy -/

section consequences

variable {A B Y0 Y1 Y2 Y3 : ℤ} {a b : Eis} {ε : ℤ} {e : Eis} {j H : ℤ} {c0 : Eis}

/-- `H` divides `3 (B³ − A³)`. -/
theorem RowParam.H_dvd (hp : RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0)
    (ha : Eis.norm a = A) (hb : Eis.norm b = B) : H ∣ 3 * (B ^ 3 - A ^ 3) := by
  obtain ⟨u, v, huv⟩ := hp.prim.bezout
  have hre := congrArg Eis.re hp.L_eq
  have him := congrArg Eis.im hp.L_eq
  rw [intCast_mul_re] at hre
  rw [intCast_mul_im] at him
  have hε2 := eps_sq hp.eps
  simp only [Pel, re_mul, im_mul, re_add, im_add, re_conj, im_conj, re_intCast, im_intCast,
    re_θ, im_θ] at hre him
  unfold Eis.norm at ha hb
  have h1 : ((A * a.re * ε + A * a.im * ε + B * b.re + B * b.im) * (-A * a.re * ε + 2 * A * a.im * ε - B * b.re - B * b.im) - (-2 * A * a.re * ε + A * a.im * ε + B * b.re - 2 * B * b.im) * (2 * A * a.re * ε - A * a.im * ε + 2 * B * b.re - B * b.im)) * e.re = H * ((-A * a.re * ε + 2 * A * a.im * ε - B * b.re - B * b.im) * c0.re - (-2 * A * a.re * ε + A * a.im * ε + B * b.re - 2 * B * b.im) * c0.im) := by
    linear_combination (-A * a.re * ε + 2 * A * a.im * ε - B * b.re - B * b.im) * hre - (-2 * A * a.re * ε + A * a.im * ε + B * b.re - 2 * B * b.im) * him
  have h2 : ((A * a.re * ε + A * a.im * ε + B * b.re + B * b.im) * (-A * a.re * ε + 2 * A * a.im * ε - B * b.re - B * b.im) - (-2 * A * a.re * ε + A * a.im * ε + B * b.re - 2 * B * b.im) * (2 * A * a.re * ε - A * a.im * ε + 2 * B * b.re - B * b.im)) * e.im = H * ((A * a.re * ε + A * a.im * ε + B * b.re + B * b.im) * c0.im - (2 * A * a.re * ε - A * a.im * ε + 2 * B * b.re - B * b.im) * c0.re) := by
    linear_combination (A * a.re * ε + A * a.im * ε + B * b.re + B * b.im) * him - (2 * A * a.re * ε - A * a.im * ε + 2 * B * b.re - B * b.im) * hre
  have h3 : ((A * a.re * ε + A * a.im * ε + B * b.re + B * b.im) * (-A * a.re * ε + 2 * A * a.im * ε - B * b.re - B * b.im) - (-2 * A * a.re * ε + A * a.im * ε + B * b.re - 2 * B * b.im) * (2 * A * a.re * ε - A * a.im * ε + 2 * B * b.re - B * b.im)) = 3 * A ^ 3 - 3 * B ^ 3 := by
    linear_combination (3 * A ^ 2 * ε ^ 2) * ha - (3 * B ^ 2) * hb + (3 * A ^ 3) * hε2
  refine ⟨-(u * ((-A * a.re * ε + 2 * A * a.im * ε - B * b.re - B * b.im) * c0.re - (-2 * A * a.re * ε + A * a.im * ε + B * b.re - 2 * B * b.im) * c0.im) + v * ((A * a.re * ε + A * a.im * ε + B * b.re + B * b.im) * c0.im - (2 * A * a.re * ε - A * a.im * ε + 2 * B * b.re - B * b.im) * c0.re)), ?_⟩
  linear_combination h3 - u * h1 - v * h2 + ((A * a.re * ε + A * a.im * ε + B * b.re + B * b.im) * (-A * a.re * ε + 2 * A * a.im * ε - B * b.re - B * b.im) - (-2 * A * a.re * ε + A * a.im * ε + B * b.re - 2 * B * b.im) * (2 * A * a.re * ε - A * a.im * ε + 2 * B * b.re - B * b.im)) * huv

/-- The quadratic form of the search ellipse: `2 B² N(e) + A ε Tr(ā b e²)`. -/
def Qu (A B ε : ℤ) (a b e : Eis) : ℤ :=
  2 * B ^ 2 * Eis.norm e + A * (ε * tr (conj a * b * e * e))

theorem RowParam.H_mul (hp : RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0) :
    (H : Eis) * (b * c0 * e) = θ * (((B * Eis.norm b * Eis.norm e : ℤ) : Eis)
      + ((ε * A : ℤ) : Eis) * (conj a * b * e * e)) := by
  calc (H : Eis) * (b * c0 * e) = b * e * ((H : Eis) * c0) := by ring
    _ = b * e * (θ * conj (Pel A B ε a b e)) := by rw [hp.L_eq]
    _ = θ * ((B : Eis) * (b * conj b) * (e * conj e)
          + (ε : Eis) * (A : Eis) * (conj a * b * e * e)) := by
        unfold Pel
        simp only [conj_add, conj_mul, conj_intCast, conj_conj]
        ring
    _ = _ := by rw [Eis.mul_conj, Eis.mul_conj]; push_cast; ring

/-- `H (Y0 − Y1) = −j Qu(e)`. -/
theorem RowParam.ellipse (hp : RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0)
    (hb : Eis.norm b = B) : H * (Y0 - Y1) = -(j * Qu A B ε a b e) := by
  have h1 := congrArg Eis.im hp.H_mul
  rw [intCast_mul_im, im_θ_mul, tr_add, tr_intCast, tr_intCast_mul, hb] at h1
  have h2 := congrArg Eis.im hp.alpha
  rw [im_pairE, intCast_mul_im] at h2
  unfold Qu
  linear_combination (-H) * h2 - j * h1

theorem norm_Pel (hε2 : ε ^ 2 = 1) (ha : Eis.norm a = A) (hb : Eis.norm b = B) :
    Eis.norm (Pel A B ε a b e)
      = (A ^ 3 + B ^ 3) * Eis.norm e + A * B * (ε * tr (conj a * b * e * e)) := by
  unfold Eis.norm at ha hb ⊢
  unfold Pel tr
  simp only [re_mul, im_mul, re_add, im_add, re_conj, im_conj, re_intCast, im_intCast]
  linear_combination (B ^ 2 * (e.re ^ 2 - e.re * e.im + e.im ^ 2)) * hb
    + (A ^ 2 * ε ^ 2 * (e.re ^ 2 - e.re * e.im + e.im ^ 2)) * ha
    + (A ^ 3 * (e.re ^ 2 - e.re * e.im + e.im ^ 2)) * hε2

/-- `H² N(c0) + 3 (B³ − A³) N(e) = 3 B Qu(e)`. -/
theorem RowParam.second (hp : RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0)
    (ha : Eis.norm a = A) (hb : Eis.norm b = B) :
    H ^ 2 * Eis.norm c0 + 3 * (B ^ 3 - A ^ 3) * Eis.norm e = 3 * B * Qu A B ε a b e := by
  have h1 := congrArg Eis.norm hp.L_eq
  rw [Eis.norm_mul, Eis.norm_mul, Eis.norm_conj, norm_θ, Eis.norm_intCast,
    norm_Pel (eps_sq hp.eps) ha hb] at h1
  unfold Qu
  linear_combination -h1

/-- The form `Qu` is positive on nonzero `e` (because `A < B`). -/
theorem Qu_pos (hA : 0 < A) (hAB : A < B) (hε : ε = 1 ∨ ε = -1)
    (ha : Eis.norm a = A) (hb : Eis.norm b = B) (he : e ≠ 0) : 0 < Qu A B ε a b e := by
  have hB : 0 < B := hA.trans hAB
  have hNe : 0 < Eis.norm e := Eis.norm_pos.mpr he
  have hε2 := eps_sq hε
  have hT2 : (ε * tr (conj a * b * e * e)) ^ 2 ≤ 4 * (A * B * Eis.norm e ^ 2) := by
    have h := tr_sq_le (conj a * b * e * e)
    rw [Eis.norm_mul, Eis.norm_mul, Eis.norm_mul, Eis.norm_conj, ha, hb] at h
    rw [mul_pow, hε2, one_mul]
    nlinarith [h]
  unfold Qu
  by_contra hneg
  have hneg := not_lt.mp hneg
  have h1 : 0 < 2 * B ^ 2 * Eis.norm e := by positivity
  have h2 : (2 * B ^ 2 * Eis.norm e) ^ 2 ≤ (A * (ε * tr (conj a * b * e * e))) ^ 2 := by
    nlinarith [mul_self_le_mul_self h1.le
      (by linarith : 2 * B ^ 2 * Eis.norm e ≤ -(A * (ε * tr (conj a * b * e * e))))]
  have h3 : A ^ 3 < B ^ 3 := pow_lt_pow_left₀ hAB hA.le (by norm_num)
  have h4 : (A * (ε * tr (conj a * b * e * e))) ^ 2 ≤ 4 * A ^ 3 * B * Eis.norm e ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hT2 (sq_nonneg A)]
  have h5 : 0 < B * Eis.norm e ^ 2 := by positivity
  nlinarith [mul_pos h5 (sub_pos.mpr h3)]

/-- The region for `e`: if `|Y0|, |Y1| ≤ C` then `Qu(e) ≤ 2 C H`. -/
theorem RowParam.bound_e (hp : RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0) (hb : Eis.norm b = B)
    (hQ : 0 < Qu A B ε a b e) {C : ℤ} (h0 : |Y0| ≤ C) (h1 : |Y1| ≤ C) :
    Qu A B ε a b e ≤ 2 * C * H := by
  have hell := hp.ellipse hb
  have hj : 1 ≤ |j| := Int.one_le_abs hp.jne
  have hH := hp.Hpos
  have habs : H * |Y0 - Y1| = |j| * Qu A B ε a b e := by
    have h2 := congrArg abs hell
    rwa [abs_neg, abs_mul, abs_mul, abs_of_pos hQ, abs_of_pos hH] at h2
  have hd : |Y0 - Y1| ≤ 2 * C := by
    calc |Y0 - Y1| ≤ |Y0| + |Y1| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hd hH.le, mul_le_mul_of_nonneg_right hj hQ.le]

/-- The region for `c0`: with `3 (B³ − A³) = H D'`,
`D'² N(e) + 3 (B³ − A³) N(c0) ≤ 6 B C D'`. -/
theorem RowParam.bound_c0 (hp : RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0) (hB : 0 < B)
    (ha : Eis.norm a = A) (hb : Eis.norm b = B) (hQ : 0 < Qu A B ε a b e) {C D' : ℤ}
    (h0 : |Y0| ≤ C) (h1 : |Y1| ≤ C) (hD : 3 * (B ^ 3 - A ^ 3) = H * D') (hD' : 0 ≤ D') :
    D' ^ 2 * Eis.norm e + 3 * (B ^ 3 - A ^ 3) * Eis.norm c0 ≤ 6 * B * C * D' := by
  have hq := hp.bound_e hb hQ h0 h1
  have hs := hp.second ha hb
  have hH := hp.Hpos
  have e1 : H * (D' ^ 2 * Eis.norm e + 3 * (B ^ 3 - A ^ 3) * Eis.norm c0)
      = 3 * B * Qu A B ε a b e * D' := by
    linear_combination D' * hs + (H * Eis.norm c0 - D' * Eis.norm e) * hD
  have e2 : 3 * B * Qu A B ε a b e * D' ≤ H * (6 * B * C * D') := by
    have h3 : 0 ≤ 3 * B * D' := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq h3]
  rw [← e1] at e2
  exact le_of_mul_le_mul_left e2 hH

/-- **Proposition R (every choice of parameters is a solution).** -/
theorem RowParam.sound (hp : RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0) (hA : 0 < A)
    (hcop : IsCoprime A B) (ha : Eis.norm a = A) (hb : Eis.norm b = B) :
    Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 = 0 ∧ ∃ h : ℤ, Y0 + Y1 = A * h ∧ Y2 + Y3 = -(B * h) := by
  have hε2 := eps_sq hp.eps
  have hNα : Eis.norm (pairE Y0 Y1) = j ^ 2 * (B * Eis.norm c0 * Eis.norm e) := by
    rw [hp.alpha, Eis.norm_mul, Eis.norm_intCast, Eis.norm_mul, Eis.norm_mul, hb]
  have hNβ : Eis.norm (pairE Y2 Y3) = j ^ 2 * (A * Eis.norm c0 * Eis.norm e) := by
    rw [hp.beta, Eis.norm_mul, Eis.norm_mul, Eis.norm_intCast, Eis.norm_intCast, Eis.norm_mul,
      Eis.norm_mul, Eis.norm_conj, ha, hε2, mul_one]
  -- B Tr α + A Tr β = 0
  have hsum : (B : Eis) * pairE Y0 Y1 + (A : Eis) * pairE Y2 Y3
      = (j : Eis) * (c0 * Pel A B ε a b e) := by
    rw [hp.alpha, hp.beta]; unfold Pel; ring
  have hH0 : (H : Eis) * (c0 * Pel A B ε a b e)
      = ((Eis.norm (Pel A B ε a b e) : ℤ) : Eis) * θ := by
    rw [← Eis.mul_conj]
    calc (H : Eis) * (c0 * Pel A B ε a b e) = ((H : Eis) * c0) * Pel A B ε a b e := by ring
      _ = θ * conj (Pel A B ε a b e) * Pel A B ε a b e := by rw [hp.L_eq]
      _ = _ := by ring
  have htr0 : tr (c0 * Pel A B ε a b e) = 0 := by
    have h1 := congrArg tr hH0
    rw [tr_intCast_mul, tr_intCast_mul, tr_θ, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hp.Hpos.ne'
    · exact h2
  have htr : B * tr (pairE Y0 Y1) + A * tr (pairE Y2 Y3) = 0 := by
    have h1 := congrArg tr hsum
    rw [tr_add, tr_intCast_mul, tr_intCast_mul, tr_intCast_mul, htr0, mul_zero] at h1
    exact h1
  obtain ⟨h, hh⟩ : A ∣ tr (pairE Y0 Y1) :=
    hcop.dvd_of_dvd_mul_left ⟨-tr (pairE Y2 Y3), by linear_combination htr⟩
  have hβ : tr (pairE Y2 Y3) = -(B * h) := by
    have h2 : A * (tr (pairE Y2 Y3) + B * h) = 0 := by
      rw [hh] at htr
      linear_combination htr
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hA.ne'
    · linarith
  refine ⟨?_, h, ?_, ?_⟩
  · have e1 : Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 = (Y0 ^ 3 + Y1 ^ 3) + (Y2 ^ 3 + Y3 ^ 3) := by
      ring
    rw [e1, cube_pairE Y0 Y1, cube_pairE Y2 Y3, hNα, hNβ, hh, hβ]
    ring
  · rw [← tr_pairE, hh]
  · rw [← tr_pairE, hβ]

end consequences

/-- The Row Theorem, completeness half, under the name used in the write-up
(`propR`: Proposition R in the project notes). -/
alias row_theorem := propR

/-- The Row Theorem, soundness half. -/
alias row_theorem_sound := RowParam.sound

end Cab
