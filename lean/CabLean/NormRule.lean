import CabLean.RowLink

/-!
The rule behind the table of norms.

The program keeps a row (A, B) only when A and B are both norms x² − xy + y², and it recognises a norm by the
rule "every prime p ≡ 2 (mod 3) divides it to an even power" (mkbitmap.c).

`inert_dvd`        : a prime p ≡ 2 (mod 3) that divides a norm N(z) divides both coordinates of z.
`norm_inert_even`  : hence it divides a nonzero norm to an even power.
`NormMark`         : the rule of the table.
`onRow_marked`     : if a row (A, B) holds any quadruple at all, then A and B pass the rule.
                     So skipping the rows that fail the rule loses nothing.
-/
namespace Cab

open Eis

/-- An inert prime (`p ≡ 2 mod 3`) that divides a norm divides both coordinates. -/
theorem inert_dvd (p : ℕ) [hp : Fact p.Prime] (h2 : p % 3 = 2) (z : Eis)
    (h : (p : ℤ) ∣ Eis.norm z) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  have hz : ((Eis.norm z : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  have hxy : (z.re : ZMod p) ^ 2 - (z.re : ZMod p) * (z.im : ZMod p) + (z.im : ZMod p) ^ 2 = 0 := by
    have e : ((Eis.norm z : ℤ) : ZMod p)
        = (z.re : ZMod p) ^ 2 - (z.re : ZMod p) * (z.im : ZMod p) + (z.im : ZMod p) ^ 2 := by
      unfold Eis.norm; push_cast; ring
    rw [← e]; exact hz
  generalize hxd : (z.re : ZMod p) = x at hxy ⊢
  generalize hyd : (z.im : ZMod p) = y at hxy ⊢
  have hy0 : y = 0 := by
    by_contra hne
    have hw3 : (-x * y⁻¹) ^ 3 = 1 := by
      have e : (-x * y⁻¹) ^ 3 - 1 = -(x + y) * (x ^ 2 - x * y + y ^ 2) * (y⁻¹) ^ 3 := by
        field_simp
        ring
      have e0 : (-x * y⁻¹) ^ 3 - 1 = 0 := by rw [e, hxy]; ring
      exact sub_eq_zero.mp e0
    have hw1 : -x * y⁻¹ ≠ 1 := by
      intro h1
      have hxe : -x = y := by
        have h3 := congrArg (· * y) h1
        simp only [one_mul] at h3
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one] at h3
        exact h3
      have hx : x = -y := by rw [← hxe]; ring
      rw [hx] at hxy
      have h3 : (3 : ZMod p) * y ^ 2 = 0 := by linear_combination hxy
      rcases mul_eq_zero.mp h3 with h30 | hy2
      · have h30' : ((3 : ℤ) : ZMod p) = 0 := by exact_mod_cast h30
        have hd : (p : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp h30'
        have hd' : p ∣ 3 := by exact_mod_cast hd
        have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp hd'
        omega
      · exact hne (pow_eq_zero_iff (two_ne_zero) |>.mp hy2)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord : orderOf (-x * y⁻¹) = 3 := orderOf_eq_prime hw3 hw1
    have hw0 : -x * y⁻¹ ≠ 0 := by
      intro h0
      rw [h0] at hw3
      simp at hw3
    have hdvd := ZMod.orderOf_dvd_card_sub_one hw0
    rw [hord] at hdvd
    have hp2 := hp.out.two_le
    omega
  have hx0 : x = 0 := by
    rw [hy0] at hxy
    have e : x ^ 2 = 0 := by linear_combination hxy
    exact pow_eq_zero_iff (two_ne_zero) |>.mp e
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hxd.trans hx0),
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hyd.trans hy0)⟩

/-- A prime `p ≡ 2 (mod 3)` divides a nonzero norm to an even power. -/
theorem norm_inert_even (p : ℕ) [hp : Fact p.Prime] (h2 : p % 3 = 2) :
    ∀ m : ℕ, ∀ z : Eis, (Eis.norm z).natAbs = m → z ≠ 0 →
      Even (padicValInt p (Eis.norm z)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro z hm hz
    by_cases hd : (p : ℤ) ∣ Eis.norm z
    · obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := inert_dvd p h2 z hd
      have hz' : z = ((p : ℤ) : Eis) * ⟨u, v⟩ := by ext <;> simp [hu, hv]
      have hw : (⟨u, v⟩ : Eis) ≠ 0 := by
        intro h0
        apply hz
        rw [hz', h0]; simp
      have hN : Eis.norm z = (p : ℤ) * (p : ℤ) * Eis.norm ⟨u, v⟩ := by
        rw [hz', Eis.norm_mul, Eis.norm_intCast]; ring
      have hNw : 0 < Eis.norm (⟨u, v⟩ : Eis) := Eis.norm_pos.mpr hw
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.out.two_le
      have hlt : (Eis.norm (⟨u, v⟩ : Eis)).natAbs < m := by
        rw [← hm, hN]
        apply Int.natAbs_lt_natAbs_of_nonneg_of_lt hNw.le
        have h4 : (4 : ℤ) ≤ (p : ℤ) * (p : ℤ) := by nlinarith
        have h5 : 4 * Eis.norm (⟨u, v⟩ : Eis) ≤ (p : ℤ) * (p : ℤ) * Eis.norm (⟨u, v⟩ : Eis) :=
          mul_le_mul_of_nonneg_right h4 hNw.le
        linarith
      have hev := ih _ hlt ⟨u, v⟩ rfl hw
      rw [hN, padicValInt.mul (mul_ne_zero hp0 hp0) hNw.ne', padicValInt.mul hp0 hp0,
        padicValInt.self hp.out.one_lt]
      exact (by decide : Even (1 + 1)).add hev
    · rw [padicValInt.eq_zero_of_not_dvd hd]
      exact Even.zero

/-- The rule of the norm table: every prime `p ≡ 2 (mod 3)` divides `i` to an even power. -/
def NormMark (i : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValInt p i)

/-- Every nonzero norm passes the rule. -/
theorem normMark_of_norm (z : Eis) (hz : z ≠ 0) : NormMark (Eis.norm z) := by
  intro p hp h2
  have : Fact p.Prime := ⟨hp⟩
  exact norm_inert_even p h2 _ z rfl hz

/-- If a row `(A, B)` holds a quadruple, then `A` and `B` both pass the rule of the norm table. -/
theorem onRow_marked {A B Y0 Y1 Y2 Y3 : ℤ} (hA : 0 < A) (hAB : A < B) (hcop : IsCoprime A B)
    (h : OnRow A B Y0 Y1 Y2 Y3) : NormMark A ∧ NormMark B := by
  obtain ⟨a', b', ha, hb, -⟩ := onRow_params hA hAB hcop h
  have ha0 : a' ≠ 0 := by
    intro h0
    rw [h0, Eis.norm_zero] at ha
    omega
  have hb0 : b' ≠ 0 := by
    intro h0
    rw [h0, Eis.norm_zero] at hb
    omega
  exact ⟨ha ▸ normMark_of_norm a' ha0, hb ▸ normMark_of_norm b' hb0⟩

end Cab
