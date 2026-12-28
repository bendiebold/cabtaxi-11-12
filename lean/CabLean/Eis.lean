import Mathlib

/-!
Eisenstein integers `re + im ω` with `ω² = -1 - ω`, built from scratch as a Euclidean domain.

`Eis`                : the ring, with `conj`, `norm` (x² − xy + y²), `tr` (2x − y), `θ = 1 + 2ω` (θ² = −3), `ω`.
`Eis.norm_mod_lt`    : division with remainder, N(x mod y) < N(y).
instance             : `EuclideanDomain Eis`, hence gcds and Bézout.
`Eis.isUnit_iff`     : units are the elements of norm 1; `Eis.unit_cases` lists the six of them.
`Eis.Primitive`      : coprime coordinates (no rational prime divides the element).
-/
namespace Cab

/-- Eisenstein integers `re + im ω`, with `ω² = -1 - ω`. -/
@[ext]
structure Eis where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace Eis

/-- An integer as an Eisenstein integer. -/
def ofInt (n : ℤ) : Eis := ⟨n, 0⟩

instance : Zero Eis := ⟨ofInt 0⟩
instance : One Eis := ⟨ofInt 1⟩
instance : Inhabited Eis := ⟨0⟩
instance : Add Eis := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg Eis := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Mul Eis :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩

@[simp] theorem re_zero : (0 : Eis).re = 0 := rfl
@[simp] theorem im_zero : (0 : Eis).im = 0 := rfl
@[simp] theorem re_one : (1 : Eis).re = 1 := rfl
@[simp] theorem im_one : (1 : Eis).im = 0 := rfl
@[simp] theorem re_add (z w : Eis) : (z + w).re = z.re + w.re := rfl
@[simp] theorem im_add (z w : Eis) : (z + w).im = z.im + w.im := rfl
@[simp] theorem re_neg (z : Eis) : (-z).re = -z.re := rfl
@[simp] theorem im_neg (z : Eis) : (-z).im = -z.im := rfl
@[simp] theorem re_mul (z w : Eis) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem im_mul (z w : Eis) :
    (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl

instance addCommGroup : AddCommGroup Eis := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec Eis ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec Eis ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec Eis ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp [add_comm, add_left_comm]

@[simp] theorem re_sub (z w : Eis) : (z - w).re = z.re - w.re := rfl
@[simp] theorem im_sub (z w : Eis) : (z - w).im = z.im - w.im := rfl

instance addGroupWithOne : AddGroupWithOne Eis :=
  { Eis.addCommGroup with
    natCast := fun n => ofInt n
    intCast := ofInt }

instance commRing : CommRing Eis := by
  refine
  { Eis.addGroupWithOne with
    npow := @npowRec Eis ⟨1⟩ ⟨(· * ·)⟩,
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

@[simp] theorem re_intCast (n : ℤ) : (n : Eis).re = n := rfl
@[simp] theorem im_intCast (n : ℤ) : (n : Eis).im = 0 := rfl
@[simp] theorem re_natCast (n : ℕ) : (n : Eis).re = n := rfl
@[simp] theorem im_natCast (n : ℕ) : (n : Eis).im = 0 := rfl
@[simp] theorem re_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Eis).re = ofNat(n) := rfl
@[simp] theorem im_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Eis).im = 0 := rfl

instance : Nontrivial Eis := ⟨⟨0, 1, by decide⟩⟩

/-- Complex conjugation: `ω ↦ ω² = -1 - ω`. -/
def conj (z : Eis) : Eis := ⟨z.re - z.im, -z.im⟩

@[simp] theorem re_conj (z : Eis) : (conj z).re = z.re - z.im := rfl
@[simp] theorem im_conj (z : Eis) : (conj z).im = -z.im := rfl

/-- The norm `x² − xy + y²`. -/
def norm (z : Eis) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

/-- The trace `2x − y`. -/
def tr (z : Eis) : ℤ := 2 * z.re - z.im

/-- `θ = 1 + 2ω = √−3`. -/
def θ : Eis := ⟨1, 2⟩

/-- `ω`, a primitive cube root of unity. -/
def ω : Eis := ⟨0, 1⟩

@[simp] theorem re_θ : θ.re = 1 := rfl
@[simp] theorem im_θ : θ.im = 2 := rfl
@[simp] theorem re_ω : ω.re = 0 := rfl
@[simp] theorem im_ω : ω.im = 1 := rfl

theorem θ_sq : θ * θ = ((-3 : ℤ) : Eis) := by ext <;> simp
theorem ω_cube : ω * ω * ω = 1 := by ext <;> simp

@[simp] theorem conj_conj (z : Eis) : conj (conj z) = z := by ext <;> simp
@[simp] theorem conj_zero : conj 0 = 0 := by ext <;> simp
@[simp] theorem conj_one : conj 1 = 1 := by ext <;> simp
@[simp] theorem conj_add (z w : Eis) : conj (z + w) = conj z + conj w := by
  ext <;> simp <;> ring
@[simp] theorem conj_mul (z w : Eis) : conj (z * w) = conj z * conj w := by
  ext <;> simp <;> ring
@[simp] theorem conj_neg (z : Eis) : conj (-z) = -conj z := by
  ext
  · simp only [re_conj, re_neg, im_neg]; ring
  · simp only [im_conj, im_neg]
@[simp] theorem conj_sub (z w : Eis) : conj (z - w) = conj z - conj w := by
  ext <;> simp <;> ring
@[simp] theorem conj_intCast (n : ℤ) : conj (n : Eis) = n := by ext <;> simp

/-- Conjugation as a ring homomorphism. -/
def conjHom : Eis →+* Eis where
  toFun := conj
  map_one' := conj_one
  map_mul' := conj_mul
  map_zero' := conj_zero
  map_add' := conj_add

@[simp] theorem conjHom_apply (z : Eis) : conjHom z = conj z := rfl

theorem conj_dvd {z w : Eis} (h : z ∣ w) : conj z ∣ conj w := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨conj c, conj_mul z c⟩

theorem mul_conj (z : Eis) : z * conj z = (norm z : Eis) := by
  ext <;> simp only [re_mul, im_mul, re_conj, im_conj, re_intCast, im_intCast, norm] <;> ring

theorem norm_mul (z w : Eis) : norm (z * w) = norm z * norm w := by
  simp only [norm, re_mul, im_mul]; ring

@[simp] theorem norm_conj (z : Eis) : norm (conj z) = norm z := by
  simp only [norm, re_conj, im_conj]; ring

@[simp] theorem norm_intCast (n : ℤ) : norm (n : Eis) = n ^ 2 := by
  simp [norm]

@[simp] theorem norm_zero : norm 0 = 0 := by simp [norm]
@[simp] theorem norm_one : norm 1 = 1 := by simp [norm]
@[simp] theorem norm_neg (z : Eis) : norm (-z) = norm z := by
  simp only [norm, re_neg, im_neg]; ring

theorem four_norm (z : Eis) : 4 * norm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  simp only [norm]; ring

theorem four_norm' (z : Eis) : 4 * norm z = (2 * z.im - z.re) ^ 2 + 3 * z.re ^ 2 := by
  simp only [norm]; ring

theorem norm_nonneg (z : Eis) : 0 ≤ norm z := by
  have h := four_norm z
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

theorem norm_eq_zero {z : Eis} : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_norm z
    have h4' := four_norm' z
    rw [h] at h4 h4'
    have hi : z.im ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
    have hr : z.re ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.im - z.re), sq_nonneg z.re]
    ext
    · simpa using pow_eq_zero_iff (two_ne_zero) |>.mp hr
    · simpa using pow_eq_zero_iff (two_ne_zero) |>.mp hi
  · rintro rfl; simp

theorem norm_pos {z : Eis} : 0 < norm z ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, norm_eq_zero]
  simp [norm_nonneg]

instance : NoZeroDivisors Eis where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b h
    have h' : norm a * norm b = 0 := by rw [← norm_mul, h, norm_zero]
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact Or.inl (norm_eq_zero.mp h1)
    · exact Or.inr (norm_eq_zero.mp h1)

instance : IsDomain Eis := NoZeroDivisors.to_isDomain _

/-! ### Division with remainder -/

theorem round_bounds (c : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2 * (c - n * ((2 * c + n) / (2 * n))) ∧ 2 * (c - n * ((2 * c + n) / (2 * n))) ≤ n := by
  have h := Int.emod_add_mul_ediv (2 * c + n) (2 * n)
  have h0 := Int.emod_nonneg (2 * c + n) (by omega : (2 * n) ≠ 0)
  have h1 := Int.emod_lt_of_pos (2 * c + n) (by omega : 0 < 2 * n)
  constructor <;> nlinarith

theorem small_norm {u v n : ℤ} (hn : 0 < n) (hu1 : -n ≤ 2 * u) (hu2 : 2 * u ≤ n)
    (hv1 : -n ≤ 2 * v) (hv2 : 2 * v ≤ n) : u ^ 2 - u * v + v ^ 2 < n * n := by
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * u) (by linarith : (0 : ℤ) ≤ n + 2 * u),
    mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * v) (by linarith : (0 : ℤ) ≤ n + 2 * v),
    mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * u) (by linarith : (0 : ℤ) ≤ n - 2 * v),
    mul_nonneg (by linarith : (0 : ℤ) ≤ n + 2 * u) (by linarith : (0 : ℤ) ≤ n + 2 * v),
    mul_pos hn hn]

instance : Div Eis :=
  ⟨fun x y => ⟨(2 * (x * conj y).re + norm y) / (2 * norm y),
    (2 * (x * conj y).im + norm y) / (2 * norm y)⟩⟩

theorem div_re (x y : Eis) :
    (x / y).re = (2 * (x * conj y).re + norm y) / (2 * norm y) := rfl
theorem div_im (x y : Eis) :
    (x / y).im = (2 * (x * conj y).im + norm y) / (2 * norm y) := rfl

instance : Mod Eis := ⟨fun x y => x - y * (x / y)⟩

theorem mod_def (x y : Eis) : x % y = x - y * (x / y) := rfl

theorem norm_mod_lt (x : Eis) {y : Eis} (hy : y ≠ 0) : norm (x % y) < norm y := by
  have hn : 0 < norm y := norm_pos.mpr hy
  have key : (x % y) * conj y = x * conj y - (norm y : Eis) * (x / y) := by
    rw [mod_def, ← mul_conj y]; ring
  have h1 : norm (x % y) * norm y = norm (x * conj y - (norm y : Eis) * (x / y)) := by
    rw [← key, norm_mul, norm_conj]
  obtain ⟨hu1, hu2⟩ := round_bounds (x * conj y).re hn
  obtain ⟨hv1, hv2⟩ := round_bounds (x * conj y).im hn
  have h2 : norm (x * conj y - (norm y : Eis) * (x / y)) < norm y * norm y := by
    have h3 := small_norm hn hu1 hu2 hv1 hv2
    have e1 : (x * conj y - (norm y : Eis) * (x / y)).re
        = (x * conj y).re - norm y * ((2 * (x * conj y).re + norm y) / (2 * norm y)) := by
      simp [div_re, div_im]
    have e2 : (x * conj y - (norm y : Eis) * (x / y)).im
        = (x * conj y).im - norm y * ((2 * (x * conj y).im + norm y) / (2 * norm y)) := by
      simp [div_re, div_im]
    have e0 : norm (x * conj y - (norm y : Eis) * (x / y))
        = (x * conj y - (norm y : Eis) * (x / y)).re ^ 2
          - (x * conj y - (norm y : Eis) * (x / y)).re * (x * conj y - (norm y : Eis) * (x / y)).im
          + (x * conj y - (norm y : Eis) * (x / y)).im ^ 2 := rfl
    rw [e0, e1, e2]
    exact h3
  nlinarith

theorem norm_le_norm_mul_left (x : Eis) {y : Eis} (hy : y ≠ 0) : norm x ≤ norm (x * y) := by
  rw [norm_mul]
  have h1 : 1 ≤ norm y := norm_pos.mpr hy
  nlinarith [norm_nonneg x]

instance : EuclideanDomain Eis :=
  { Eis.commRing, (inferInstance : Nontrivial Eis) with
    quotient := (· / ·)
    remainder := (· % ·)
    quotient_zero := by
      intro a
      ext <;> simp [div_re, div_im]
    quotient_mul_add_remainder_eq := fun a b => by
      show b * (a / b) + a % b = a
      rw [mod_def]; ring
    r := fun x y => (norm x).natAbs < (norm y).natAbs
    r_wellFounded := (measure (Int.natAbs ∘ norm)).wf
    remainder_lt := fun x y hy => by
      show (norm (x % y)).natAbs < (norm y).natAbs
      have h := norm_mod_lt x hy
      have h0 := norm_nonneg (x % y)
      omega
    mul_left_not_lt := fun a b hb0 => by
      show ¬ (norm (a * b)).natAbs < (norm a).natAbs
      have h := norm_le_norm_mul_left a hb0
      have h0 := norm_nonneg a
      omega }

/-! ### Integers inside `Eis`, units, primitive elements -/

theorem intCast_dvd_iff {m : ℤ} {z : Eis} : (m : Eis) ∣ z ↔ m ∣ z.re ∧ m ∣ z.im := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.re, by simp⟩, ⟨c.im, by simp⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    exact ⟨⟨u, v⟩, by ext <;> simp [hu, hv]⟩

theorem intCast_dvd_intCast {m n : ℤ} : (m : Eis) ∣ (n : Eis) ↔ m ∣ n := by
  rw [intCast_dvd_iff]; simp

theorem isUnit_iff {z : Eis} : IsUnit z ↔ norm z = 1 := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h.exists_right_inv
    have h1 : norm z * norm w = 1 := by rw [← norm_mul, hw, norm_one]
    exact Int.eq_one_of_mul_eq_one_right (norm_nonneg z) h1
  · intro h
    refine IsUnit.of_mul_eq_one (conj z) ?_
    rw [mul_conj, h]; rfl

/-- The six units. -/
theorem unit_cases {u : Eis} (h : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ω ∨ u = -ω ∨ u = ω * ω ∨ u = -(ω * ω) := by
  rw [isUnit_iff] at h
  have h4 := four_norm u
  have h4' := four_norm' u
  rw [h] at h4 h4'
  have hi1 : u.im ≤ 1 := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith [sq_nonneg (2 * u.re - u.im)]
  have hi2 : -1 ≤ u.im := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith [sq_nonneg (2 * u.re - u.im)]
  have hr1 : u.re ≤ 1 := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith [sq_nonneg (2 * u.im - u.re)]
  have hr2 : -1 ≤ u.re := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith [sq_nonneg (2 * u.im - u.re)]
  obtain ⟨x, y⟩ := u
  simp only at hi1 hi2 hr1 hr2 h4
  simp only [norm] at h
  interval_cases x <;> interval_cases y <;> simp_all [Eis.ext_iff]

/-- Coprime coordinates: no rational prime divides the element. -/
def Primitive (z : Eis) : Prop := Int.gcd z.re z.im = 1

theorem Primitive.bezout {z : Eis} (h : Primitive z) : ∃ u v : ℤ, u * z.re + v * z.im = 1 := by
  have := Int.gcd_eq_gcd_ab z.re z.im
  rw [h] at this
  exact ⟨Int.gcdA z.re z.im, Int.gcdB z.re z.im, by push_cast at this; linarith⟩

/-- The content of a nonzero element and its primitive part. -/
theorem exists_content {L : Eis} (hL : L ≠ 0) :
    ∃ (H : ℤ) (c0 : Eis), 0 < H ∧ L = (H : Eis) * c0 ∧ Primitive c0 := by
  have hg : 0 < Int.gcd L.re L.im := by
    rw [Int.gcd_pos_iff]
    by_contra hc
    have hc' := not_or.mp hc
    exact hL (Eis.ext (not_not.mp hc'.1) (not_not.mp hc'.2))
  refine ⟨(Int.gcd L.re L.im : ℤ), ⟨L.re / Int.gcd L.re L.im, L.im / Int.gcd L.re L.im⟩,
    by exact_mod_cast hg, ?_, ?_⟩
  · ext
    · simp only [re_mul, re_intCast, im_intCast, zero_mul, sub_zero]
      exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left L.re L.im)).symm
    · simp only [im_mul, re_intCast, im_intCast, zero_mul, sub_zero, add_zero]
      exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right L.re L.im)).symm
  · exact Int.gcd_div_gcd_div_gcd hg

/-- A trace-zero element is an integer multiple of `θ`. -/
theorem eq_mul_θ_of_tr_eq_zero {z : Eis} (h : tr z = 0) : z = (z.re : Eis) * θ := by
  unfold tr at h
  ext
  · simp
  · simp; linarith

theorem tr_add (z w : Eis) : tr (z + w) = tr z + tr w := by simp only [tr, re_add, im_add]; ring
@[simp] theorem tr_zero : tr 0 = 0 := by simp [tr]
theorem tr_intCast (n : ℤ) : tr (n : Eis) = 2 * n := by simp [tr]
theorem add_conj (z : Eis) : z + conj z = (tr z : Eis) := by
  ext <;> simp only [re_add, im_add, re_conj, im_conj, re_intCast, im_intCast, tr] <;> ring
theorem intCast_mul_re (n : ℤ) (z : Eis) : ((n : Eis) * z).re = n * z.re := by simp
theorem intCast_mul_im (n : ℤ) (z : Eis) : ((n : Eis) * z).im = n * z.im := by simp
theorem norm_θ : norm θ = 3 := by decide
theorem tr_θ : tr θ = 0 := by decide
theorem θ_ne_zero : θ ≠ 0 := by decide

theorem norm_eq_of_associated {x y : Eis} (h : Associated x y) : norm x = norm y := by
  obtain ⟨u, rfl⟩ := h
  rw [norm_mul, isUnit_iff.mp u.isUnit, mul_one]

theorem Primitive.ne_zero {z : Eis} (h : Primitive z) : z ≠ 0 := by
  rintro rfl
  simp [Primitive] at h

theorem Primitive.unit_mul {w z : Eis} (hw : IsUnit w) (h : Primitive z) : Primitive (w * z) := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  unfold Primitive at h ⊢
  have hg : ((Int.gcd (w * z).re (w * z).im : ℤ) : Eis) ∣ w * z :=
    intCast_dvd_iff.mpr ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩
  have hz : ((Int.gcd (w * z).re (w * z).im : ℤ) : Eis) ∣ z := by
    have e : w' * (w * z) = z := by rw [← mul_assoc, hw', one_mul]
    have h0 := Dvd.dvd.mul_left hg w'
    rw [e] at h0
    exact h0
  obtain ⟨h1, h2⟩ := intCast_dvd_iff.mp hz
  have h3 : (Int.gcd (w * z).re (w * z).im : ℤ) ∣ (Int.gcd z.re z.im : ℤ) := Int.dvd_coe_gcd h1 h2
  rw [h] at h3
  have h4 : (0 : ℤ) ≤ (Int.gcd (w * z).re (w * z).im : ℤ) := Int.natCast_nonneg _
  have h5 := Int.eq_one_of_dvd_one h4 h3
  exact_mod_cast h5
theorem tr_intCast_mul (n : ℤ) (z : Eis) : tr ((n : Eis) * z) = n * tr z := by
  simp only [tr, re_mul, im_mul, re_intCast, im_intCast]; ring
theorem tr_sq_le (z : Eis) : tr z ^ 2 ≤ 4 * norm z := by
  have := four_norm z
  unfold tr
  nlinarith [sq_nonneg z.im]
/-- `im (θ z) = tr z`. -/
theorem im_θ_mul (z : Eis) : (θ * z).im = tr z := by
  simp only [tr, im_mul, re_θ, im_θ]; ring

end Eis

end Cab
