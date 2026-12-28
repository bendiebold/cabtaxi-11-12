import Mathlib

/-!
The lattice tree of the search program written for Cabtaxi(12) (`rs17.c`, described in `make_rs17.py`).

For one system the program needs, for every divisor m of a number D, the lattice

    Λ(m) = { z ∈ ℤ² : M z ≡ 0 (mod m) }

for a fixed 2 × 2 integer matrix M.  `rs17.c` walks the divisors as a tree, from m to m p with p prime.  It builds
a basis of each lattice from the basis of its parent, and it skips a whole branch when the lattice at the root of
the branch has no vector short enough.  The facts that step uses:

`nodeLat_anti`        : Λ(m') ⊆ Λ(m) when m divides m'.
`child_iff`           : if M g₁ = m q₁ and M g₂ = m q₂, then x g₁ + y g₂ lies in Λ(m p) exactly when p divides
                        x q₁ + y q₂ (both coordinates).  This is the test the program makes modulo p.
`gen_child_same`      : rank 0 (p divides both quotients): the same basis generates Λ(m p).
`gen_child_full`      : rank 2 (p does not divide det(q₁ q₂)): p g₁, p g₂ generate Λ(m p).
`gen_child_row_zero`  : rank 1, the condition is p ∣ x t₁ + y t₂ with p ∣ t₁: g₁, p g₂ generate Λ(m p).
`gen_child_row`       : rank 1 with p ∤ t₁ and s = −t₂ / t₁ (mod p): p g₁, g₂ + s g₁ generate Λ(m p).
`prune_branch`        : if every nonzero vector of Λ(m) has f > T, then for every multiple m' of m and every
                        T' ≤ T, every nonzero vector of Λ(m') has f > T'.  Here f is the form that measures the
                        ellipse and T is the largest ellipse bound in the branch, so no lattice of the branch has
                        a point to find.

In the two rank 1 cases one new basis vector is assumed to lie in Λ(m p).  The program checks exactly that when it
divides the vector's quotient by p and stops if the division is not exact.

Lean does not check the program.  These are the statements its lattice step relies on.
-/
namespace Cab

/-- The lattice of a node: the integer vectors `z` with `M z ≡ 0 (mod m)`, where `M = (a b; c d)`. -/
def NodeLat (a b c d m : ℤ) : Set (ℤ × ℤ) :=
  {z | m ∣ a * z.1 + b * z.2 ∧ m ∣ c * z.1 + d * z.2}

/-- `g1, g2` generate the lattice `L`: both lie in it and every vector of it is an integer combination. -/
def Gen (L : Set (ℤ × ℤ)) (g1 g2 : ℤ × ℤ) : Prop :=
  g1 ∈ L ∧ g2 ∈ L ∧ ∀ z ∈ L, ∃ x y : ℤ, z = (x * g1.1 + y * g2.1, x * g1.2 + y * g2.2)

/-- A lattice lower in the tree is contained in every lattice above it. -/
theorem nodeLat_anti {a b c d m m' : ℤ} (h : m ∣ m') :
    NodeLat a b c d m' ⊆ NodeLat a b c d m := by
  intro z hz
  exact ⟨dvd_trans h hz.1, dvd_trans h hz.2⟩

/-- The step from `m` to `m p`: with the exact quotients `q = M g / m` of a basis in hand, membership in
the child lattice is a linear condition on the coefficients modulo `p`. -/
theorem child_iff {a b c d m p : ℤ} (hm : m ≠ 0) {g1 g2 q1 q2 : ℤ × ℤ}
    (h1a : a * g1.1 + b * g1.2 = m * q1.1) (h1c : c * g1.1 + d * g1.2 = m * q1.2)
    (h2a : a * g2.1 + b * g2.2 = m * q2.1) (h2c : c * g2.1 + d * g2.2 = m * q2.2) (x y : ℤ) :
    (x * g1.1 + y * g2.1, x * g1.2 + y * g2.2) ∈ NodeLat a b c d (m * p)
      ↔ p ∣ x * q1.1 + y * q2.1 ∧ p ∣ x * q1.2 + y * q2.2 := by
  have e1 : a * (x * g1.1 + y * g2.1) + b * (x * g1.2 + y * g2.2) = m * (x * q1.1 + y * q2.1) := by
    linear_combination x * h1a + y * h2a
  have e2 : c * (x * g1.1 + y * g2.1) + d * (x * g1.2 + y * g2.2) = m * (x * q1.2 + y * q2.2) := by
    linear_combination x * h1c + y * h2c
  constructor
  · intro h
    have h1 : m * p ∣ m * (x * q1.1 + y * q2.1) := by rw [← e1]; exact h.1
    have h2 : m * p ∣ m * (x * q1.2 + y * q2.2) := by rw [← e2]; exact h.2
    exact ⟨(mul_dvd_mul_iff_left hm).mp h1, (mul_dvd_mul_iff_left hm).mp h2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · show m * p ∣ a * (x * g1.1 + y * g2.1) + b * (x * g1.2 + y * g2.2)
      rw [e1]; exact (mul_dvd_mul_iff_left hm).mpr h.1
    · show m * p ∣ c * (x * g1.1 + y * g2.1) + d * (x * g1.2 + y * g2.2)
      rw [e2]; exact (mul_dvd_mul_iff_left hm).mpr h.2

/-- Rank 0: `p` divides both quotients.  The child lattice is the parent lattice, with the same basis. -/
theorem gen_child_same {a b c d m p : ℤ} {g1 g2 q1 q2 : ℤ × ℤ}
    (h1a : a * g1.1 + b * g1.2 = m * q1.1) (h1c : c * g1.1 + d * g1.2 = m * q1.2)
    (h2a : a * g2.1 + b * g2.2 = m * q2.1) (h2c : c * g2.1 + d * g2.2 = m * q2.2)
    (hg : Gen (NodeLat a b c d m) g1 g2)
    (hq : p ∣ q1.1 ∧ p ∣ q1.2 ∧ p ∣ q2.1 ∧ p ∣ q2.2) :
    Gen (NodeLat a b c d (m * p)) g1 g2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [h1a]; exact mul_dvd_mul_left m hq.1
    · rw [h1c]; exact mul_dvd_mul_left m hq.2.1
  · refine ⟨?_, ?_⟩
    · rw [h2a]; exact mul_dvd_mul_left m hq.2.2.1
    · rw [h2c]; exact mul_dvd_mul_left m hq.2.2.2
  · intro z hz
    exact hg.2.2 z (nodeLat_anti (Dvd.intro p rfl) hz)

/-- Rank 2: `p` does not divide the determinant of the quotients.  The child lattice is `p` times the parent. -/
theorem gen_child_full {a b c d m p : ℤ} (hm : m ≠ 0) (hp : Prime p) {g1 g2 q1 q2 : ℤ × ℤ}
    (h1a : a * g1.1 + b * g1.2 = m * q1.1) (h1c : c * g1.1 + d * g1.2 = m * q1.2)
    (h2a : a * g2.1 + b * g2.2 = m * q2.1) (h2c : c * g2.1 + d * g2.2 = m * q2.2)
    (hg : Gen (NodeLat a b c d m) g1 g2)
    (hdet : ¬ p ∣ q1.1 * q2.2 - q1.2 * q2.1) :
    Gen (NodeLat a b c d (m * p)) (p * g1.1, p * g1.2) (p * g2.1, p * g2.2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · show m * p ∣ a * (p * g1.1) + b * (p * g1.2)
      exact ⟨q1.1, by linear_combination p * h1a⟩
    · show m * p ∣ c * (p * g1.1) + d * (p * g1.2)
      exact ⟨q1.2, by linear_combination p * h1c⟩
  · refine ⟨?_, ?_⟩
    · show m * p ∣ a * (p * g2.1) + b * (p * g2.2)
      exact ⟨q2.1, by linear_combination p * h2a⟩
    · show m * p ∣ c * (p * g2.1) + d * (p * g2.2)
      exact ⟨q2.2, by linear_combination p * h2c⟩
  · intro z hz
    obtain ⟨x, y, rfl⟩ := hg.2.2 z (nodeLat_anti (Dvd.intro p rfl) hz)
    have hc := (child_iff hm h1a h1c h2a h2c x y).mp hz
    have hx : p ∣ x := by
      have h : p ∣ x * (q1.1 * q2.2 - q1.2 * q2.1) := by
        have e : x * (q1.1 * q2.2 - q1.2 * q2.1)
            = q2.2 * (x * q1.1 + y * q2.1) - q2.1 * (x * q1.2 + y * q2.2) := by ring
        rw [e]; exact dvd_sub (Dvd.dvd.mul_left hc.1 _) (Dvd.dvd.mul_left hc.2 _)
      exact (hp.dvd_or_dvd h).resolve_right hdet
    have hy : p ∣ y := by
      have h : p ∣ y * (q1.1 * q2.2 - q1.2 * q2.1) := by
        have e : y * (q1.1 * q2.2 - q1.2 * q2.1)
            = q1.1 * (x * q1.2 + y * q2.2) - q1.2 * (x * q1.1 + y * q2.1) := by ring
        rw [e]; exact dvd_sub (Dvd.dvd.mul_left hc.2 _) (Dvd.dvd.mul_left hc.1 _)
      exact (hp.dvd_or_dvd h).resolve_right hdet
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    refine ⟨x', y', Prod.ext ?_ ?_⟩
    · show p * x' * g1.1 + p * y' * g2.1 = x' * (p * g1.1) + y' * (p * g2.1)
      ring
    · show p * x' * g1.2 + p * y' * g2.2 = x' * (p * g1.2) + y' * (p * g2.2)
      ring

/-- Rank 1, first case.  Membership in the child is the one condition `p ∣ x t₁ + y t₂`, and `p ∣ t₁`
(so `p ∤ t₂`).  Then `g₁, p g₂` generate the child lattice. -/
theorem gen_child_row_zero {a b c d m p : ℤ} (hm : m ≠ 0) (hp : Prime p) {g1 g2 q1 q2 : ℤ × ℤ}
    (h1a : a * g1.1 + b * g1.2 = m * q1.1) (h1c : c * g1.1 + d * g1.2 = m * q1.2)
    (h2a : a * g2.1 + b * g2.2 = m * q2.1) (h2c : c * g2.1 + d * g2.2 = m * q2.2)
    (hg : Gen (NodeLat a b c d m) g1 g2) {t1 t2 : ℤ}
    (hrow : ∀ x y : ℤ, p ∣ x * q1.1 + y * q2.1 → p ∣ x * q1.2 + y * q2.2 → p ∣ x * t1 + y * t2)
    (ht1 : p ∣ t1) (ht2 : ¬ p ∣ t2)
    (hin : g1 ∈ NodeLat a b c d (m * p)) :
    Gen (NodeLat a b c d (m * p)) g1 (p * g2.1, p * g2.2) := by
  refine ⟨hin, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · show m * p ∣ a * (p * g2.1) + b * (p * g2.2)
      exact ⟨q2.1, by linear_combination p * h2a⟩
    · show m * p ∣ c * (p * g2.1) + d * (p * g2.2)
      exact ⟨q2.2, by linear_combination p * h2c⟩
  · intro z hz
    obtain ⟨x, y, rfl⟩ := hg.2.2 z (nodeLat_anti (Dvd.intro p rfl) hz)
    have hc := (child_iff hm h1a h1c h2a h2c x y).mp hz
    have h := hrow x y hc.1 hc.2
    have hy : p ∣ y := by
      have h' : p ∣ y * t2 := by
        have e : y * t2 = (x * t1 + y * t2) - x * t1 := by ring
        rw [e]; exact dvd_sub h (Dvd.dvd.mul_left ht1 x)
      exact (hp.dvd_or_dvd h').resolve_right ht2
    obtain ⟨y', rfl⟩ := hy
    refine ⟨x, y', Prod.ext ?_ ?_⟩
    · show x * g1.1 + p * y' * g2.1 = x * g1.1 + y' * (p * g2.1)
      ring
    · show x * g1.2 + p * y' * g2.2 = x * g1.2 + y' * (p * g2.2)
      ring

/-- Rank 1, second case.  Membership in the child is the one condition `p ∣ x t₁ + y t₂` with `p ∤ t₁`,
and `s = −t₂ / t₁ (mod p)`.  Then `p g₁, g₂ + s g₁` generate the child lattice. -/
theorem gen_child_row {a b c d m p : ℤ} (hm : m ≠ 0) (hp : Prime p) {g1 g2 q1 q2 : ℤ × ℤ}
    (h1a : a * g1.1 + b * g1.2 = m * q1.1) (h1c : c * g1.1 + d * g1.2 = m * q1.2)
    (h2a : a * g2.1 + b * g2.2 = m * q2.1) (h2c : c * g2.1 + d * g2.2 = m * q2.2)
    (hg : Gen (NodeLat a b c d m) g1 g2) {t1 t2 s : ℤ}
    (hrow : ∀ x y : ℤ, p ∣ x * q1.1 + y * q2.1 → p ∣ x * q1.2 + y * q2.2 → p ∣ x * t1 + y * t2)
    (ht1 : ¬ p ∣ t1) (hs : p ∣ t2 + s * t1)
    (hin : (g2.1 + s * g1.1, g2.2 + s * g1.2) ∈ NodeLat a b c d (m * p)) :
    Gen (NodeLat a b c d (m * p)) (p * g1.1, p * g1.2) (g2.1 + s * g1.1, g2.2 + s * g1.2) := by
  refine ⟨?_, hin, ?_⟩
  · refine ⟨?_, ?_⟩
    · show m * p ∣ a * (p * g1.1) + b * (p * g1.2)
      exact ⟨q1.1, by linear_combination p * h1a⟩
    · show m * p ∣ c * (p * g1.1) + d * (p * g1.2)
      exact ⟨q1.2, by linear_combination p * h1c⟩
  · intro z hz
    obtain ⟨x, y, rfl⟩ := hg.2.2 z (nodeLat_anti (Dvd.intro p rfl) hz)
    have hc := (child_iff hm h1a h1c h2a h2c x y).mp hz
    have h := hrow x y hc.1 hc.2
    have hk : p ∣ x - s * y := by
      have h' : p ∣ (x - s * y) * t1 := by
        have e : (x - s * y) * t1 = (x * t1 + y * t2) - y * (t2 + s * t1) := by ring
        rw [e]; exact dvd_sub h (Dvd.dvd.mul_left hs y)
      exact (hp.dvd_or_dvd h').resolve_right ht1
    obtain ⟨k, hk⟩ := hk
    refine ⟨k, y, Prod.ext ?_ ?_⟩
    · show x * g1.1 + y * g2.1 = k * (p * g1.1) + y * (g2.1 + s * g1.1)
      linear_combination g1.1 * hk
    · show x * g1.2 + y * g2.2 = k * (p * g1.2) + y * (g2.2 + s * g1.2)
      linear_combination g1.2 * hk

/-- Pruning.  If the lattice of a node has no nonzero vector with `f ≤ T`, then no lattice below it has a
nonzero vector inside any ellipse `f ≤ T'` with `T' ≤ T`. -/
theorem prune_branch {a b c d m m' : ℤ} (f : ℤ × ℤ → ℝ) {T T' : ℝ}
    (hnode : ∀ z ∈ NodeLat a b c d m, z ≠ 0 → T < f z) (hm : m ∣ m') (hT : T' ≤ T) :
    ∀ z ∈ NodeLat a b c d m', z ≠ 0 → T' < f z := by
  intro z hz hz0
  exact lt_of_le_of_lt hT (hnode z (nodeLat_anti hm hz) hz0)

end Cab
