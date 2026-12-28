import Mathlib

/-!
# Cabtaxi numbers: basic definitions and the certificate for N11

A *way* of `n` is a pair of integers `(x, y)` with `x ^ 3 + y ^ 3 = n`, counted up to order.
We record a way by its sum `s = x + y` and difference `t = x - y`; then `4 n = s (s ^ 2 + 3 t ^ 2)`.
-/

namespace Cab

/-- `(x, y)` is a way of writing `n` as a sum of two integer cubes. -/
def IsWay (n x y : ℤ) : Prop := x ^ 3 + y ^ 3 = n

/-- The sum/difference form of a way. -/
theorem four_mul_eq (x y : ℤ) :
    4 * (x ^ 3 + y ^ 3) = (x + y) * ((x + y) ^ 2 + 3 * (x - y) ^ 2) := by
  ring

/-- The candidate. -/
def N11 : ℤ := 261858398098545372249216

/-- The eleven ways of `N11`, as found by the search (each checked below by the kernel). -/
def waysN11 : List (ℤ × ℤ) :=
  [(842547006, -842424030), (732974292, -732811788), (84462453, -69842421),
   (74724756, -53761740), (64649508, -20285916), (64270332, -15356628),
   (63985950, -4834494), (63313364, 20051188), (60433506, 34522110),
   (57692397, 41180307), (55485234, 44986158)]

/-- Every listed pair is a way of `N11`. -/
theorem waysN11_valid : ∀ p ∈ waysN11, IsWay N11 p.1 p.2 := by
  intro p hp
  simp only [waysN11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [IsWay, N11] <;> norm_num

/-- The eleven ways are pairwise different as unordered pairs (compare by sum `x + y`). -/
theorem waysN11_distinct : (waysN11.map (fun p => p.1 + p.2)).Nodup := by
  decide

theorem waysN11_length : waysN11.length = 11 := by rfl

end Cab
