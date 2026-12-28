import CabLean.Cap12Boxes

/-!
The cap theorem for the Cabtaxi(12) search, proved before the search is run.

Candidate (Moore's 2008 upper bound): N12 = 19³ · N11 = 1796086752557922708257372544.
Row cap of the search: K12 = 289433581691, the least whole number with K12⁹ ≥ (0.2231077)⁹ N12⁴.
The certificate `c12_cert` has 9 classes and 176 boxes (file cert12.json), with
F = 699611619091/10^14 and 4 F³ N12⁴ ≤ K12⁹.

`waysN12_valid`             : N12 has the twelve listed ways.
`ten_cap_rows_12`           : among any ten ways of n ≤ N12, two lie on a row with product ≤ K12.
`eleven_cover_two_rows_12`  : eleven ways ⇒ cover number at least 2.
`twelve_cover_three_rows_12`: twelve ways ⇒ cover number at least 3.
-/
set_option linter.style.longLine false

namespace Cab

/-- The candidate for Cabtaxi(12). -/
def N12 : ℤ := 1796086752557922708257372544

theorem N12_eq : N12 = 19 ^ 3 * N11 := by
  simp only [N12, N11]; norm_num

/-- The twelve ways of `N12`. -/
def waysN12 : List (ℤ × ℤ) :=
  [(16008393114, -16006056570), (13926511548, -13923423972), (7420826412, -7409938644),
   (1604786607, -1327005999), (1419770364, -1021473060), (1228340652, -385432404),
   (1221136308, -291775932), (1215733050, -91855386), (1202953916, 380972572),
   (1148236614, 655920090), (1096155543, 782425833), (1054219446, 854737002)]

/-- Every listed pair is a way of `N12`. -/
theorem waysN12_valid : ∀ p ∈ waysN12, IsWay N12 p.1 p.2 := by
  intro p hp
  simp only [waysN12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [IsWay, N12] <;> norm_num

/-- The twelve ways are pairwise different (compare by sum `x + y`). -/
theorem waysN12_distinct : (waysN12.map (fun p => p.1 + p.2)).Nodup := by
  decide

theorem waysN12_length : waysN12.length = 12 := by rfl

theorem le_N12_cast {n : ℤ} (hN : n ≤ N12) : n ≤ ((1796086752557922708257372544 : ℕ) : ℤ) := by
  have h : n ≤ (1796086752557922708257372544 : ℤ) := hN
  exact_mod_cast h

/-- **Ten-way cap for the 12 search.** Among any ten ways of `n ≤ N12`, two lie on a row with product
at most 289433581691. -/
theorem ten_cap_rows_12 (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N12) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 10 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ 289433581691 ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ 289433581691 ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ 289433581691) := by
  obtain ⟨w1, h1, w2, h2, -, -, hlt, hr⟩ :=
    cover_rows c12_cert c12_Fb_nonneg 1796086752557922708257372544 289433581691 c12_num n hn0
      (le_N12_cast hN) W hW 0 (by omega) ∅ (by simp)
  exact ⟨w1, h1, w2, h2, hlt, hr⟩

/-- **Eleven ways: cover number at least 2** (for `n ≤ N12`). -/
theorem eleven_cover_two_rows_12 (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N12) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 11 ≤ W.card) (w : ℤ × ℤ) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w ∧ w2 ≠ w ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ 289433581691 ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ 289433581691 ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ 289433581691) := by
  obtain ⟨w1, h1, w2, h2, n1, n2, hlt, hr⟩ :=
    cover_rows c12_cert c12_Fb_nonneg 1796086752557922708257372544 289433581691 c12_num n hn0
      (le_N12_cast hN) W hW 1 (by omega) {w} (by simp)
  exact ⟨w1, h1, w2, h2, fun e => n1 (by simp [e]), fun e => n2 (by simp [e]), hlt, hr⟩

/-- **Twelve ways: cover number at least 3** (for `n ≤ N12`). -/
theorem twelve_cover_three_rows_12 (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N12) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 12 ≤ W.card) (w w' : ℤ × ℤ) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w ∧ w1 ≠ w' ∧ w2 ≠ w ∧ w2 ≠ w' ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ 289433581691 ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ 289433581691 ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ 289433581691) := by
  obtain ⟨w1, h1, w2, h2, n1, n2, hlt, hr⟩ :=
    cover_rows c12_cert c12_Fb_nonneg 1796086752557922708257372544 289433581691 c12_num n hn0
      (le_N12_cast hN) W hW 2 (by omega) {w, w'} Finset.card_le_two
  exact ⟨w1, h1, w2, h2, fun e => n1 (by simp [e]), fun e => n1 (by simp [e]),
    fun e => n2 (by simp [e]), fun e => n2 (by simp [e]), hlt, hr⟩

end Cab
