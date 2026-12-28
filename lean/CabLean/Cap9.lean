import CabLean.Cap9Boxes

/-!
The sharp nine-way cap at the scanned cap of the Cabtaxi(11) search, and the cover numbers it gives.

The certificate `c9_cert` has 8 classes and 157 boxes (file cert9.json), with
F = 879870149857/10^14 and 4 F³ N11⁴ ≤ 6162136409⁹.

`nine_cap_rows`           : among any nine ways of n ≤ N11, two lie on a row with product ≤ 6162136409.
`ten_cover_two_rows`      : ten ways ⇒ whichever way is set aside, two others lie on such a row (cover ≥ 2).
`eleven_cover_three_rows` : eleven ways ⇒ whichever two ways are set aside, two others do (cover ≥ 3).

The complete list of ten-way numbers below N11 rests on `ten_cover_two_rows`.
-/
namespace Cab

theorem le_N11_cast {n : ℤ} (hN : n ≤ N11) : n ≤ ((261858398098545372249216 : ℕ) : ℤ) := by
  have h : n ≤ (261858398098545372249216 : ℤ) := hN
  exact_mod_cast h

/-- **Nine-way cap (sharp).** Among any nine ways of `n ≤ N11`, two lie on a row with product at most
6162136409, the cap of the search. -/
theorem nine_cap_rows (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N11) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 9 ≤ W.card) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ 6162136409) := by
  obtain ⟨w1, h1, w2, h2, -, -, hlt, hr⟩ :=
    cover_rows c9_cert c9_Fb_nonneg 261858398098545372249216 6162136409 c9_num n hn0
      (le_N11_cast hN) W hW 0 (by omega) ∅ (by simp)
  exact ⟨w1, h1, w2, h2, hlt, hr⟩

/-- **Ten ways: cover number at least 2.** If `n ≤ N11` has ten ways then, whichever way `w` is set
aside, two of the others lie on a row with product at most 6162136409. -/
theorem ten_cover_two_rows (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N11) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 10 ≤ W.card) (w : ℤ × ℤ) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w ∧ w2 ≠ w ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ 6162136409) := by
  obtain ⟨w1, h1, w2, h2, n1, n2, hlt, hr⟩ :=
    cover_rows c9_cert c9_Fb_nonneg 261858398098545372249216 6162136409 c9_num n hn0
      (le_N11_cast hN) W hW 1 (by omega) {w} (by simp)
  exact ⟨w1, h1, w2, h2, fun e => n1 (by simp [e]), fun e => n2 (by simp [e]), hlt, hr⟩

/-- **Eleven ways: cover number at least 3.** If `n ≤ N11` has eleven ways then, whichever two ways
`w`, `w'` are set aside, two of the others lie on a row with product at most 6162136409. -/
theorem eleven_cover_three_rows (n : ℤ) (hn0 : 0 ≤ n) (hN : n ≤ N11) (W : Finset (ℤ × ℤ))
    (hW : ∀ w ∈ W, IsWayC n w) (hcard : 11 ≤ W.card) (w w' : ℤ × ℤ) :
    ∃ w1 ∈ W, ∃ w2 ∈ W, w1 ≠ w ∧ w1 ≠ w' ∧ w2 ≠ w ∧ w2 ≠ w' ∧ w2.1 + w2.2 < w1.1 + w1.2 ∧
      (rowProd (-(w2.1 + w2.2)) (w1.1 + w1.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.1) (w1.2 - w2.2) ≤ 6162136409 ∨
       rowProd (w1.1 - w2.2) (w1.2 - w2.1) ≤ 6162136409) := by
  obtain ⟨w1, h1, w2, h2, n1, n2, hlt, hr⟩ :=
    cover_rows c9_cert c9_Fb_nonneg 261858398098545372249216 6162136409 c9_num n hn0
      (le_N11_cast hN) W hW 2 (by omega) {w, w'} Finset.card_le_two
  exact ⟨w1, h1, w2, h2, fun e => n1 (by simp [e]), fun e => n1 (by simp [e]),
    fun e => n2 (by simp [e]), fun e => n2 (by simp [e]), hlt, hr⟩

end Cab
