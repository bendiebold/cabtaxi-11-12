import CabLean.Top
import CabLean.PropR

/-!
From rows to the scan assumption.

`OnRow A B Y`               : the quadruple Y has zero sum of cubes and lies on the row (A, B).
`exists_row`                : a quadruple with zero sum of cubes whose first pair has negative sum and whose
                              total is positive lies on a row (A, B) with 0 < A < B coprime, and
                              A (B − A) is the `rowProd` of its two sides; B − A divides the total.
`IsPairing`                 : the quadruples made from two ways, one for each pairing and orientation.
`RowsSolved N K Rec`        : assumption on the row solver, row by row.  For every row of the table
                              (coprime 0 < A < B, A (B − A) ≤ K, (B − A)³ < 4N) and every quadruple on it that
                              comes from two ways of some n ≤ N, the pair is recorded.
`scanComplete_of_rowsSolved`: RowsSolved gives ScanComplete.

Proposition R (`propR`) says what the quadruples on a row are.  So the only thing Lean does not check is that
the program visits every parameter of Proposition R inside its bounds and writes down what it finds.
-/
namespace Cab

/-- The quadruple has zero sum of cubes and lies on the row `(A, B)`. -/
def OnRow (A B Y0 Y1 Y2 Y3 : ℤ) : Prop :=
  Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 = 0 ∧ ∃ h : ℤ, h ≠ 0 ∧ Y0 + Y1 = A * h ∧ Y2 + Y3 = -(B * h)

theorem rowProd_comm (p q : ℤ) : rowProd p q = rowProd q p := by
  unfold rowProd
  rw [min_comm, max_comm, Nat.gcd_comm]

/-- A quadruple whose first pair has negative sum and whose total is positive lies on a row. -/
theorem exists_row (Y0 Y1 Y2 Y3 : ℤ) (hc : Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 = 0)
    (hneg : Y0 + Y1 < 0) (hpos : 0 < Y0 + Y1 + Y2 + Y3) :
    ∃ A B : ℤ, 0 < A ∧ A < B ∧ IsCoprime A B ∧ OnRow A B Y0 Y1 Y2 Y3 ∧
      A * (B - A) = (rowProd (Y0 + Y1) (Y2 + Y3) : ℤ) ∧ (B - A) ∣ (Y0 + Y1 + Y2 + Y3) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, Y0 + Y1 = -(P : ℤ) := ⟨(Y0 + Y1).natAbs, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Y2 + Y3 = (Q : ℤ) := ⟨(Y2 + Y3).natAbs, by omega⟩
  have hP0 : 0 < P := by omega
  have hPQ : P < Q := by omega
  obtain ⟨a, b, hcop, ha, hb⟩ := Nat.exists_coprime P Q
  have hg : 0 < Nat.gcd P Q := Nat.gcd_pos_of_pos_left Q hP0
  generalize Nat.gcd P Q = g at ha hb hg
  have hab : a < b := by
    by_contra hcon
    have h1 : b ≤ a := not_lt.mp hcon
    have h2 : b * g ≤ a * g := Nat.mul_le_mul_right g h1
    omega
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0] at ha; omega
    · exact h0
  refine ⟨(a : ℤ), (b : ℤ), by exact_mod_cast ha0, by exact_mod_cast hab,
    Nat.isCoprime_iff_coprime.mpr hcop, ⟨hc, -(g : ℤ), by omega, ?_, ?_⟩, ?_, ?_⟩
  · rw [hP, ha]; push_cast; ring
  · rw [hQ, hb]; push_cast; ring
  · -- the row product
    have e1 : (Y0 + Y1).natAbs = P := by omega
    have e2 : (Y2 + Y3).natAbs = Q := by omega
    unfold rowProd
    rw [e1, e2]
    have m1 : min P Q = P := by omega
    have m2 : max P Q - P = Q - P := by omega
    have g1 : Nat.gcd P Q = g := by
      rw [ha, hb, Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hcop, one_mul]
    rw [m1, m2, g1]
    have d1 : P / g = a := by rw [ha]; exact Nat.mul_div_cancel a hg
    have d2 : (Q - P) / g = b - a := by
      have : Q - P = (b - a) * g := by rw [ha, hb, Nat.sub_mul]
      rw [this]; exact Nat.mul_div_cancel _ hg
    rw [d1, d2]
    push_cast [Nat.cast_sub hab.le]
    ring
  · refine ⟨(g : ℤ), ?_⟩
    have : Y0 + Y1 + Y2 + Y3 = (Q : ℤ) - (P : ℤ) := by omega
    rw [this, ha, hb]; push_cast; ring

/-- The quadruples made from two ways `w1` (larger sum) and `w2`: one for each pairing and orientation. -/
def IsPairing (Y0 Y1 Y2 Y3 : ℤ) (w1 w2 : ℤ × ℤ) : Prop :=
  (Y0 = -w2.1 ∧ Y1 = -w2.2 ∧ Y2 = w1.1 ∧ Y3 = w1.2) ∨
  (Y0 = w1.1 ∧ Y1 = -w2.1 ∧ Y2 = w1.2 ∧ Y3 = -w2.2) ∨
  (Y0 = w1.2 ∧ Y1 = -w2.2 ∧ Y2 = w1.1 ∧ Y3 = -w2.1) ∨
  (Y0 = w1.1 ∧ Y1 = -w2.2 ∧ Y2 = w1.2 ∧ Y3 = -w2.1) ∨
  (Y0 = w1.2 ∧ Y1 = -w2.1 ∧ Y2 = w1.1 ∧ Y3 = -w2.2)

/-- Assumption on the row solver: on every row of the table, every quadruple that comes from two ways
of some `n ≤ N` is found, and the pair is recorded. -/
def RowsSolved (N : ℤ) (K : ℕ) (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop) : Prop :=
  ∀ (A B Y0 Y1 Y2 Y3 n : ℤ) (w1 w2 : ℤ × ℤ), 0 < A → A < B → IsCoprime A B →
    A * (B - A) ≤ (K : ℤ) → (B - A) ^ 3 < 4 * N → OnRow A B Y0 Y1 Y2 Y3 → 0 < n → n ≤ N →
    IsWayC n w1 → IsWayC n w2 → w2.1 + w2.2 < w1.1 + w1.2 → IsPairing Y0 Y1 Y2 Y3 w1 w2 →
    Rec n w1 w2

/-- One quadruple of two ways: if its two sides have `rowProd ≤ K`, the row solver records the pair. -/
theorem rec_of_quadruple {N : ℤ} {K : ℕ} {Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop}
    (hR : RowsSolved N K Rec) (n : ℤ) (w1 w2 : ℤ × ℤ) (hn0 : 0 < n) (hn : n ≤ N)
    (h1 : IsWayC n w1) (h2 : IsWayC n w2) (hlt : w2.1 + w2.2 < w1.1 + w1.2)
    (Y0 Y1 Y2 Y3 : ℤ) (hpair : IsPairing Y0 Y1 Y2 Y3 w1 w2)
    (hc : Y0 ^ 3 + Y1 ^ 3 + Y2 ^ 3 + Y3 ^ 3 = 0) (hneg : Y0 + Y1 < 0)
    (htot : Y0 + Y1 + Y2 + Y3 = w1.1 + w1.2 - w2.1 - w2.2)
    (hK : rowProd (Y0 + Y1) (Y2 + Y3) ≤ K) : Rec n w1 w2 := by
  have hσ : 0 < w1.1 + w1.2 - w2.1 - w2.2 := by linarith
  have hpos : 0 < Y0 + Y1 + Y2 + Y3 := by rw [htot]; exact hσ
  obtain ⟨A, B, hA, hAB, hcop, hrow, hprod, hdvd⟩ := exists_row Y0 Y1 Y2 Y3 hc hneg hpos
  have hprodK : A * (B - A) ≤ (K : ℤ) := by rw [hprod]; exact_mod_cast hK
  -- B − A ≤ σ < s₁ and s₁³ ≤ 4n ≤ 4N
  have hd0 : 0 < B - A := by linarith
  have hdle : B - A ≤ w1.1 + w1.2 - w2.1 - w2.2 := by
    rw [htot] at hdvd
    exact Int.le_of_dvd hσ hdvd
  have hs2 : 0 < w2.1 + w2.2 := h2.2.1
  have hdlt : B - A < w1.1 + w1.2 := by linarith
  have hcube : (B - A) ^ 3 < (w1.1 + w1.2) ^ 3 := cube_lt _ _ hdlt
  have h4 : (w1.1 + w1.2) ^ 3 ≤ 4 * n := way_cube_le n w1 h1
  have hD : (B - A) ^ 3 < 4 * N := by linarith
  exact hR A B Y0 Y1 Y2 Y3 n w1 w2 hA hAB hcop hprodK hD hrow hn0 hn h1 h2 hlt hpair

/-- **Rows solved ⇒ scan complete.** -/
theorem scanComplete_of_rowsSolved {N : ℤ} {K : ℕ} {Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop}
    (hR : RowsSolved N K Rec) : ScanComplete N K Rec := by
  intro n w1 w2 hn0 hn h1 h2 hlt hr
  have hc1 := h1.1
  have hc2 := h2.1
  have hs2 := h2.2.1
  have hσ : 0 < w1.1 + w1.2 - w2.1 - w2.2 := by linarith
  rcases hr with r | r | r
  · -- sides (−s₂, s₁)
    refine rec_of_quadruple hR n w1 w2 hn0 hn h1 h2 hlt (-w2.1) (-w2.2) w1.1 w1.2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ?_ (by linarith) (by ring) ?_
    · have e : (-w2.1) ^ 3 + (-w2.2) ^ 3 + w1.1 ^ 3 + w1.2 ^ 3
          = (w1.1 ^ 3 + w1.2 ^ 3) - (w2.1 ^ 3 + w2.2 ^ 3) := by ring
      rw [e, hc1, hc2]; ring
    · have e : -w2.1 + -w2.2 = -(w2.1 + w2.2) := by ring
      rw [e]; exact r
  · -- sides (x₁ − x₂, y₁ − y₂)
    have hopp := opp_sides w1.1 w1.2 w2.1 w2.2 (by rw [hc1, hc2]) hσ
    have e2 : (w1.1 + w1.2 - w2.1 - w2.2) - (w1.1 - w2.1) = w1.2 - w2.2 := by ring
    rw [e2] at hopp
    rcases lt_or_ge (w1.1 - w2.1) 0 with hx | hx
    · refine rec_of_quadruple hR n w1 w2 hn0 hn h1 h2 hlt w1.1 (-w2.1) w1.2 (-w2.2)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)) ?_ (by linarith) (by ring) ?_
      · have e : w1.1 ^ 3 + (-w2.1) ^ 3 + w1.2 ^ 3 + (-w2.2) ^ 3
            = (w1.1 ^ 3 + w1.2 ^ 3) - (w2.1 ^ 3 + w2.2 ^ 3) := by ring
        rw [e, hc1, hc2]; ring
      · have e3 : w1.1 + -w2.1 = w1.1 - w2.1 := by ring
        have e4 : w1.2 + -w2.2 = w1.2 - w2.2 := by ring
        rw [e3, e4]; exact r
    · have hy : w1.2 - w2.2 < 0 := by
        by_contra hcon
        have := mul_nonneg hx (not_lt.mp hcon)
        linarith
      refine rec_of_quadruple hR n w1 w2 hn0 hn h1 h2 hlt w1.2 (-w2.2) w1.1 (-w2.1)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))) ?_ (by linarith) (by ring) ?_
      · have e : w1.2 ^ 3 + (-w2.2) ^ 3 + w1.1 ^ 3 + (-w2.1) ^ 3
            = (w1.1 ^ 3 + w1.2 ^ 3) - (w2.1 ^ 3 + w2.2 ^ 3) := by ring
        rw [e, hc1, hc2]; ring
      · have e3 : w1.2 + -w2.2 = w1.2 - w2.2 := by ring
        have e4 : w1.1 + -w2.1 = w1.1 - w2.1 := by ring
        rw [e3, e4, rowProd_comm]; exact r
  · -- sides (x₁ − y₂, y₁ − x₂)
    have hσ' : 0 < w1.1 + w1.2 - w2.2 - w2.1 := by linarith
    have hopp := opp_sides w1.1 w1.2 w2.2 w2.1 (by rw [hc1, ← hc2]; ring) hσ'
    have e2 : (w1.1 + w1.2 - w2.2 - w2.1) - (w1.1 - w2.2) = w1.2 - w2.1 := by ring
    rw [e2] at hopp
    rcases lt_or_ge (w1.1 - w2.2) 0 with hx | hx
    · refine rec_of_quadruple hR n w1 w2 hn0 hn h1 h2 hlt w1.1 (-w2.2) w1.2 (-w2.1)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)))) ?_ (by linarith) (by ring) ?_
      · have e : w1.1 ^ 3 + (-w2.2) ^ 3 + w1.2 ^ 3 + (-w2.1) ^ 3
            = (w1.1 ^ 3 + w1.2 ^ 3) - (w2.1 ^ 3 + w2.2 ^ 3) := by ring
        rw [e, hc1, hc2]; ring
      · have e3 : w1.1 + -w2.2 = w1.1 - w2.2 := by ring
        have e4 : w1.2 + -w2.1 = w1.2 - w2.1 := by ring
        rw [e3, e4]; exact r
    · have hy : w1.2 - w2.1 < 0 := by
        by_contra hcon
        have := mul_nonneg hx (not_lt.mp hcon)
        linarith
      refine rec_of_quadruple hR n w1 w2 hn0 hn h1 h2 hlt w1.2 (-w2.1) w1.1 (-w2.2)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)))) ?_ (by linarith) (by ring) ?_
      · have e : w1.2 ^ 3 + (-w2.1) ^ 3 + w1.1 ^ 3 + (-w2.2) ^ 3
            = (w1.1 ^ 3 + w1.2 ^ 3) - (w2.1 ^ 3 + w2.2 ^ 3) := by ring
        rw [e, hc1, hc2]; ring
      · have e3 : w1.2 + -w2.1 = w1.2 - w2.1 := by ring
        have e4 : w1.1 + -w2.2 = w1.1 - w2.2 := by ring
        rw [e3, e4, rowProd_comm]; exact r

/-- Every quadruple on a row of the table has parameters of Proposition R (restating `propR`). -/
theorem onRow_params {A B Y0 Y1 Y2 Y3 : ℤ} (hA : 0 < A) (hAB : A < B) (hcop : IsCoprime A B)
    (h : OnRow A B Y0 Y1 Y2 Y3) :
    ∃ a' b' : Eis, Eis.norm a' = A ∧ Eis.norm b' = B ∧
      ∀ a b : Eis, Associated a a' → Associated b b' →
        ∃ (ε : ℤ) (e : Eis) (j H : ℤ) (c0 : Eis), RowParam A B Y0 Y1 Y2 Y3 a b ε e j H c0 := by
  obtain ⟨hc, hh, hh0, h01, h23⟩ := h
  exact propR hA hAB hcop hh0 h01 h23 hc

/-- **Cabtaxi(11) from the row solver and the count.** -/
theorem cabtaxi11_of_rows (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hrows : RowsSolved N11 6162136409 Rec) (hcount : CountClean N11 11 Rec) :
    IsCabtaxi 11 N11 :=
  cabtaxi11_of_scan Rec (scanComplete_of_rowsSolved hrows) hcount

/-- **Cabtaxi(12) from the row solver and the count** (search not yet run). -/
theorem cabtaxi12_of_rows (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)
    (hrows : RowsSolved N12 289433581691 Rec) (hcount : CountClean N12 12 Rec) :
    IsCabtaxi 12 N12 :=
  cabtaxi12_of_scan Rec (scanComplete_of_rowsSolved hrows) hcount

end Cab
