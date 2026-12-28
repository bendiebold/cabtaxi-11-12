import CabLean.Cap10Core

/-!
The 31 boxes of the ten-way cap certificate (generated from cert10.json, sha256 5ed5d3d9...).
Each `exact box_final ...` closes its side goals by `norm_num`: exact rational arithmetic, checked by the kernel.
-/
namespace Cab

theorem class1_u (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (6599/250000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have m := kernel_mono (1 - ρ) (1 - β) 1 (by linarith) (by linarith)
  have hG : G β ρ ≤ 1 + 3 * ρ ^ 2 := by
    unfold G
    nlinarith [m]
  have hu : (0 : ℚ) ≤ 1 + 3 * ρ ^ 2 := by positivity
  have h3 : G β ρ ^ 3 ≤ (1 + 3 * ρ ^ 2) ^ 3 := pow_le_pow_left₀ (G_nonneg β ρ) hG 3
  have he : (6599/250000 : ℚ) ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 := by norm_num
  have hk : 1 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
    have := mul_le_mul_of_nonneg_right he hu
    linarith
  have hu3 : (0 : ℚ) ≤ (1 + 3 * ρ ^ 2) ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_right hk hu3
  calc G β ρ ^ 3 ≤ (1 + 3 * ρ ^ 2) ^ 3 := h3
    _ = 1 * (1 + 3 * ρ ^ 2) ^ 3 := by ring
    _ ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) * (1 + 3 * ρ ^ 2) ^ 3 := this
    _ = 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by ring

theorem class2 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (513183/15625 : ℚ) ≤ ρ) (hM : ρ ≤ (135625769/1000000 : ℚ))
    (hl : (6599/250000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  rcases le_total ρ (34064821/1000000 : ℚ) with h1 | h1
  · exact box_final (87987/10000000 : ℚ) (6599/250000 : ℚ) β ρ (513183/15625 : ℚ) (34064821/1000000 : ℚ) (390473/1000000 : ℚ) (70872607076569/62500000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 h1 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (36320479/1000000 : ℚ) with h2 | h2
  · exact box_final (87987/10000000 : ℚ) (6599/250000 : ℚ) β ρ (34064821/1000000 : ℚ) (36320479/1000000 : ℚ) (400089/1000000 : ℚ) (12902744177521/10000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h1 h2 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (4071679/100000 : ℚ) with h3 | h3
  · exact box_final (87987/10000000 : ℚ) (6599/250000 : ℚ) β ρ (36320479/1000000 : ℚ) (4071679/100000 : ℚ) (417557/1000000 : ℚ) (1624028180388289/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h2 h3 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (50202987/1000000 : ℚ) with h4 | h4
  · exact box_final (87987/10000000 : ℚ) (6599/250000 : ℚ) β ρ (4071679/100000 : ℚ) (50202987/1000000 : ℚ) (225299/500000 : ℚ) (2475300211207321/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h3 h4 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (75509507/1000000 : ℚ) with h5 | h5
  · exact box_final (87987/10000000 : ℚ) (6599/250000 : ℚ) β ρ (50202987/1000000 : ℚ) (75509507/1000000 : ℚ) (64763/125000 : ℚ) (5623710523908409/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h4 h5 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  exact box_final (87987/10000000 : ℚ) (6599/250000 : ℚ) β ρ (75509507/1000000 : ℚ) (135625769/1000000 : ℚ) (680123/1000000 : ℚ) (4552581843589329/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h5 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class2_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (169/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (6599/250000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (6599/250000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (513183/15625 : ℚ) ≤ ρ := by
    by_contra hc
    have hc' : ρ < (513183/15625 : ℚ) := not_le.mp hc
    have hsq : ρ ^ 2 < (513183/15625 : ℚ) ^ 2 := by nlinarith
    have hn : (169/2500 : ℚ) ^ 3 * (1 + 3 * (513183/15625 : ℚ) ^ 2) ≤ 1 := by norm_num
    have hmul : (169/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < (169/2500 : ℚ) ^ 3 * (1 + 3 * (513183/15625 : ℚ) ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  have hM : ρ ≤ (135625769/1000000 : ℚ) := by
    by_contra hc
    have hc' : (135625769/1000000 : ℚ) < ρ := not_le.mp hc
    have hsq : (135625769/1000000 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (6599/250000 : ℚ) ^ 3 * (1 + 3 * (135625769/1000000 : ℚ) ^ 2) := by norm_num
    have hmul : (6599/250000 : ℚ) ^ 3 * (1 + 3 * (135625769/1000000 : ℚ) ^ 2) < (6599/250000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class2 β ρ hβ hβ1 h0 hM hl

theorem class3 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (1297311/100000 : ℚ) ≤ ρ) (hM : ρ ≤ (528808/15625 : ℚ))
    (hl : (169/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  rcases le_total ρ (3361179/250000 : ℚ) with h1 | h1
  · exact box_final (87987/10000000 : ℚ) (169/2500 : ℚ) β ρ (1297311/100000 : ℚ) (3361179/250000 : ℚ) (107729/200000 : ℚ) (166566668657041/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 h1 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (14477213/1000000 : ℚ) with h2 | h2
  · exact box_final (87987/10000000 : ℚ) (169/2500 : ℚ) β ρ (3361179/250000 : ℚ) (14477213/1000000 : ℚ) (137899/250000 : ℚ) (193922808830689/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h1 h2 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (2120583/125000 : ℚ) with h3 | h3
  · exact box_final (87987/10000000 : ℚ) (169/2500 : ℚ) β ρ (14477213/1000000 : ℚ) (2120583/125000 : ℚ) (289719/500000 : ℚ) (67118907767769/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h2 h3 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (24549053/1000000 : ℚ) with h4 | h4
  · exact box_final (87987/10000000 : ℚ) (169/2500 : ℚ) β ρ (2120583/125000 : ℚ) (24549053/1000000 : ℚ) (643949/1000000 : ℚ) (2232242176761/3906250000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h3 h4 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  exact box_final (87987/10000000 : ℚ) (169/2500 : ℚ) β ρ (24549053/1000000 : ℚ) (528808/15625 : ℚ) (823677/1000000 : ℚ) (43612908456049/40000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h4 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class3_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (251/2000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (169/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (169/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (1297311/100000 : ℚ) ≤ ρ := by
    by_contra hc
    have hc' : ρ < (1297311/100000 : ℚ) := not_le.mp hc
    have hsq : ρ ^ 2 < (1297311/100000 : ℚ) ^ 2 := by nlinarith
    have hn : (251/2000 : ℚ) ^ 3 * (1 + 3 * (1297311/100000 : ℚ) ^ 2) ≤ 1 := by norm_num
    have hmul : (251/2000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < (251/2000 : ℚ) ^ 3 * (1 + 3 * (1297311/100000 : ℚ) ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  have hM : ρ ≤ (528808/15625 : ℚ) := by
    by_contra hc
    have hc' : (528808/15625 : ℚ) < ρ := not_le.mp hc
    have hsq : (528808/15625 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (169/2500 : ℚ) ^ 3 * (1 + 3 * (528808/15625 : ℚ) ^ 2) := by norm_num
    have hmul : (169/2500 : ℚ) ^ 3 * (1 + 3 * (528808/15625 : ℚ) ^ 2) < (169/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class3 β ρ hβ hβ1 h0 hM hl

theorem class4 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (3112771/500000 : ℚ) ≤ ρ) (hM : ρ ≤ (1347007/100000 : ℚ))
    (hl : (251/2000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  rcases le_total ρ (1287323/200000 : ℚ) with h1 | h1
  · exact box_final (87987/10000000 : ℚ) (251/2000 : ℚ) β ρ (3112771/500000 : ℚ) (1287323/200000 : ℚ) (153573/250000 : ℚ) (33899445116329/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 h1 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (6937661/1000000 : ℚ) with h2 | h2
  · exact box_final (87987/10000000 : ℚ) (251/2000 : ℚ) β ρ (1287323/200000 : ℚ) (6937661/1000000 : ℚ) (39249/62500 : ℚ) (39812023844329/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h1 h2 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (129436/15625 : ℚ) with h3 | h3
  · exact box_final (87987/10000000 : ℚ) (251/2000 : ℚ) β ρ (6937661/1000000 : ℚ) (129436/15625 : ℚ) (659921/1000000 : ℚ) (58125116784289/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h2 h3 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  exact box_final (87987/10000000 : ℚ) (251/2000 : ℚ) β ρ (129436/15625 : ℚ) (1347007/100000 : ℚ) (185559/250000 : ℚ) (40499439582889/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h3 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class4_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (2043/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (251/2000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (251/2000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (3112771/500000 : ℚ) ≤ ρ := by
    by_contra hc
    have hc' : ρ < (3112771/500000 : ℚ) := not_le.mp hc
    have hsq : ρ ^ 2 < (3112771/500000 : ℚ) ^ 2 := by nlinarith
    have hn : (2043/10000 : ℚ) ^ 3 * (1 + 3 * (3112771/500000 : ℚ) ^ 2) ≤ 1 := by norm_num
    have hmul : (2043/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < (2043/10000 : ℚ) ^ 3 * (1 + 3 * (3112771/500000 : ℚ) ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  have hM : ρ ≤ (1347007/100000 : ℚ) := by
    by_contra hc
    have hc' : (1347007/100000 : ℚ) < ρ := not_le.mp hc
    have hsq : (1347007/100000 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (251/2000 : ℚ) ^ 3 * (1 + 3 * (1347007/100000 : ℚ) ^ 2) := by norm_num
    have hmul : (251/2000 : ℚ) ^ 3 * (1 + 3 * (1347007/100000 : ℚ) ^ 2) < (251/2000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class4 β ρ hβ hβ1 h0 hM hl

theorem class5 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (799233/250000 : ℚ) ≤ ρ) (hM : ρ ≤ (3612771/500000 : ℚ))
    (hl : (2043/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  rcases le_total ρ (32927/10000 : ℚ) with h1 | h1
  · exact box_final (87987/10000000 : ℚ) (2043/10000 : ℚ) β ρ (799233/250000 : ℚ) (32927/10000 : ℚ) (323157/500000 : ℚ) (1750839715249/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 h1 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (1754997/500000 : ℚ) with h2 | h2
  · exact box_final (87987/10000000 : ℚ) (2043/10000 : ℚ) β ρ (32927/10000 : ℚ) (1754997/500000 : ℚ) (16469/25000 : ℚ) (2032383830689/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h1 h2 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (4062499/1000000 : ℚ) with h3 | h3
  · exact box_final (87987/10000000 : ℚ) (2043/10000 : ℚ) β ρ (1754997/500000 : ℚ) (4062499/1000000 : ℚ) (686611/1000000 : ℚ) (44518046049/3906250000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h2 h3 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (299467/50000 : ℚ) with h4 | h4
  · exact box_final (87987/10000000 : ℚ) (2043/10000 : ℚ) β ρ (4062499/1000000 : ℚ) (299467/50000 : ℚ) (377603/500000 : ℚ) (6849039682489/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h3 h4 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  exact box_final (87987/10000000 : ℚ) (2043/10000 : ℚ) β ρ (299467/50000 : ℚ) (3612771/500000 : ℚ) (487383/500000 : ℚ) (610503134409/15625000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h4 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class5_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (3161/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (2043/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (2043/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (799233/250000 : ℚ) ≤ ρ := by
    by_contra hc
    have hc' : ρ < (799233/250000 : ℚ) := not_le.mp hc
    have hsq : ρ ^ 2 < (799233/250000 : ℚ) ^ 2 := by nlinarith
    have hn : (3161/10000 : ℚ) ^ 3 * (1 + 3 * (799233/250000 : ℚ) ^ 2) ≤ 1 := by norm_num
    have hmul : (3161/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < (3161/10000 : ℚ) ^ 3 * (1 + 3 * (799233/250000 : ℚ) ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  have hM : ρ ≤ (3612771/500000 : ℚ) := by
    by_contra hc
    have hc' : (3612771/500000 : ℚ) < ρ := not_le.mp hc
    have hsq : (3612771/500000 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (2043/10000 : ℚ) ^ 3 * (1 + 3 * (3612771/500000 : ℚ) ^ 2) := by norm_num
    have hmul : (2043/10000 : ℚ) ^ 3 * (1 + 3 * (3612771/500000 : ℚ) ^ 2) < (2043/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class5 β ρ hβ hβ1 h0 hM hl

theorem class6 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (710807/500000 : ℚ) ≤ ρ) (hM : ρ ≤ (1049233/250000 : ℚ))
    (hl : (3161/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  rcases le_total ρ (727021/500000 : ℚ) with h1 | h1
  · exact box_final (87987/10000000 : ℚ) (3161/10000 : ℚ) β ρ (710807/500000 : ℚ) (727021/500000 : ℚ) (151621/250000 : ℚ) (179588640841/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 h1 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (1505971/1000000 : ℚ) with h2 | h2
  · exact box_final (87987/10000000 : ℚ) (3161/10000 : ℚ) β ρ (727021/500000 : ℚ) (1505971/1000000 : ℚ) (153597/250000 : ℚ) (794920245889/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h1 h2 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (796321/500000 : ℚ) with h3 | h3
  · exact box_final (87987/10000000 : ℚ) (3161/10000 : ℚ) β ρ (1505971/1000000 : ℚ) (796321/500000 : ℚ) (62699/100000 : ℚ) (58280236569/62500000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h2 h3 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (1748209/1000000 : ℚ) with h4 | h4
  · exact box_final (87987/10000000 : ℚ) (3161/10000 : ℚ) β ρ (796321/500000 : ℚ) (1748209/1000000 : ℚ) (80983/125000 : ℚ) (48430364761/40000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h3 h4 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (206983/100000 : ℚ) with h5 | h5
  · exact box_final (87987/10000000 : ℚ) (3161/10000 : ℚ) β ρ (1748209/1000000 : ℚ) (206983/100000 : ℚ) (27393/40000 : ℚ) (76729554001/40000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h4 h5 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  rcases le_total ρ (1500673/500000 : ℚ) with h6 | h6
  · exact box_final (87987/10000000 : ℚ) (3161/10000 : ℚ) β ρ (206983/100000 : ℚ) (1500673/500000 : ℚ) (379581/500000 : ℚ) (78552954529/15625000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h5 h6 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  exact box_final (87987/10000000 : ℚ) (3161/10000 : ℚ) β ρ (1500673/500000 : ℚ) (1049233/250000 : ℚ) (480071/500000 : ℚ) (104768095041/10000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h6 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class6_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (1303/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (3161/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (3161/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (710807/500000 : ℚ) ≤ ρ := by
    by_contra hc
    have hc' : ρ < (710807/500000 : ℚ) := not_le.mp hc
    have hsq : ρ ^ 2 < (710807/500000 : ℚ) ^ 2 := by nlinarith
    have hn : (1303/2500 : ℚ) ^ 3 * (1 + 3 * (710807/500000 : ℚ) ^ 2) ≤ 1 := by norm_num
    have hmul : (1303/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < (1303/2500 : ℚ) ^ 3 * (1 + 3 * (710807/500000 : ℚ) ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  have hM : ρ ≤ (1049233/250000 : ℚ) := by
    by_contra hc
    have hc' : (1049233/250000 : ℚ) < ρ := not_le.mp hc
    have hsq : (1049233/250000 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (3161/10000 : ℚ) ^ 3 * (1 + 3 * (1049233/250000 : ℚ) ^ 2) := by norm_num
    have hmul : (3161/10000 : ℚ) ^ 3 * (1 + 3 * (1049233/250000 : ℚ) ^ 2) < (3161/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class6 β ρ hβ hβ1 h0 hM hl

theorem class7 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (413461/1000000 : ℚ) ≤ ρ) (hM : ρ ≤ (92709/62500 : ℚ))
    (hl : (1303/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  rcases le_total ρ (800629/1000000 : ℚ) with h1 | h1
  · exact box_final (87987/10000000 : ℚ) (1303/2500 : ℚ) β ρ (413461/1000000 : ℚ) (800629/1000000 : ℚ) (598323/1000000 : ℚ) (10231929409/250000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 h1 hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)
  exact box_final (87987/10000000 : ℚ) (1303/2500 : ℚ) β ρ (800629/1000000 : ℚ) (92709/62500 : ℚ) (149043/200000 : ℚ) (544834420641/1000000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h1 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class7_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (8711/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (1303/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (1303/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (413461/1000000 : ℚ) ≤ ρ := by
    by_contra hc
    have hc' : ρ < (413461/1000000 : ℚ) := not_le.mp hc
    have hsq : ρ ^ 2 < (413461/1000000 : ℚ) ^ 2 := by nlinarith
    have hn : (8711/10000 : ℚ) ^ 3 * (1 + 3 * (413461/1000000 : ℚ) ^ 2) ≤ 1 := by norm_num
    have hmul : (8711/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < (8711/10000 : ℚ) ^ 3 * (1 + 3 * (413461/1000000 : ℚ) ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  have hM : ρ ≤ (92709/62500 : ℚ) := by
    by_contra hc
    have hc' : (92709/62500 : ℚ) < ρ := not_le.mp hc
    have hsq : (92709/62500 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (1303/2500 : ℚ) ^ 3 * (1 + 3 * (92709/62500 : ℚ) ^ 2) := by norm_num
    have hmul : (1303/2500 : ℚ) ^ 3 * (1 + 3 * (92709/62500 : ℚ) ^ 2) < (1303/2500 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class7 β ρ hβ hβ1 h0 hM hl

theorem class8 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (107031/1000000 : ℚ) ≤ ρ) (hM : ρ ≤ (1413461/1000000 : ℚ))
    (hl : (8711/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  exact box_final (87987/10000000 : ℚ) (8711/10000 : ℚ) β ρ (107031/1000000 : ℚ) (1413461/1000000 : ℚ) (440483/500000 : ℚ) (23959015369/40000000000 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class8_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (618/625 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (8711/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (8711/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (107031/1000000 : ℚ) ≤ ρ := by
    by_contra hc
    have hc' : ρ < (107031/1000000 : ℚ) := not_le.mp hc
    have hsq : ρ ^ 2 < (107031/1000000 : ℚ) ^ 2 := by nlinarith
    have hn : (618/625 : ℚ) ^ 3 * (1 + 3 * (107031/1000000 : ℚ) ^ 2) ≤ 1 := by norm_num
    have hmul : (618/625 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < (618/625 : ℚ) ^ 3 * (1 + 3 * (107031/1000000 : ℚ) ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  have hM : ρ ≤ (1413461/1000000 : ℚ) := by
    by_contra hc
    have hc' : (1413461/1000000 : ℚ) < ρ := not_le.mp hc
    have hsq : (1413461/1000000 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (8711/10000 : ℚ) ^ 3 * (1 + 3 * (1413461/1000000 : ℚ) ^ 2) := by norm_num
    have hmul : (8711/10000 : ℚ) ^ 3 * (1 + 3 * (1413461/1000000 : ℚ) ^ 2) < (8711/10000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class8 β ρ hβ hβ1 h0 hM hl

theorem class9 (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : (0 : ℚ) ≤ ρ) (hM : ρ ≤ (1107031/1000000 : ℚ))
    (hl : (618/625 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  exact box_final (87987/10000000 : ℚ) (618/625 : ℚ) β ρ (0 : ℚ) (1107031/1000000 : ℚ) (618/625 : ℚ) (381924/390625 : ℚ) (by norm_num) (by norm_num) (by norm_num) h0 hM hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)

theorem class9_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ (1 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : (618/625 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : (618/625 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * (87987/10000000 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have h0 : (0 : ℚ) ≤ ρ := hρ
  have hM : ρ ≤ (1107031/1000000 : ℚ) := by
    by_contra hc
    have hc' : (1107031/1000000 : ℚ) < ρ := not_le.mp hc
    have hsq : (1107031/1000000 : ℚ) ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ (618/625 : ℚ) ^ 3 * (1 + 3 * (1107031/1000000 : ℚ) ^ 2) := by norm_num
    have hmul : (618/625 : ℚ) ^ 3 * (1 + 3 * (1107031/1000000 : ℚ) ^ 2) < (618/625 : ℚ) ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class9 β ρ hβ hβ1 h0 hM hl

end Cab
