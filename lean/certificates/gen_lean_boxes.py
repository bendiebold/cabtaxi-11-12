import json, sys
from fractions import Fraction as Fr
c=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'cert10.json'))
Fb=Fr(c['Fb']); E=[Fr(e) for e in c['edges']]
def q(x):
    x=Fr(x)
    return "(%d/%d : ℚ)"%(x.numerator,x.denominator) if x.denominator!=1 else "(%d : ℚ)"%x.numerator
FB=q(Fb)
out=[]
out.append("import CabLean.Cap10Core\n")
out.append("/-!\nThe 31 boxes of the ten-way cap certificate (generated from cert10.json, sha256 5ed5d3d9...).\nEach `exact box_final ...` closes its side goals by `norm_num`: exact rational arithmetic, checked by the kernel.\n-/\nnamespace Cab\n")
out.append(f"""theorem class1_u (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ {q(E[1])} ^ 3 * (1 + 3 * ρ ^ 2)) :
    G β ρ ^ 3 ≤ 27 * {FB} ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
  have m := kernel_mono (1 - ρ) (1 - β) 1 (by linarith) (by linarith)
  have hG : G β ρ ≤ 1 + 3 * ρ ^ 2 := by
    unfold G
    nlinarith [m]
  have hu : (0 : ℚ) ≤ 1 + 3 * ρ ^ 2 := by positivity
  have h3 : G β ρ ^ 3 ≤ (1 + 3 * ρ ^ 2) ^ 3 := pow_le_pow_left₀ (G_nonneg β ρ) hG 3
  have he : {q(E[1])} ^ 3 ≤ 27 * {FB} ^ 3 := by norm_num
  have hk : 1 ≤ 27 * {FB} ^ 3 * (1 + 3 * ρ ^ 2) := by
    have := mul_le_mul_of_nonneg_right he hu
    linarith
  have hu3 : (0 : ℚ) ≤ (1 + 3 * ρ ^ 2) ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_right hk hu3
  calc G β ρ ^ 3 ≤ (1 + 3 * ρ ^ 2) ^ 3 := h3
    _ = 1 * (1 + 3 * ρ ^ 2) ^ 3 := by ring
    _ ≤ 27 * {FB} ^ 3 * (1 + 3 * ρ ^ 2) * (1 + 3 * ρ ^ 2) ^ 3 := this
    _ = 27 * {FB} ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by ring
""")
for cl in c['classes']:
    k=cl['class']; l=Fr(cl['l']); h=Fr(cl['h'])
    B=[(Fr(a),Fr(b),Fr(b0)) for a,b,b0 in cl['boxes']]
    M=len(B); r=[B[0][0]]+[b[1] for b in B]
    out.append(f"""theorem class{k} (β ρ : ℚ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (h0 : {q(r[0])} ≤ ρ) (hM : ρ ≤ {q(r[M])})
    (hl : {q(l)} ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * {FB} ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by""")
    for i,(r0,r1,b0) in enumerate(B):
        W=max((b0-r0)**2,(b0-r1)**2)
        lo = "h0" if i==0 else f"h{i}"
        hi = "hM" if i==M-1 else f"h{i+1}"
        call=(f"box_final {FB} {q(l)} β ρ {q(r0)} {q(r1)} {q(b0)} {q(W)} (by norm_num) (by norm_num) (by norm_num) "
              f"{lo} {hi} hβ hβ1 (by norm_num) (by norm_num) hl (by norm_num) (by norm_num) (by norm_num)")
        if i<M-1:
            out.append(f"  rcases le_total ρ {q(r1)} with h{i+1} | h{i+1}")
            out.append(f"  · exact {call}")
        else:
            out.append(f"  exact {call}")
    out.append("")
    # wrapper in terms of u
    if r[0]==0:
        h0proof="  have h0 : (0 : ℚ) ≤ ρ := hρ"
    else:
        h0proof=f"""  have h0 : {q(r[0])} ≤ ρ := by
    by_contra hc
    have hc' : ρ < {q(r[0])} := not_le.mp hc
    have hsq : ρ ^ 2 < {q(r[0])} ^ 2 := by nlinarith
    have hn : {q(h)} ^ 3 * (1 + 3 * {q(r[0])} ^ 2) ≤ 1 := by norm_num
    have hmul : {q(h)} ^ 3 * (1 + 3 * ρ ^ 2) < {q(h)} ^ 3 * (1 + 3 * {q(r[0])} ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith"""
    out.append(f"""theorem class{k}_u (β ρ : ℚ) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hhi : 1 ≤ {q(h)} ^ 3 * (1 + 3 * ρ ^ 2)) (hlo : {q(l)} ^ 3 * (1 + 3 * ρ ^ 2) < 1)
    (hl : {q(l)} ^ 3 * (1 + 3 * ρ ^ 2) < β ^ 3) :
    G β ρ ^ 3 ≤ 27 * {FB} ^ 3 * (1 + 3 * ρ ^ 2) ^ 4 := by
{h0proof}
  have hM : ρ ≤ {q(r[M])} := by
    by_contra hc
    have hc' : {q(r[M])} < ρ := not_le.mp hc
    have hsq : {q(r[M])} ^ 2 < ρ ^ 2 := by nlinarith
    have hn : 1 ≤ {q(l)} ^ 3 * (1 + 3 * {q(r[M])} ^ 2) := by norm_num
    have hmul : {q(l)} ^ 3 * (1 + 3 * {q(r[M])} ^ 2) < {q(l)} ^ 3 * (1 + 3 * ρ ^ 2) := by
      apply mul_lt_mul_of_pos_left _ (by norm_num)
      linarith
    linarith
  exact class{k} β ρ hβ hβ1 h0 hM hl
""")
out.append("end Cab\n")
open((sys.argv[2] if len(sys.argv)>2 else 'CabLean')+'/Cap10Boxes.lean','w').write("\n".join(out))
print("lines",sum(x.count("\n")+1 for x in out))
