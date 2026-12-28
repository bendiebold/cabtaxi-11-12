#!/usr/bin/env python3
"""Write CabLean/Cert37.lean from the list of numbers with ten or more ways.

usage: gen_lean_cert37.py cert37.json out.lean

cert37.json is a list of [n, [[x, y], ...]] in increasing n: every number up to N11 with ten
or more ways, each with all of its ways. Every way is first checked here in exact integers,
then written as a Lean statement that the Lean kernel checks again.
"""
import json
import sys


def main():
    src, out = sys.argv[1], sys.argv[2]
    cert = json.load(open(src))
    rows = []
    for n, ways in cert:
        n = int(n)
        ways = [(int(x), int(y)) for x, y in ways]
        assert len(set(ways)) == len(ways)
        for x, y in ways:
            assert x ** 3 + y ** 3 == n and x + y > 0 and x >= y, (n, x, y)
        rows.append((n, ways))
    assert [n for n, _ in rows] == sorted(n for n, _ in rows)
    k = len(rows)
    L = []
    L.append("import CabLean.Top")
    L.append("")
    L.append("/-!")
    L.append("The %d numbers up to N11 with ten or more ways, each with its ways (file certificate_m11_10plus.json)." % k)
    L.append("")
    L.append("`tenway_k`               : the k-th number has the listed ways (36 numbers with ten, and N11 with eleven).")
    L.append("`list37_hasWays`         : every number of the list has at least ten ways.")
    L.append("`ten_way_list_complete`  : under the scan and count assumptions, a positive n ≤ N11 has ten ways")
    L.append("                           exactly when it is in the list.")
    L.append("Generated from the certificate; every way is checked by the kernel (integer arithmetic).")
    L.append("-/")
    L.append("set_option linter.style.longLine false")
    L.append("")
    L.append("namespace Cab")
    L.append("")
    for i, (n, ways) in enumerate(rows, 1):
        r = len(ways)
        lst = ", ".join("(%d, %d)" % w for w in ways)
        L.append("theorem tenway_%d : HasWays %d %d := by" % (i, n, r))
        L.append("  refine hasWays_of_list %d [%s] ?_ (by decide)" % (n, lst))
        L.append("  intro p hp")
        L.append("  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp")
        L.append("  rcases hp with %s <;> subst h <;> simp only [IsWayC] <;> norm_num" % " | ".join(["h"] * r))
        L.append("")
    L.append("/-- The numbers up to N11 with ten or more ways, in increasing order. -/")
    L.append("def list37 : List ℤ :=")
    for i, (n, _) in enumerate(rows):
        L.append("  %s%d%s" % ("[" if i == 0 else " ", n, "]" if i == k - 1 else ","))
    L.append("")
    L.append("theorem list37_length : list37.length = %d := by rfl" % k)
    L.append("")
    L.append("theorem hasWays_mono {n : ℤ} {r s : ℕ} (h : HasWays n r) (hs : s ≤ r) : HasWays n s := by")
    L.append("  obtain ⟨W, hW, hc⟩ := h")
    L.append("  exact ⟨W, hW, le_trans hs hc⟩")
    L.append("")
    hs = " | ".join(["h"] * k)
    L.append("theorem list37_hasWays : ∀ n ∈ list37, HasWays n 10 := by")
    L.append("  intro n hn")
    L.append("  simp only [list37, List.mem_cons, List.not_mem_nil, or_false] at hn")
    L.append("  rcases hn with %s <;> subst h" % hs)
    for i in range(1, k + 1):
        L.append("  · exact hasWays_mono tenway_%d (by norm_num)" % i)
    L.append("")
    L.append("theorem list37_le : ∀ n ∈ list37, 0 < n ∧ n ≤ N11 := by")
    L.append("  intro n hn")
    L.append("  simp only [list37, List.mem_cons, List.not_mem_nil, or_false] at hn")
    L.append("  rcases hn with %s <;> subst h <;> simp only [N11] <;> norm_num" % hs)
    L.append("")
    L.append("/-- **The complete list of ten-way numbers up to N11**, given the scan and the count. -/")
    L.append("theorem ten_way_list_complete (Rec : ℤ → ℤ × ℤ → ℤ × ℤ → Prop)")
    L.append("    (hscan : ScanComplete N11 6162136409 Rec)")
    L.append("    (hcount : ∀ n, 0 < n → n ≤ N11 → CoverTwo Rec n → HasWays n 10 → n ∈ list37) :")
    L.append("    ∀ n, 0 < n → n ≤ N11 → (HasWays n 10 ↔ n ∈ list37) := by")
    L.append("  intro n hn0 hn")
    L.append("  constructor")
    L.append("  · exact ten_ways_of_scan Rec hscan {m | m ∈ list37} hcount n hn0 hn")
    L.append("  · exact list37_hasWays n")
    L.append("")
    L.append("end Cab")
    open(out, "w").write("\n".join(L) + "\n")
    print("numbers:", k, "| ways checked:", sum(len(w) for _, w in rows))


if __name__ == "__main__":
    main()
