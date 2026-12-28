import CabLean
/-! `lake env lean CabLean/Check.lean` prints the axioms behind every headline theorem.
Each line should read: depends on axioms: [propext, Classical.choice, Quot.sound]. -/
-- the claim
#print axioms Cab.cabtaxi11_of_rows
#print axioms Cab.cabtaxi11_of_scan
#print axioms Cab.scanComplete_of_rowsSolved
#print axioms Cab.ten_way_list_complete
#print axioms Cab.cabtaxi12_of_rows
#print axioms Cab.cabtaxi12_of_scan
#print axioms Cab.hasWays_N11
#print axioms Cab.hasWays_N12
#print axioms Cab.list37_hasWays
-- the Cap Theorem
#print axioms Cab.cap_theorem
#print axioms Cab.pair_cap_exact
#print axioms Cab.cover_rows
#print axioms Cab.nine_cap_rows
#print axioms Cab.ten_cover_two_rows
#print axioms Cab.eleven_cover_three_rows
#print axioms Cab.eleven_cover_two_rows
#print axioms Cab.ten_cap_rows_12
#print axioms Cab.eleven_cover_two_rows_12
#print axioms Cab.twelve_cover_three_rows_12
-- the Row Theorem
#print axioms Cab.row_theorem
#print axioms Cab.row_theorem_sound
#print axioms Cab.propR
#print axioms Cab.RowParam.sound
#print axioms Cab.RowParam.H_dvd
#print axioms Cab.RowParam.ellipse
#print axioms Cab.RowParam.second
#print axioms Cab.Qu_pos
#print axioms Cab.RowParam.bound_e
#print axioms Cab.RowParam.bound_c0
#print axioms Cab.onRow_marked
-- the lattice tree of the Cabtaxi(12) search program
#print axioms Cab.nodeLat_anti
#print axioms Cab.child_iff
#print axioms Cab.gen_child_same
#print axioms Cab.gen_child_full
#print axioms Cab.gen_child_row_zero
#print axioms Cab.gen_child_row
#print axioms Cab.prune_branch
-- completeness by number of ways, the scaled-cover lemma, sums of two positive cubes
#print axioms Cab.coverTwo_of_ways
#print axioms Cab.ways_list_complete
#print axioms Cab.scaled_cover
#print axioms Cab.X7_cap
#print axioms Cab.X7_sharp
#print axioms Cab.no_seven_positive_ways
#print axioms Cab.taxicab7_gt_of_scan
-- numbers with 13 to 100 ways
#print axioms Cab.hasWays_of_check
#print axioms Cab.cand_hasWays
#print axioms Cab.cabtaxi_le_cand
