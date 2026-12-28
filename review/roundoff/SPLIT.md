# Checking the 810 split rows in the Cabtaxi(12) release

Run `python3 -B split_audit.py ../cabtaxi-11-12` on x86-64 Linux with GCC. The script verifies the source and plan hashes, compiles a temporary instrumented copy of `rs18.c`, runs the setup of every split row and stops at the entry to `lat_enum`. It leaves the release unchanged.

## Why the basis matters

A split worker visits only those lattice coordinates whose second index j has a particular residue modulo the number of parts. A change of basis across workers could put a point in a different residue class. A consistent basis is therefore important even if both bases generate the right lattice. The 810 split rows make up 5,598 parts. Each has A ≤ 679, B ≤ 1,369 and D ≤ 7,697,179,224.

The script also regenerates the packed plan and checks its hash against the driver. It independently enumerates the sector representatives of norms A and B, checks the full list of systems with signs, and checks the bounds, number of parts and system, lattice, empty and pruned counts against both release ledgers.

The script uses the production divisor tree and row setup in explicit-rows mode, bypassing the bitmap and cloud scheduler. For each system it independently lists the positive divisors H of D by trial division and checks the exact multiset of H values visited. It enables the release's `CHECKID` tests of lattice index and basis quotients. The script compares each output basis in order, including signs, and both quotient vectors against a separate integer implementation of both reduction passes. It also checks numerical margins so that the exact decisions apply to other builds under the model below.

## Arithmetic model

Assume standard binary round-to-nearest, ties to even, with 53 significant bits for double and 64 for long double. Operations use the declared precision, with correctly rounded arithmetic and no reassociation. Fused multiply-add contraction is permitted. The script checks the compile-time precisions, radix, evaluation method and the rounding mode. The platform must implement `nearbyint` using the active rounding mode and `roundl` with halfway values rounded away from zero. No claim is made for fast-math builds, altered x87 precision controls or platforms with different floating formats.

For a form f(x,y) = ax² + bxy + cy² the doubled inner product on vectors (x,y) and (z,w) is

    P = 2axz + b(xw + yz) + 2cyw.

Write F for a form value. Denote by A(F) the sum |ax²| + |bxy| + |cy²| and by A(P) the sum |2axz| + |bxw| + |byz| + |2cyw|. With p significant bits set u = 2⁻ᵖ.

The checker verifies the exact integer coefficients of both forms, with magnitudes below 2³⁴. In the second form it also checks that each component of the matrix L is below 2²⁰ in magnitude. Consequently the integer expressions converted before adding or subtracting D are exactly representable. Every vector component entering either comparison, including any trial update, is below 2¹⁶ in magnitude. Any product of two such components is below 2³² and a sum of two products is below 2³³. Even twice a coefficient times one component is below 2⁵¹. These bounds hold if a coefficient or a coordinate is zero.

If A(F) or A(P) is at most 2ᵖ then every operation evaluating the corresponding expression is exact. Each full monomial, and each intermediate sum of full monomials, is bounded by that absolute sum. The separate smaller bounds above cover partial products and the inner sum in P. In general, the path to each term contains at most four roundings. Distributing the rounding factors, the absolute error is at most

    ((1+u)⁴ − 1) A < 8u A.

Using fused operations only shortens these paths. All nonzero quantities in these operations are far from underflow and overflow. The integer reference uses signed 128-bit arithmetic with overflow trapping enabled. The 34-bit coefficients and 16-bit coordinates keep each absolute sum below 2⁶⁹. The reduction multipliers are checked below 2²⁰ in magnitude. Margin checks divide an integer error numerator by 2ᵖ with truncation, which is exact for testing a strict integer lower bound.

## Reduction decisions

The integer mirror orders by the exact form value, chooses the nearest integer to P/(2F) with the appropriate tie rule, and accepts an update only if it strictly shortens the second vector. Each positive F clears a 16u A(F) test even at double precision. For every length comparison either both values are exact or the script verifies

    |F₁ − F₂| > 16u (A(F₁) + A(F₂)).

Thus comparisons, including equality, have the same outcome. For a proposed multiplier q the distance to the nearest rounding boundary after multiplication by 2F is

    gap = F − |P − 2qF|.

At an exact half tie the script requires both P and F to be evaluated exactly. The quotient is an exactly representable half integer because |q| < 2²⁰. Otherwise the checker requires

    gap > 16u (A(P) + (2|q|+1) A(F)).

Indeed, for computed operands P′, F′ and relative division error δ with |δ| ≤ u, the rounded quotient equals P′(1+δ)/(2F′). The change in the numerator is bounded by 8u A(P) + u(1+8u) A(P), and the change in either boundary (2q±1)F is at most (2|q|+1)8u A(F). The displayed margin covers both effects. This handles near ties as well as ordinary steps.

All vector sizes and multipliers also clear the scanner's guards for using the first pass and applying the proposed update. By induction the exact and floating reductions take the same steps. The second pass checks the actual tie convention even for a tie where the proposed step is later rejected.

## Pruning and results

For every reduced first vector the script checks 2F < T, where the exact threshold at modulus m is 2 Cmax m or 6 B Cmax m, and A(F) < 2³⁰ F. At 64-bit precision this gives relative error below 2⁻³¹. The threshold products have at most two rounded multiplications with exact input factors. The branch thresholds use a modulus upper bound at least as large as m. The slack widens the allowable range. With the factor-of-two clearance no node here can be pruned on those comparisons.

All three builds on the review host agreed with the integer mirror. The results covered 7,240 systems, 639,632 ordered bases and zero empty or pruned nodes. There were 8,268 exact halfway cases in the first pass and 6,016 in the second. Every comparison was exact or separated by the tested margin.

This check addresses consistent basis selection on these split rows. It does not certify which binaries ran historically, systems outside the split rows, point enumeration, point filters, the execution of every part or the merge. The split-row setup result cannot be extrapolated to the larger coefficients encountered on unsplit rows.
