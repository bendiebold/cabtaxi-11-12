# Floating-point coverage in the Cabtaxi searches

**Question.** Could roundoff have excluded a representation required for Cabtaxi(11) or Cabtaxi(12)? The numerical tests can be checked without repeating either point search. The key is to bound the shortest vector at the moment the program stops reducing a basis. Even an inexact choice at a rounding boundary then leaves enough room for every required point.

## 1. Statement and scope

**Proposition.** For the two input ranges below, assume the arithmetic and execution conditions in this section. For every system required by the Row Theorem within the stated caps, the pruning rules and ellipse ranges retain every nonzero lattice point in the true ellipse up to simultaneous sign. Every such point reaching the final quadratic test passes it. The point screen retains every such point representing a solution in range. For split rows this conclusion uses the finite setup check in Section 7.

| Search | Upper limit $N$ | Row cap $K$ | $d_{\max}$ | Coordinate cap $C$ |
|:--|--:|--:|--:|--:|
| 11 | 261858398098545372249216 | 6162136409 | 101556759 | 295442266273 |
| 12 | 1796086752557922708257372544 | 289433581691 | 1929578421 | 24468256664218 |

The searches for Cabtaxi(11) used `search/rs14.c` and `rerun/rs17.c`. The search for Cabtaxi(12) used `prep12/scan/rs18.c`. The latter adds a residue-class selection to the numerical kernel of `rs17`. The source digests and run constants are checked by `check_bounds.py`. All references are to the release identified in Section 7.

**Arithmetic.** Assume binary round-to-nearest with ties to even, 53 significand bits for `double` and at least 64 for `long double`. Write $v=2^{-53}$ and $u=2^{-64}$. For each basic operation or square root, assume relative error at most $v$ in double precision or $u$ in extended precision, with exact zero preserved. Conversions and literals may incur up to twice the corresponding unit roundoff, with exact conversion when representable. Use the source evaluation order, allowing correctly rounded fused multiply-add. Assume no unsafe reassociation, exceptional arithmetic or silent loss of precision. Use ordinary floor and ceiling, `nearbyint` with ties to even and `roundl` with ties away from zero. Cube-root seeds only need to be in the safe range of the integer correction loops.

**Execution.** Assume the stated builds and positive caps, correct integer and control operations, successful completion, and the intended job settings. In particular the tree runs use the standard divisor walk and the split workers cover all assigned residues. Section 6 bounds the main integer intermediates where they interact with the numerical argument.

**Limit.** This is a conditional source-level proof of numerical coverage. The exact row and cap theorems, the discrete implementation, the execution history, merging and final counts are separate parts of the minimality claims. The companion scripts check scalar inequalities and finite setup data. No full search is run and no verification of compiled machine code in Lean is claimed.

\newpage

# 2. Error in the two quadratic forms

Let $A,d$ be positive integers with $Ad\le K$, $B=A+d$ and $r=B/d$. Then $B\le K+1$ and $r\le K+1$. Use the norm $n(x+y\omega)=x^2-xy+y^2$, with $\omega=(-1+\sqrt{-3})/2$. With $\operatorname{Tr}(w)=2\operatorname{Re}(w)$ and the row factors $n(a)=A$, $n(b)=B$ and $\varepsilon=\pm1$, put $D=3(B^3-A^3)$ and
$$
 L(e)=\sqrt{-3}\ \overline{Bbe+\varepsilon Aa\bar e},\qquad
 f_E(e)=2B^2n(e)+A\operatorname{Tr}(\varepsilon\bar a b e^2),\qquad
 f_C(z)=n(\operatorname{adj}(L)z)+D n(z).
$$
The release builds these forms in `process_row`. In the $n$ metric the two eigenvalues of $f_E$ are $2B^2(1\pm t)$ where $t=(A/B)^{3/2}$, by varying the phase of $e$. The singular values of $L$ are $\sqrt3(B^{3/2}\pm A^{3/2})$ by alignment and opposition of its two terms. The adjugate has the same two values interchanged since $|\det L|=D$. Squaring and adding $D$ gives $6B^3(1\pm t)$ for $f_C$.

**The coordinate correction.** Both ratios in that metric are at most $4r/3$. Indeed, for $z=\sqrt{A/B}$,
$$
 4(1-z^3)-3(1-z^2)(1+z^3)=(1-z)^2(1+2z+6z^2+3z^3)\ge0.
$$
The stored coordinates use a norm matrix with eigenvalues $1/2,3/2$. Thus the ordinary matrix $M$ of either form satisfies $\kappa_2(M)\le4r$. The comment in `rs18.c` needs this distinction. For $A=1,B=3,a=1,b=2+\omega,\varepsilon=1$, the stored polynomial is $21x^2-24xy+18y^2$. Its matrix ratio is $(39+\sqrt{585})/(39-\sqrt{585})>4.26$, exceeding $1.34r+1=3.01$.

**A bound that permits cancellation.** Treat $M$ as one positive form for E and as the two positive summands for C, before their separate casts. With $a_0=M_{11}$ and $c_0=M_{22}$, the bound $\sum_\ell |(M_\ell)_{12}|\le\sqrt{a_0c_0}$ for the summands $M_\ell$ holds by Cauchy-Schwarz. The sum of absolute values of all expanded terms of $x^T M y$ is at most
$$
 (\sqrt{a_0}|x_1|+\sqrt{c_0}|x_2|)(\sqrt{a_0}|y_1|+\sqrt{c_0}|y_2|)
 \le (4r+1)\sqrt{f(x)f(y)}.
$$
Here $\operatorname{tr}(M)/\lambda_{\min}(M)=1+\kappa_2(M)$. Each path in `fval` or `fdot2` divided by two has at most three conversions, one coefficient addition, three product or inner-sum operations and two outer sums. Powers of two scale exactly. Distributing the rounding factors over exact terms costs at most $(1+2u)^3(1+u)^6-1<13u$ per term.

**Numerical allowance.** Let $s$ be the stored slack. It is the rounded literal $10^{-6}$ in `rs14`, and the maximum computed from rounded operations on $10^{-6}$ and $4\cdot10^{-17}(1.34r+1)$ in `rs17/18`. Then $0.999\cdot10^{-6}\le s<1.56\cdot10^{-5}$. The bound $13u(4r+1)$ is below $0.018s$ for 11 and $0.06s$ for 12, allowing for literal rounding. For the adaptive case $(4r+1)/(1.34r+1)$ increases with $r$. Hence both norm and inner-product errors are bounded by $\eta\sqrt{f(x)f(y)}$, where $\eta=0.06s<10^{-6}$ and $y=x$ for a norm.

The conservative global ceilings are shown below. For 12 the comparison uses the slack of the **same row**, since the harder rows receive more slack.

| Search | Maximum $r$ used for the bound | Relative error in `fval` | Fraction of row slack |
|:--|--:|--:|--:|
| 11 | 6162136410 | $<1.738\cdot10^{-8}$ | $<1.8\%$ |
| 12 | 289433581692 | $<8.159\cdot10^{-7}$ | $<6\%$ |

\newpage

# 3. A certificate for pruning

The initial binary64 pass applies integral swaps and shears. These preserve the lattice whatever integer the division suggests. Only the **last** long-double reduction step needs a quantitative accuracy guarantee. This applies both to `lat_reduce` in `rs14` and to `red_pair` in the tree scanners.

For the returned basis let $a=f(g_1)$, $b=\langle g_1,g_2\rangle_f$, $c=f(g_2)$, $t=\sqrt{c/a}$ and $\rho=b/\sqrt{ac}$. Hats denote the values used in that step. The ordering $\hat a\le\hat c$ gives $t^2\ge(1-\eta)/(1+\eta)\ge1-2\eta$, so $1/t\le1+2\eta$. For $k$ the nearest integer to the computed quotient $\hat b/\hat a$, Section 2 gives
$$
 \left|\frac{k}{t}-\rho\right|\le\frac{1}{2t}
      +\frac{2\eta+u(1+\eta)}{1-\eta}
 \le \frac1{2t}+2.1\eta.
$$
This includes a half-integer tie. The routine returns if $k=0$ or if the trial vector fails to improve the computed second length. In either case
$$
 1-\rho^2+(k/t-\rho)^2
 =\frac{f(g_2-kg_1)}{c}\ge\frac{1-\eta}{1+\eta}.
$$
Consequently $\rho^2\le 2\eta+(1/2+3.1\eta)^2$ and $|\rho|\le1/2+6\eta<0.51$.

**Shortest-vector bound.** Write $F=f(ig_1+jg_2)$. If $i,j$ are both nonzero integers,
$$
 F\ge (1-|\rho|)(ai^2+cj^2)
 \ge (1/2-6\eta)(2-2\eta)a\ge(1-13\eta)a.
$$
On either axis the same bound follows from $t^2\ge1-2\eta$. For any freshly evaluated first squared length $a'$ the shortest nonzero squared length $\lambda$ therefore satisfies
$$
 \boxed{\ \lambda \ge (1-14\eta)a'=(1-0.84s)a'.\ }
$$
No assumption that the returned basis is exactly reduced was used.

**Applying the bound.** Let $T$ be the exact threshold for the current modulus, or the threshold at `top`, which bounds even the largest modulus in a branch. The computed left side $a'(1-s)$ is at most $(1-0.99s)a'$, including rounding. The right side $U$ is between $(1+0.99s)T$ and $(1+1.01s)T$. The integer factors $6,B,C,m$ are individually exact, with at most two nontrivial product roundings before the slack. Even six operations cost less than $0.01s$.

If a point fits, the left side cannot exceed $\lambda\le T$. In `walk17` each descendant lies in the parent lattice and its modulus is at most `top`, the current product times all eligible remaining factors capped by the modulus limit. The threshold grows linearly with the modulus. The same argument therefore protects both tree comparisons, `visit17` and the repeated check in `lat_enum`.

**Why the bound does not accumulate.** Each accepted swap or shear creates another integer basis of exactly the same lattice. Each form evaluation uses its current integer vectors as fresh inputs. Even if two implementations reach different terminal bases on an unsplit job, the inequality for $\lambda$ holds independently for each. No factor equal to the number of iterations, lattices or jobs enters this estimate.

\newpage

# 4. No lost points at the ellipse boundary

Use $a',b',c'$ for the stored Gram entries in `lat_enum`, taking $b'=$ `T12`$/2$. Here $F$ is the true form and $F'=a'i^2+2b'ij+c'j^2$ is the exact polynomial with those stored coefficients. For $(i,j)\ne(0,0)$, Section 3 implies
$$
 |F'-F|\le\eta(\sqrt a|i|+\sqrt c|j|)^2
 \le\frac{2\eta}{1-0.51}F < 0.25sF.
$$
The absolute sum in a final polynomial evaluation is bounded by $(1+\rho_*)/(1-\rho_*)$ times $F'$, where $\rho_* = |b'|/\sqrt{a'c'}$. This follows by bounding $2|b'ij|$ by $\rho_*(a'i^2+c'j^2)$. The stored correlation is at most $(0.51+\eta)/(1-\eta)<0.52$ in absolute value. For every $F\le T$ the stored enlarged threshold $U=$ `Tm` thus satisfies
$$
 \boxed{\ F'\le(1+0.25s)T \le (1-0.70s)U.\ }
$$

**Row selection.** Complete the square using $h=c'-b'^2/a'$, $z=-jb'/a'$ and $R=\sqrt{U/a'}$. Then $F'=a'(i-z)^2+j^2h$. In particular $h\ge(1-0.52^2)c'$. With $\gamma_m(w)=mw/(1-mw)$ the relative error in `DISC` as an approximation to $4a'h$ is bounded by
$$
 \gamma_2(u)\frac{1+0.52^2}{1-0.52^2}<10u.
$$
For $mw<1$, distributing the errors along a path gives $(1+w)^m-1\le\gamma_m(w)$. Put $\tau=10^{-13}$. The argument of the square root for `jmax` differs from $U/h$ by a factor $(1+\delta_1)(1+\delta_2)/(1+\delta_D)$ with $|\delta_1|,|\delta_2|\le u$, $|\delta_D|<10u$. The computed root is within $\tau$ relatively of $\sqrt{U/h}$, whereas $j^2h\le(1-0.70s)U$. Taking the floor and adding one includes every necessary $j\ge0$.

**Endpoints, including the fast path.** At a necessary $j$, $|z|\le0.62R$. Let $w$ be the computed half-width before adding 1 or 2 and $z_c$ the computed center. Both paths satisfy
$$
 |z_c-z|\le\tau R,\qquad
 \left|w^2-\frac{U-j^2h}{a'}\right|\le\tau R^2 .
$$
To see the second bound, distribute the final subtraction error over **both** terms of the remainder. Before clipping, the squared width is $[U(1+\delta_1)-j^2h(1+\delta_2)]/a'$ whenever the remainder is nonnegative. Each term has at most one discriminant error below $10u<v$, three casts costing at most $2v$ each, three divisions or reciprocal operations, four products, one subtraction and the square-root error twice. This is less than 64 unit errors at precision $v$. The same budget bounds the two terms of the remainder before division by $a'$ and the center calculation. Since $j^2h\le U$, even $3\gamma_{64}(v)<\tau$. The positive gap $0.70sU$ prevents negative clipping on required rows.

Thus $w^2\ge(i-z)^2+(0.70s-\tau)R^2$. The guard gives $R<10^9+1$ and $w\le1.01R$. Center, padding and final endpoint rounding together cost less than $10\tau(R+2)<0.002$. Both padding choices cover this. The integer endpoints include $i$, even with inward ceiling and floor. The half-plane restriction chooses one of two simultaneous signs.

For required points $|i|\le1.62R<2^{31}$ and $0\le j\le$ `jmax` $<2^{31}$ by the guards, so the integer casts are exact. Finally, evaluating `q` costs at most $\gamma_4(u)(1+0.52)/(1-0.52)<0.001s$ relatively. Hence every required point reaching the comparison passes it, including equality at $F=T$.

\newpage

# 5. From a signed-cube pair to the point screen

**Coordinate bound.** For $x^3+y^3=n>0$ with $x\ge y$, one has $x\ge|y|$ and $y\ge1-x$. Therefore $n\ge3(x-1/2)^2+1/4$. The code takes $C=\lfloor 1/2+\sqrt{N/3}\rfloor+2$. For each input, rational squaring puts the argument of the floor more than $0.001$ from either adjacent integer, and $20uC<0.001$. Thus the computed $C$ in Section 1 is exact and sufficient.

**Other bounds.** The drivers pass $K$ explicitly, so the fallback using `powl` is inactive. The square-root bound for the trial-prime table adds two, exceeding the rounding error. The bitmap builders also check their upper bound by integer squaring. In `rs14` the direct norm generator corrects its two square roots by integer comparisons. In the tree code the divisor split corrects $\lfloor\sqrt D\rfloor$ by squaring. The scanners correct $d_{\max}$ by cubing. Scale limits in `rs17/18` and integer roots in the counting programs similarly use integer corrections. Those seeds require no last-bit guarantee.

**Which ellipse must contain the solution?** The Row Theorem gives $\alpha=\ell b z e$, $\beta=\ell\varepsilon a z\bar e$, $L(e)=Hz$ and $J=D/H$, with primitive $e,z$ and integer $\ell\ne0$. Strip the common factor $\ell$ from the four coordinates. For the resulting $Y$, the theorem gives
$$
 f_E(e)=H|Y_0-Y_1|\le 2CH,\qquad
 H^2 n(z)+D n(e)=3B f_E(e).
$$
Also $\operatorname{adj}(L)z=\pm J e$, so $f_C(z)=(3BJ/H) f_E(e)\le6BCJ$. These give exactly the two thresholds $T$ for $m=H$ or $m=J$. Negating both $e,z$ leaves their products unchanged. This justifies choosing $j>0$ or $j=0,\ i\ge1$ in lattice coordinates, independently of the integer scale $\ell$.

**The sum filter.** Some pairing of $Y_0$ with one of the other three entries has $|Y_0+Y_k|\le d_{\max}=\lfloor(4N)^{1/3}\rfloor$ since $4|x^3+y^3|=|x+y|((x+y)^2+3(x-y)^2)$. Removing a scale can only lower this sum. The three signed sums are quadratic in $i,j$ by bilinearity. The unsigned second differences evaluate them modulo $2^{64}$. Adding $d_{\max}$ to a valid residue gives a residue in $[0,2d_{\max}]$, so the prefilter cannot discard the solution.

**The binary64 screen.** For the normalized pair, $n(\alpha/\ell)=Y_0^2-Y_0Y_1+Y_1^2\le3C^2$, and likewise for $\beta/\ell$. Use $\sqrt3 C$ for the complex magnitude in place of the comment's $1.2C$. Every nonzero Eisenstein integer has magnitude at least one, so each partial product has magnitude at most $\sqrt3 C$. Each coordinate of a factor $w$, including its conjugate, is bounded by $2|w|/\sqrt3$. Every partial sum in a multiplication has at most three terms, each bounded by $4/3$ times the product magnitude. Consequently
$$
 4\sqrt3\,C<2^{48}<2^{53}.
$$
The products, coordinates and pairwise sums and differences are exact in binary64 for a genuine point. The later cubic screen evaluates $p(p^2+3t^2)$ with $p=|Y_0+Y_k|$, $t=Y_0-Y_k$. Its nonnegative terms give relative error at most $\gamma_4(v)$ for a nonzero result, well within the $10^{-9}$ allowance even after converting $N$ and evaluating the cutoff. Zero is exact. The primitive factors pass the two gcd tests. Any further coordinate gcd removed in `emit` just increases the positive scale needed to reproduce the pair. The later integer checks remain responsible for accepting a record.

\newpage

# 6. Range checks at the arithmetic interfaces

These estimates guard against confusing a floating-point argument with the effects of an overflowing integer update. They concern the numerical kernel, leaving the rest of the integer implementation as a separate premise.

**Row matrices.** From $Ad\le K$ and $d\le d_{\max}$,
$$
 D=9A^2d+9Ad^2+3d^3\le9K^2+9Kd_{\max}+3d_{\max}^3<2^{96}.
$$
Then $m\le\sqrt D<2^{48}$. Each entry of $L$ and its adjugate has absolute value at most $M_0=4B^{3/2}$, by applying $L$ to each unit column and using the coordinate bound. The C coefficient numerators fit since $6M_0^2+D<2^{127}$. The E coefficients have magnitude at most $6B^2$.

**Reduced bases.** Let $\lambda_-,\lambda_+$ be the ordinary eigenvalues of the form. The lattice contains $m$ times each coordinate axis vector. At least one of those vectors is independent of $g_1$ and hence has a nonzero integer $j$. Completing the square gives $(1-\rho^2)c\le m^2\lambda_+$. The ordering in Section 3 then bounds both returned lengths $\sqrt{f(g)}$ by $1.18m\sqrt{\lambda_+}$.

For a tree child of modulus $mp$, the factors $p$ and the combination $g_2+s_0g_1$ with $|s_0|\le p/2$ increase the maximum length by at most $p$. In `red_pair` the maximum stored squared length never increases within each pass. The preliminary form error is below $15v(4r+1)<0.002$ by Section 2 with an extra cast. Allowing both passes gives lengths below $1.2m\sqrt{\lambda_+}$ at retained states, also at the root. Thus basis coordinates are below $1.2m\sqrt{4r}<2^{69}$ and quotients below $2.4M_0\sqrt{4r}<2^{81}$. Accepted quotient shear products equal differences of such quotients. The initial double pass also guards trial coordinates and multipliers. In the final pass the quotient bound in Section 3 gives $|k|\le1.51t$, so trial products and subtractions fit signed 128 bits.

In `rs14` at size 11, `lat_basis` starts with coordinates at most $2m^2$ by its reduced residues and Bézout coefficients ($m_1t_0$ divides $m$). Its double pass leaves these unchanged or below $2^{62}$ in magnitude. Even allowing different rounding on reevaluation, the maximum true squared length grows by at most $[(1+\eta)/(1-\eta)]^{200000}<2$, by $(1+x)^n\le 1/(1-nx)$ for $0\le nx<1$. With $b_0=\max(2m^2,2^{62})$, each retained coordinate is bounded by $3b_0\sqrt{4r}<10^{31}$. A trial product fits by $|k|\sqrt a\le1.51\sqrt c$. Forming $Lg$ or its adjugate counterpart **after** reduction fits by $2.4M_0m\sqrt{4r}<2^{127}$.

**Extra endpoint row.** The extra $+1$ on `jmax` can produce an empty row with a large center. For all iterated rows, $|z|\le0.63R+0.52\sqrt{c'/a'}$ and $\sqrt{c'/a'}\le1.2m\sqrt{4r}\le7.2B^{3/2}$ since $D\le9dB^2$. Even with endpoint rounding, clipping and padding, $|i|<2^{60}$. Any `q` that actually passes gives $|i|<1.2R<2^{31}$ by completing the square in the other variable. Together with $j<2^{31}$ this protects both the small and wide integer reconstructions.

**Before the exact cubic checks.** Even a spurious point with `q` $\le U$ satisfies $F\le 1.005T$ by reversing the Section 4 estimates. Either form then implies $H^2n(z)+D n(e)\le6.03BCH$. The arithmetic-geometric mean bound and $D\ge3dB^2$ give
$$
 |bze|\le 3.015 B^{3/2} C/\sqrt D < 2\sqrt r\, C<2^{66}.
$$
Here $b$ denotes the row factor. Its companion product is smaller. Thus even before the exact coordinate cap, the multiplication intermediates in `emit` fit signed 128 bits. After the cap, `rs14` has $4C^3<2^{127}$ at size 11. The later code uses modular zero tests and forms $p(p^2+3t^2)$ only for $|p|\le d_{\max}<2^{31}$, $|t|\le 2C<2^{46}$.

\newpage

# 7. Split jobs and the historical evidence

**What can vary.** Different rounding choices on an unsplit row can change the basis without changing coverage. The split rows in `rs18` require more. Part $p$ visits indices $j\equiv p\pmod k$. If two workers used different bases, the same point might fall outside both of their assigned residues. A common ordered basis suffices. The workers need not agree about points outside the exact ellipse.

**Finite setup certificate.** The companion `split_audit.py` checks all 810 split rows (5,598 parts) against the packed plan and both ledgers. Direct norm-sector enumeration and divisor counts match the systems and lattice counts row by row. The script instruments a temporary copy of `rs18.c`, enables its index and quotient checks, and replaces the point loop with an immediate return. A separate integer reduction checks the two passes for each ordered basis. The table gives counts for one build. All three local GCC builds agreed.

| Reduction pass | Length comparisons | Quotient decisions | Exact half ties | Ambiguous |
|:--|--:|--:|--:|--:|
| Binary64 | 1,290,044 | 964,838 | 8,268 | 0 |
| Extended | 645,648 | 639,632 | 6,016 | 0 |

For each system, coefficients and input coordinates are small enough to check exactness or strict separation from each decision boundary. Let $F$ be an exact squared length, $P$ a doubled dot product, $q$ the exact nearest integer to $P/(2F)$, and $A(\cdot)$ the absolute term sum. For unit roundoff $w$, each non-tie quotient is checked against
$$
 F-|P-2qF|>16w\big(A(P)+(2|q|+1)A(F)\big).
$$
The full comparison argument is in `SPLIT.md`. Half ties require exact operands and an exactly representable half integer. The mirror applies the actual two tie rules. Higher precision obeys the same margins. Every first vector clears $2F<T$, so no pruning occurs. The checks covered **7,240 systems and 639,632 ordered bases**. Under the stated model this removes ambiguity about which residue owns each necessary point.

**Build evidence.** Debian GCC 14.2 rebuilds reproduced all six 16-hex-digit executable digest prefixes recorded for the 16,279 Modal chunks of 11. Each local binary uses x87 operations. The Modal drivers for 11 and 12 name the same image and use `-O3 -march=native`. GCC documents 64 significand bits as the x87 default. These facts support the model. The Cabtaxi(12) ledgers omit equivalent binary IDs and neither ledger records the floating-point control word. A rebuild cannot establish every prior process's runtime state.

**Conclusion.** Under the stated assumptions, a numerical false negative is excluded across both ranges. The 810-row check concerns basis setup only. The logical next check of the historical link is to preserve any original image metadata, compiler logs and worker binaries still available. The numerical result does not require repeating the point searches.

**Sources.** [Diebold, Cabtaxi(11) and Cabtaxi(12), release](https://doi.org/10.5281/zenodo.25707426), including the Row Theorem and scanner sources. [GCC x86 options](https://gcc.gnu.org/onlinedocs/gcc/x86-Options.html) and [optimization options](https://gcc.gnu.org/onlinedocs/gcc/Optimize-Options.html). [GNU C Library rounding functions](https://www.sourceware.org/glibc/manual/2.37/html_node/Rounding-Functions.html).
