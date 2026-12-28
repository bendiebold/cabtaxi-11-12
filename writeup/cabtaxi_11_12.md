# Cabtaxi(11) and Cabtaxi(12): a row search with a machine-checked cap

Ben Diebold, with Claude (Anthropic) and ChatGPT (OpenAI). 28 December 2026.

Archive: [doi.org/10.5281/zenodo.25707426](https://doi.org/10.5281/zenodo.25707426). Repository: [https://github.com/bendiebold/cabtaxi-11-12](https://github.com/bendiebold/cabtaxi-11-12). Project page: [bendiebold.com/cabtaxi](https://bendiebold.com/cabtaxi/).

## Claim and status

Claim 1: Cabtaxi(11) = 261858398098545372249216. It is the smallest positive whole number that is a sum of two integer cubes in eleven ways, with negative cubes and zero allowed.

Claim 2: Cabtaxi(12) = 1796086752557922708257372544 = 19³ × Cabtaxi(11). It is the smallest such number with twelve ways.

The numbers are not new. Duncan Moore found both in 2008 as upper bounds, and Christian Boyer’s page lists them. The claims here are that no smaller number has eleven ways and no smaller number has twelve. We found no published claim that either range has been searched completely.

**Status: claimed, computer-assisted, verification invited.** The mathematics is checked in Lean 4. The computation is not, and cannot be. Each claim rests on the same chain of seven links.

| Link | What it says | For Cabtaxi(11), on 28 December 2026 | For Cabtaxi(12), on 28 December 2026 |
| --- | --- | --- | --- |
| 1 | The number has that many ways. | Checked in Lean 4. | Checked in Lean 4. |
| 2 | The Cap Theorem. If a number at or below the value has that many ways, then whichever two ways are set aside, two of the others lie on a row under the cap. | Proved, cap 6,162,136,409. Checked in Lean 4. | Proved, cap 289,433,581,691. Checked in Lean 4 before the search was run. |
| 3 | The Row Theorem. Every solution on a row comes from one formula, so a row can be solved completely. | Proved. Checked in Lean 4. | The same theorem. |
| 4 | If every row of the table was solved and the counts are as logged, then the value is as claimed. | Proved. Checked in Lean 4 (`cabtaxi11_of_rows`). | Proved. Checked in Lean 4 (`cabtaxi12_of_rows`). |
| 5 | Every row under the cap was searched. | Computation. The run walked 117,111,997,439 rows, the exact size of the table. | Computation. The run walked 6,354,356,065,503 rows, the exact size of the table, and each of its 352,584 jobs reports exactly its own share. |
| 6 | Every candidate’s ways were counted exactly. | Computation. Two factoring programs agree on all 744,978,927 candidates, and a third pass over every record agrees with both. | Computation. Two programs agree on all 18,775,244,555 candidates, and a third count, in Python with SymPy’s factoring, agrees on the 13,734 numbers with nine or more ways. |
| 7 | The search program does what the Row Theorem describes: it visits every parameter the theorem names and writes down what it finds. | Tested against plain search, an independent engine and published lists. Two more full runs found the same records: one on a second platform with its own split of the table, one with the lattice step of the program rewritten. | The program of the third run for 11 with one more change (heavy rows run in parts), tested before use. **One full run.** The 810 largest rows, with 24.6% of the records, were computed twice. Every stored file was read back against its fingerprint. For those 810 rows the lattice bases were checked in whole numbers, and each row counted whole has the points its parts reported (Rounding in the search programs). |

Lean checks links 1 to 4 with its three standard axioms and nothing else. Links 5 to 7 are statements about what programs printed. Lean reduces each claim to them, and they are where a mistake could still hide. The second claim leans harder on link 7 than the first, because its search ran once.

No mathematician has reviewed any part of this, and none has compared the Lean statements with this write-up. The proofs, the programs and the Lean files were written by AI systems under Ben Diebold’s direction (see Who did what). Read these as two claims with their evidence attached, not as accepted results.

**Two further claims** are in sections 8 to 10. Claims 1 and 2 do not depend on them, and they have the same standing: worked out by the AI system, checked by scripts and in part by Lean, reviewed by no one.

- *Claim 3 (section 10).* For every r from 13 to 100 there is a number with r ways, an upper bound for Cabtaxi(r). They equal the published bounds in 30 cases, are smaller in 15 (33, 34 and 45 to 57 ways), and for 58 to 100 ways we found no published bound to compare. Each is also the least number of a stated family.
- *Claim 4 (section 9).* No number up to 8.09 × 10^26 is a sum of two positive cubes in seven ways. So Taxicab(7) > 8.09 × 10^26, if the search for 12 is right. The lower bound on Boyer’s page is 10^23. A concurrent public project, Sefika Ozturk’s, aims at the exact value and is not finished: its page reports the search run in C++ and the formal check not yet run. That search covers the whole range below Boyer’s number, so if it is right this bound follows from it. The two are independent.
- *Behind claim 4 (section 8).* The lists of the two searches are complete further than section 6 says: for example, every number with seven or more ways up to 8.09 × 10^26. They reproduce the counts that Uwe Hollerbach and Bill Butler published in 2010 and 2011.

## Definitions

A way of a positive whole number n is a pair of integers x ≥ y with x³ + y³ = n. Cabtaxi(m) is the smallest n with m ways. Below the claimed value no number has eleven or more ways, and the value has exactly eleven, so “exactly m” and “at least m” give the same answer here.

**Sum and difference.** Write s = x + y and t = x − y. Then s ≥ 1, t ≥ 0, s and t have the same parity, and

```latex
4n = s\,(s^2 + 3t^2), \qquad s^3 \le 4n .
```

The sum s fixes the way, because it fixes t.

**Pairings.** Take two ways with sums s1 > s2 and put σ = s1 − s2. The four numbers x1, y1, −x2, −y2 have cubes that add to zero. They split into two pairs in three ways, called pairings. The two pair sums of a pairing are its sides:

| Pairing | Side | Other side |
| --- | --- | --- |
| 1 | s1 | −s2 |
| 2 | x1 − x2 | y1 − y2 |
| 3 | x1 − y2 | y1 − x2 |

In every pairing the two sides add to σ and have opposite signs.

**Row and row product.** For a pairing with sides p and p′ let g be the gcd of |p| and |p′|, let A be the smaller of |p|/g and |p′|/g, and B the larger. The pair of ways lies on the row (A, B). Put d = B − A, so d = σ/g. The row product is A × d. A pair has three rows, one per pairing. Its own row is the one with the least product (ties: least A, then least d).

**Cap.** A whole number K. A row is under the cap when A × d ≤ K.

**Cover number.** For a number n, join two of its ways when the pair lies on a row under the cap. The cover number of n is the least number of ways that touch every such join. It is 0 when no pair is under the cap, and at least 2 when the joins do not all pass through one way.

## Results

Results 1 to 5 come out of one search of every row under the cap for N = 261858398098545372249216. Result 6 comes out of the search for N12 = 1796086752557922708257372544; both share the status given above. Section 7 is a set of observations about the results of the second search. Sections 8 to 10 were added on 27 December 2026: how far the lists are complete, what they say about sums of two positive cubes, and numbers with 13 to 100 ways.

### 1. The value

No number below N has eleven or more ways, and N has exactly eleven. N = 568764³ × 1423214, with 568764 = 2² × 3² × 7 × 37 × 61 and 1423214 = 2 × 13 × 19 × 43 × 67.

| x | y | s = x + y |
| --- | --- | --- |
| 842547006 | −842424030 | 122976 |
| 732974292 | −732811788 | 162504 |
| 84462453 | −69842421 | 14620032 |
| 74724756 | −53761740 | 20963016 |
| 64649508 | −20285916 | 44363592 |
| 64270332 | −15356628 | 48913704 |
| 63985950 | −4834494 | 59151456 |
| 63313364 | 20051188 | 83364552 |
| 60433506 | 34522110 | 94955616 |
| 57692397 | 41180307 | 98872704 |
| 55485234 | 44986158 | 100471392 |

### 2. Every number below N with ten ways

Exactly 36 numbers below N have ten ways. In 18 of them the ten ways share no common factor (primitive); the other 18 are a cube times a smaller one. The 18 primitive numbers are the same 18 that Boyer’s list of May 2008 gives below N, so that list is complete.

| Primitive ten-way number | Curve M | L |
| --- | --- | --- |
| 933528127886302221000 | 152551 | 182910 |
| 1812528168187500324288 | 4058099857 | 7644 |
| 5169884720979808431000 | 152551 | 323610 |
| 7912938759446485425024 | 1423214 | 177156 |
| 8343989314217085215232 | 116776387 | 41496 |
| 9698459188835013787008 | 1423214 | 189588 |
| 17734018105143600938496 | 116776387 | 53352 |
| 23315682946462073496000 | 152551 | 534660 |
| 33783350415956409051000 | 152551 | 605010 |
| 34368619125626220629376 | 1423214 | 289044 |
| 81466356445928819269632 | 1423214 | 385392 |
| 90865893855941112983256 | 152551 | 841386 |
| 99539733000590974485576 | 284871769 | 70434 |
| 172183888072188862632000 | 152551 | 1041180 |
| 182142540088152198943752 | 152551 | 1060878 |
| 182427643564998714792000 | 82652823799 | 13020 |
| 184681024752434446926144 | 116776387 | 116508 |
| 187259652318328179839424 | 4058099857 | 35868 |

Each number is M × L³ with M free of cubes. Its ways are the rational points of the curve x³ + y³ = M whose denominators divide L.

### 3. Six curves carry all 37 numbers

The 36 ten-way numbers and N sit on six curves. None of the 37 has a way with x and y coprime. Every pair of ways of every one of them lies on a row under the cap; the largest row product among those pairs is 2.9 × 10^8, against a cap of 6.2 × 10^9.

| Curve M | Factors of M | Ten-way numbers below N | Primitive | Smallest member |
| --- | --- | --- | --- | --- |
| 152551 | 7 × 19 × 31 × 37 | 15 | 7 | 933528127886302221000 = Cabtaxi(10) |
| 4058099857 | 7 × 19 × 31 × 73 × 97 × 139 | 6 | 2 | 1812528168187500324288 |
| 1423214 | 2 × 13 × 19 × 43 × 67 | 7, and N itself | 4 | 7912938759446485425024 |
| 116776387 | 7 × 13 × 61 × 109 × 193 | 6 | 3 | 8343989314217085215232 |
| 284871769 | 7 × 13 × 19 × 37 × 61 × 73 | 1 | 1 | 99539733000590974485576 |
| 82652823799 | 7 × 13 × 19 × 43 × 73 × 97 × 157 | 1 | 1 | 182427643564998714792000 |

### 4. The known values again

The same method, run from scratch at smaller sizes, gives back the known values Cabtaxi(8) = 137513849003496, Cabtaxi(9) = 424910390480793000 and Cabtaxi(10) = 933528127886302221000.

| Search | Cap K | Rows walked | Pair records |
| --- | --- | --- | --- |
| Cabtaxi(8) | 610,925 | 7,223,030 | 4,274,416 |
| Cabtaxi(9) | 19,390,409 | 281,911,826 | 129,063,177 |
| Cabtaxi(10) | 542,297,162 | 9,284,250,991 | 3,019,889,029 |
| Cabtaxi(11) | 6,162,136,409 | 117,111,997,439 | 28,908,865,599 |
| Cabtaxi(12) | 289,433,581,691 | 6,354,356,065,503 | 933,042,863,095 |

### 5. Every number up to 1.7 × 10^22 with two or more ways

Below X0 = 17148312372963787071384 every pair of ways lies on a row under the cap. That is the two-way case of the Cap Theorem. So the records hold every number up to X0 with two or more ways, and all of its ways. There are 9,165,814,005 such numbers.

| Below | Numbers with two or more ways | Exactly 2 | Exactly 3 | 4 or more |
| --- | --- | --- | --- | --- |
| 10^3 | 8 | 7 | 1 | 0 |
| 10^6 | 485 | 427 | 58 | 0 |
| 10^9 | 16,215 | 14,559 | 1,572 | 84 |
| 10^12 | 417,942 | 386,270 | 29,816 | 1,856 |
| 10^15 | 8,951,321 | 8,449,825 | 475,367 | 26,129 |
| 10^18 | 168,759,541 | 161,626,708 | 6,830,639 | 302,194 |
| 10^20 | 1,134,299,814 | 1,093,966,811 | 38,864,832 | 1,468,171 |
| 10^21 | 2,903,245,749 | 2,808,102,871 | 91,935,073 | 3,207,805 |
| 10^22 | 7,375,261,117 | 7,151,817,750 | 216,461,656 | 6,981,711 |

| Ways | Numbers below 10^22 |
| --- | --- |
| 2 | 7,151,817,750 |
| 3 | 216,461,656 |
| 4 | 5,874,824 |
| 5 | 954,823 |
| 6 | 132,439 |
| 7 | 17,588 |
| 8 | 1,861 |
| 9 | 169 |
| 10 | 7 |

The first number with m ways in this census is Cabtaxi(m) for every m from 2 to 10. The table for every power of ten is in the release (census\_m11.json). These counts are complete if the search is. We have not compared them with published tables.

### 6. Cabtaxi(12)

No number below N12 = 1796086752557922708257372544 has twelve or more ways, and N12 has exactly twelve. N12 = 19³ × N = 10806516³ × 1423214.

| x | y | s = x + y |
| --- | --- | --- |
| 16008393114 | −16006056570 | 2336544 |
| 13926511548 | −13923423972 | 3087576 |
| 7420826412 | −7409938644 | 10887768 |
| 1604786607 | −1327005999 | 277780608 |
| 1419770364 | −1021473060 | 398297304 |
| 1228340652 | −385432404 | 842908248 |
| 1221136308 | −291775932 | 929360376 |
| 1215733050 | −91855386 | 1123877664 |
| 1202953916 | 380972572 | 1583926488 |
| 1148236614 | 655920090 | 1804156704 |
| 1096155543 | 782425833 | 1878581376 |
| 1054219446 | 854737002 | 1908956448 |

Eleven of these are 19 times the eleven ways of N. The third is the new one.

**The numbers with eleven ways.** Exactly 88 numbers below N12 have eleven ways. The list is complete, under the same seven links. 18 of them are N × 1³, N × 2³, ..., N × 18³; the other 70 are not multiples of N by a cube. The second smallest number with eleven ways is 8 × N = 2094867184788362977993728; the smallest that is not a multiple of N by a cube is 2199591624040078120280064. All 89 numbers with eleven or more ways are in the release with their ways (cabtaxi12/results/certificate_m12_11plus.json).

**Numbers by number of ways.** The search saw 893,981,193,343 numbers with two or more ways and counted 18,775,244,555 of them exactly.

| Ways | Numbers up to N12 | Of them below 9.9 × 10^25 |
| --- | --- | --- |
| 12 | 1 | 0 |
| 11 | 88 | 21 |
| 10 | 1,193 | 419 |
| 9 | 12,452 | 4,633 |
| 8 | 113,096 | |
| 7 | 1,020,136 | |
| 6 | 7,589,535 | |
| 5 | 54,639,231 | |
| 4 | 338,657,043 | |

Below X0 = 99040086475670925155950366 every pair of ways of every number lies on a row of the table (the two-way case of the Cap Theorem), so there the counts are complete for every number of ways. Above X0 the lines for twelve and eleven ways are complete, and the lines for ten ways and fewer hold what the search saw. Section 8 shows that the lists reach further than X0: for m ways they are complete up to a bound that grows with m.

**Agreement with the first search.** Up to N the search for 12 finds 584 numbers with nine ways, 36 with ten and one with eleven: the same 621 numbers, with the same ways, as the search for 11. The two searches share the Row Theorem and most of the program, and differ in the cap, the table, the job list, the lattice step and the count programs.

**The numbers written out.** Every counted number with four or more ways was written out with all its ways: 402,032,775 lines, the same by number of ways as the table above, 51.7 GB of text. Each line was made by a second pass of the way counter over the records and checked against the first count; every way was checked by itself. A number is called primitive here when no whole number above 1 divides all of its ways. A number that is not primitive is a smaller number of the list times a cube, with the same ways scaled. The reverse does not hold: N12 is 19³ × N and is primitive, because one of its twelve ways, 7420826412 and −7409938644, has no factor 19. 1,238,079 of the 402,032,775 are primitive: 1,069,336 with four ways, 131,109 with five, 26,475 with six, 7,829 with seven, 2,458 with eight, 647 with nine, 187 with ten, 37 with eleven, and N12. The list of the 168,743 primitive numbers with five or more ways is in the release (cabtaxi12/dataset/, 11.5 MB). Keeping the numbers with five or more ways as a dataset was David Curran’s suggestion. The same list made from the records of the search for 11 has 39,612 numbers up to N, and up to N the two lists are identical, number for number and way for way.

**Down to two ways.** A third pass wrote one line for every number the search saw with two or more ways: 893,981,193,343 lines, 875,205,943,448 of them with two ways and 18,373,217,120 with three, 72.9 TB of text and 30.4 TB packed, kept with the records (index: cabtaxi12/results/list_ways2plus.json). The number of lines is the number of numbers in the count, and in each of the 1,024 files the lines of the counted numbers with four or more ways are, byte for byte, the list above. Below 9.9 × 10^25 this list is complete: every number with two or more ways, with all of its ways. Above that it holds what the search saw. The same list for the first search has 27,340,183,057 lines. Every file of both lists was read back against its checksums.

### 7. What the second search shows about the numbers themselves

Observations from the results of the search for 12, in four parts. Apart from a criterion and a lemma in part (b) and two short derivations in part (d), none of them is a theorem, and none is used by either claim. The scripts cabtaxi12/insights/insights1.py, insights2.py and lessons.py recompute them from the result files in under a minute.

**(a) A few curves carry everything.** Write a number as n = M k³ with M free of cubes; n then lies on the curve x³ + y³ = M z³. The 13,734 numbers with nine or more ways lie on only 56 curves. Six curves carry 82.9% of them and fourteen carry 96.2%. The 89 numbers with eleven or more ways lie on seven: M = 1423214 (36 numbers, among them N and N12), 116776387 (22), 152551 (18), 4058099857 (9), 3279211 (2), 82652823799 (1) and 284871769 (1). The curve M = 152551 = 7 × 19 × 31 × 37 alone carries 5,777 of the 13,734. For 45 of the 56 curves M is a product of different primes of the form 3k + 1; three more also have the factor 2, one the factor 5 and seven the factor 9.

**The known values sit on the same curves.** Written as M z³ with M free of cubes, the cabtaxi numbers are

| Ways | Number | M | z |
| --- | --- | --- | --- |
| 2 | 91 | 91 = 7 × 13 | 1 |
| 3 | 728 | 91 | 2 |
| 4 | 2741256 | 37 | 42 |
| 5 | 6017193 | 222859 = 7 × 13 × 31 × 79 | 3 |
| 6 | 1412774811 | 152551 = 7 × 19 × 31 × 37 | 21 |
| 7 | 11302198488 | 152551 | 42 |
| 8 | 137513849003496 | 152551 | 966 |
| 9 | 424910390480793000 | 152551 | 14070 |
| 10 | 933528127886302221000 | 152551 | 182910 |
| 11 | N | 1423214 = 2 × 13 × 19 × 43 × 67 | 568764 |
| 12 | N12 | 1423214 | 10806516 |

Five values in a row, the sixth to the tenth, are one curve, x³ + y³ = 152551 z³, and the eleventh and twelfth share the next. Part of this is in Boyer’s paper of 2008 in another form: its Section 7 gives Cabtaxi(7) = 2³ Cabtaxi(6), Cabtaxi(8) = 23³ Cabtaxi(7) and Cabtaxi(9) = (5 × 67)³ Cabtaxi(7), and its splitting factors, which David W. Wilson called magnification, are the same thing seen from the number: a splitting factor of n is the denominator of one more point of the curve of n. The taxicab numbers, with positive cubes only, do the same: Taxicab(5) = 82652823799 × 84³ and Taxicab(6) = 82652823799 × 6636³ lie on one of the seven curves above.

The list of numbers with five or more ways (section 6) carries the count further down. Its 168,743 primitive numbers lie on 52,839 curves. The list is complete below 9.9 × 10^25; above that it holds the numbers the search saw, which is all of them for eleven and twelve ways. Section 8 gives the range for each number of ways.

| Ways, at least | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Primitive numbers in the list | 168,743 | 37,634 | 11,159 | 3,330 | 872 | 225 | 38 | 1 |
| Curves that hold one | 52,839 | 6,336 | 720 | 171 | 56 | 18 | 7 | 1 |

On the curves whose best number has nine or more ways, M has on average five prime factors of the form 3k + 1, and only one of those 56 values of M has a prime factor of the form 3k + 2 other than 2. That is expected: when x and y have no common factor, x² − xy + y² has no prime factor of the form 3k + 2, so such primes cannot split a number into ways. The script cabtaxi12/insights/curves_census.py makes these tables. It factors every number of the list with the count’s factoring code (mfree.c), checks every factorization in Python, and writes the curve of each number to cabtaxi12/dataset/cabtaxi12_ways5plus_primitive_curves.txt.gz.

**(b) The rows of many-way numbers are tiny.** The search walked every row with A d ≤ 289,433,581,691, because that is the cap the theorem gives. The numbers it found did not need it. For each of the 13,734 numbers take the least cap at which its pair records already have cover number 3.

| Ways | Numbers | Least own-row product, largest over the numbers | Least cap with cover number 3: median | The same: largest |
| --- | --- | --- | --- | --- |
| 12 | 1 | 3 | 36 | 36 |
| 11 | 88 | 234 | 36 | 392 |
| 10 | 1,193 | 234 | 14 | 1,308 |
| 9 | 12,452 | 420 | 14 | 7,320 |

So every one of these numbers would have been found, with cover number 3, by a search of the rows with A d ≤ 7,320. In the run those rows took 1,543 of the 91,881 processor-hours, 1.7%. For N12 the cap 36 is enough, and its least own-row product is 3. The least own-row products that occur most often among the 13,734 numbers are 3 (7,757 numbers), 2 (1,947), 6 (1,946), 234 (674), 144 (379) and 60 (353). None of the 506,863 pairs of ways of these numbers has its own row above the cap; the largest own-row product is 129,667,406,004, or 0.448 of the cap. A caution: the lists with nine and ten ways are complete up to 1.27 × 10^27 and 1.51 × 10^27 (section 8) and not up to N12, so above those bounds this describes what the search saw.

*Small-row conjecture.* Every number with nine or more ways has cover number at least 3 on the rows with A d ≤ 10,000. It holds for every such number below 9.9 × 10^25 and for every one the search saw up to N12. If it could be proved in some form, the search for the next values would shrink by orders of magnitude. As it stands it gives a cheap test and not a proof: a search of the small rows alone, up to a known upper bound. Stated for every number, with the bound 10,000 fixed, it is a guess that may fail far beyond the data. What can be proved, and what cannot, is set out below.

*Why the rows are small.* A row does not change when both ways are multiplied by the same number. So if the four numbers of a pair of ways have the common factor g, the pair is a pair of ways of n / g³ multiplied by g, and the Cap Theorem for two ways, applied to n / g³, puts it on a row with A d ≤ 0.8089 (n / g³)^(4/9). The ways of a many-way number are points of one curve with different denominators, so most of its pairs have a large common factor. No pair of ways of N or of N12 is primitive: the least g is 3 for N and 57 for N12, and the median is 1,281 and 24,339. For N12 the cap of the number itself is 1.05 × 10^12, while the caps of its 66 pairs taken this way have median 1.5 × 10^6 and least 1,107 (curves_census.py, section 7). This explains the small rows. It does not prove the conjecture, because nothing here bounds g from below for a number not yet found.

*What can be proved.* On 27 December the conjecture was tried directly. No proof came out, and the attempt shows where the difficulty lies. Three statements are exact. The script cabtaxi12/insights/lessons.py makes the tables below from the 168,743 primitive numbers with five or more ways, and checks two cases of the second statement on them: the case of one pair, in whole numbers, on all 1,975,256 pairs of ways, and the case of cover number 3 on every number. Neither fails.

1. *The criterion.* Fix a bound R and call two ways far when their own row has a product above R. A number with m ways has cover number at most k on the rows with A d ≤ R exactly when m − k of its ways are pairwise far. The count used here takes every number with cover number at least 2 as a candidate and counts its ways exactly. So a search of the rows up to R, with that count, finds every number with m ways except those that hold m − 1 pairwise far ways. Proof: k ways meet every pair that lies on a small row exactly when no two of the other m − k ways lie on a small row. ∎

2. *Scaled-cover lemma.* Let 2 ≤ r ≤ 12 and k ≥ 1. If at least r + k − 1 ways of n are divisible by g (both numbers of each way), then n has cover number at least k on the rows with A d ≤ C\_r (n / g³)^(4/9). Proof: set any k − 1 ways of n aside. At least r of the ways divisible by g remain. Divided by g they are r ways of n / g³, so by the Cap Theorem two of them lie on a row with A d ≤ C\_r (n / g³)^(4/9), and a row does not change when both ways are multiplied by g. So no k − 1 ways meet every pair on those rows. ∎ This is the Cap Theorem with a scaling. Lean checks it in this form: n = g³ m, and the cap is measured against m (`Cab.scaled_cover`).

3. *The number of ways alone forces nothing.* The lists hold numbers all of whose ways are pairwise far. The least own-row product over all pairs is 34,989,516 for one number with five ways (2088063295581660344857 × 45³), 1,110,108 for one with six ways (6218455084593889070941 × 24³) and 40,932 for one with seven (13147172881166459863 × 360³). These numbers sit on curves with a very large M and have points with small denominators only. Small rows come from ways that share large factors, as in the lemma, and not from the count of ways.

The cap that is needed falls fast as ways are added. For the primitive numbers with five or more ways (a multiple has the same rows), the least cap with cover number 3:

| Ways | Numbers up to 9.9 × 10^25 (complete) | Median | Largest | Numbers listed up to N12 | Largest |
| --- | --- | --- | --- | --- | --- |
| 5 | 83,549 | 37,772 | 1,246,462,542 | 131,109 | 7,250,136,822 |
| 6 | 16,964 | 1,200 | 18,003,468 | 26,475 | 28,352,250 |
| 7 | 4,726 | 186 | 275,238 | 7,829 | 1,296,882 |
| 8 | 1,362 | 84 | 9,308 | 2,458 | 43,623 |
| 9 | 347 | 14 | 4,218 | 647 | 7,320 |
| 10 | 92 | 14 | 1,308 | 187 | 1,308 |
| 11 | 10 | 14 | 128 | 37 | 392 |
| 12 | none | | | 1 | 36 |

In the complete block each further way divides the largest cap by between 2 and 70. The best known numbers with 13 to 17 ways, the upper bounds of part (c), continue the line: their pair records have cover number 3 from the caps 14, 36, 14, 14 and 14.

*Sets of far ways.* With R = 10,000, among the primitive numbers up to 9.9 × 10^25 there are 4,723 that hold five or more pairwise far ways, 90 that hold six or more, one that holds seven and none that holds eight. With R = 1,000,000 the counts are 33, one and none. A search of the small rows for thirteen ways misses a number only if it holds twelve. The numbers with ten, eleven and twelve ways hold at most six, and so does the best known number with thirteen.

*The lemma on the known numbers* (with k = 3). For N12, four ways share the factor 514,596 and the lemma gives the cap 25,445. For the 37 primitive numbers with eleven ways it gives at most 1,580,804, and at most 10^6 for 36 of them. For the best known number with thirteen ways, 308110458144384714689809795584 = 116776387 × 13818168³, the thirteen points have the denominators 1, 2, 3, 4, 13, 19, 19, 38, 42, 104, 333, 513 and 3108, and the four with denominators 1 to 4 give the cap 85,557. The caps really needed are 36, 392 and 14. A full search for thirteen ways at that number has the cap 2.66 × 10^12.

*What a search of the small rows would prove.* Let N13 stand for that number with thirteen ways. If every row with A d ≤ R is solved up to N13 and every candidate is counted, the outcome is a theorem about the exceptions: any number below N13 with thirteen ways holds twelve pairwise far ways for R, and by the lemma no three of its ways have a common factor g with 0.8089 (n / g³)^(4/9) ≤ R. That limits what a smaller number with thirteen ways could look like. It does not show that there is none.

*What stands in the way of more.* A number with twelve pairwise far ways would be a curve x³ + y³ = M z³ with twelve points whose ways, pair by pair, share no large factor. This project knows of no result that bounds the number of such points on a curve without knowledge of its rank, and a search for such numbers is the search of the large rows itself. So the statement for every number is open, and a proof of the next value by the method of this write-up still needs every row up to the cap.

**(c) Scaling on the curves gives back the known upper bounds for 13 to 17 ways.** On a curve, the ways of M j³ are exactly the primitive points (x : y : z) whose z divides j. Taking the primitive points that appear among the 13,734 numbers, the least j for which r of them qualify gives a number with r ways. For r = 12 that number is N12. For r = 13 to 17 it is

| Ways | Number | Curve M |
| --- | --- | --- |
| 13 | 308110458144384714689809795584 | 116776387 |
| 14 | 3424462108508996825708504669331456 | 1423214 |
| 15 | 119860206095954108554485737248700928 | 116776387 |
| 16 | 822121153612149230575217671788839665152 | 116776387 |
| 17 | 228528345587492406268587814296067158147072 | 116776387 |

Each has exactly that many ways (checked by listing divisors). These are, digit for digit, the best known upper bounds for Cabtaxi(13) to Cabtaxi(17) as Su (2016) prints them, where they are credited to Boyer, Wroblewski and Moore. So this is no new record. It shows that the upper bounds in the literature and the complete search below N12 see the same two curves.

**Why these curves: each one is an elliptic curve with many independent points.** With the point at infinity (1 : −1 : 0) as zero, x³ + y³ = M z³ is an elliptic curve, the negative of (x : y : z) is (y : x : z), and the ways of M j³ are the pairs {P, −P} of rational points whose z divides j. A number has many ways when its curve has many rational points of small height. That needs a group of rational points of high rank with small generators, the mechanism Silverman described in 1983. The points the search saw show this directly. Using the group law and the canonical height (insights1.py, section 10), the seen points on every one of the 56 curves contain at least three independent points: three curves have exactly 3 such points, nineteen have 4, twenty-three have 5, nine have 6 and two have 7. This is a lower bound for the rank of each curve; nothing here bounds a rank from above. Independence is numerical: the smallest eigenvalue of every height matrix is above 1.6, and the heights are good to about four decimals. On every curve, every seen point is a whole-number combination of the independent points found, rebuilt exactly with the group law.

The curve of N and N12, M = 1423214, has at least five independent points: (113 : −27 : 1), (225 : −17 : 2), (341 : −107 : 3), (2759 : −1985 : 21) and (9021 : −9019 : 7), with canonical heights 4.74, 5.42, 5.85, 7.96 and 9.11. Small generators are why this curve wins: N = 1423214 × 568764³ and N12 = 1423214 × 10806516³ are the least common denominators of its first eleven and twelve pairs of points.

The groups also give a check that does not use the search. They contain 4,227 points of canonical height up to 27.5 (counting one of P and −P), and 3,465 of these were never seen by the search because their numbers lie above N12 or have fewer than nine ways. Among all these points, the least number with ten ways is Cabtaxi(10) = 933528127886302221000, the least with eleven is N, the least with twelve is N12, and the least with thirteen and with fourteen are the known bounds in the table. So on these 56 curves, within the groups that the seen points generate, there is no number with thirteen ways below 3.08 × 10^29 and none with fourteen below 3.42 × 10^33. That is not a statement about Cabtaxi(13): another curve could carry a smaller number, and these curves could have more points than the seen ones generate. Section 10 carries this to height 140 and to 100 ways.

**(d) The count of pairs follows x^(1/3) times a polynomial of degree 4 in ln x.** Let P(x) be the number of pairs of ways of numbers up to x, so that a number with w ways counts w(w − 1)/2 times, and let N₂(x) be the number of numbers up to x with two or more ways. Where the tables are complete, the two searches give both exactly: the first at every power of ten up to 10^22, the second at 331 cut points of its count up to 9.8696 × 10^25, where P = 300,438,320,822 and N₂ = 286,797,322,127.

One shape fits all of it: P(x) ≈ x^(1/3) × Q(ln x), with Q a polynomial of degree 4.

| Test, for P(x) | Degree 3 | Degree 4 | Degree 5 |
| --- | --- | --- | --- |
| Fitted to all 334 points from 10^9 to 9.87 × 10^25: root-mean-square error | 0.13% | 0.0018% | 0.0017% |
| Fitted to the first search only (10^9 to 10^22): largest error on the second search above 2 × 10^22 | 1.6% | 0.04% | 0.02% |
| Fitted to the second search only (above 3.85 × 10^21): error at 10^15 | 4.9% | 0.07% | 0.7% |
| The same fit: error at 10^9 | 200% | 2.8% | 53% |
| Coefficient of the top power, from all points, the second search, the first search | 0.0056, 0.0075, 0.0049 | 2.88, 2.86, 2.80 × 10^-5 | changes sign |

Degree 4 is where the fit stops improving, where each search predicts the other, and where the top coefficient is the same from either search. On the 320 points of the second search its error is 2 parts in a million, the size of counting noise there. Fitted from 10^6, it is within 0.5% at 10^6, 10^7 and 10^8, where P is 601, 2,012 and 6,395. So it holds over twenty orders of magnitude. A single power of the logarithm, C x^(1/3) (ln x)^a, is off by up to 6% over the same points, and a polynomial of degree 3 plus a term c x^(−δ) does worse than degree 4 for every δ we tried. For N₂ the picture is the same with larger errors (degree 4: 0.005% over all points). With L = ln x, the fit to all points is

    P(x) ≈ x^(1/3) × (0.24353 − 0.0706601 L + 0.0139787 L² + 0.00109397 L³ + 0.000028785 L⁴).

**Why degree 4: the cube multiples.** Call a pair of ways primitive if its four numbers x1, y1, x2, y2 have no common factor, and let P′(x) be the number of primitive pairs of numbers up to x. If the four numbers of a pair of ways of n have greatest common divisor k, dividing by k gives a primitive pair of n/k³, and every pair arises this way exactly once. So

    P(x) = P′(x) + P′(x/2³) + P′(x/3³) + P′(x/4³) + ...

exactly. A primitive pair is a rational point, off the lines, on the Fermat cubic surface x1³ + y1³ = x2³ + y2³ (each pair gives eight points). For the points whose coordinates are at most B in size, Manin’s conjecture predicts c B (ln B)³ of them, because the Picard group of this surface over the rationals has rank 4 (Browning’s survey works this case out as a heuristic; Sofos proved a lower bound of that order). If P′(x) is x^(1/3) times a polynomial of degree 3 in ln x, up to a smaller error, then the identity makes P(x) equal to x^(1/3) times a polynomial of degree 4, with one twelfth of the top coefficient: the term for k carries a factor 1/k, and the sum of 1/k up to x^(1/3) is a logarithm. So degree 4 for all pairs is degree 3 for primitive pairs. The data confirm Manin’s exponent for this surface, with the size of a point taken as the cube root of the common value and not as its largest coordinate.

What is proved and what is not.

- The identity is elementary and exact.
- A lower bound. By Sofos’s theorem the number of primitive integer points of height at most B on the surface, off the lines, is at least c B (ln B)³ for large B. Each gives a primitive pair of ways of a number that is at most 2B³, and at most sixteen points give the same pair. So P′(x) is at least c′ x^(1/3) (ln x)³, and summing the identity over k up to x^(1/6) gives P(x) ≥ c″ x^(1/3) (ln x)⁴ for large x. We rely on the theorem as its abstract states it; we have not read its proof.
- An upper bound of this order is not known. The best proved bound for the count of numbers with two ways is x^(5/9 + ε) (Wooley).

**The constant.** Peyre’s refinement of Manin’s conjecture also predicts the leading constant. For this surface every piece of it can be written down, and for the count by value it gives

    P(x) ~ C x^(1/3) (ln x)⁴,

    C = 7π Γ(1/3)⁶ / (2⁴ × 3¹³ × √3) × ∏ over p ≡ 1 mod 3 of (1 − 1/p)⁷ (1 + 7/p + 1/p²) × ∏ over p ≡ 2 mod 3 of (1 − 1/p³)(1 − 1/p²)³ = 2.8935 × 10^-5.

The pieces: 7/18 is Peyre’s factor α for this surface; Γ(1/3)⁶/(4π²) = 9.3630 is the real density, the measure of the part of the surface where |x1³ + x2³| ≤ 1; (π/(3√3))³ is the cube of L(1, χ) for the character χ modulo 3; the product over primes, with the factor 16/27 at the prime 3, is 0.0931992 and comes from the number of points of the surface modulo p, which is p² + 7p + 1 for p ≡ 1 and p² + p + 1 for p ≡ 2 modulo 3; and the factors 1/8, 1/27 and 1/12 turn points into pairs, ln B into ln x, and primitive pairs into all pairs. The factor α and the shape of the constant are taken from Browning’s survey. The real density for the count by value and the arithmetic are ours, and nobody has checked them. The densities modulo p were confirmed by direct count for p = 2, 3, 5, 7 and 13.

Against the data:

| Fit of P(x) over the 334 points from 10^9 to 9.87 × 10^25 | Top coefficient | Error, all points | Error, second search’s 320 points |
| --- | --- | --- | --- |
| All five coefficients free | 2.8785 × 10^-5 | 0.0018% | 2.3 in a million |
| Top coefficient held at the predicted C, four free | 2.8935 × 10^-5 | 0.0020% | 2.3 in a million |
| Top coefficient held at 0.99 C | | 0.0020% | 6.1 in a million |
| Top coefficient held at 1.01 C | | 0.0027% | 10 in a million |
| Top coefficient held at 0.95 C, at 1.05 C | | 0.006%, 0.008% | 39, 43 in a million |

The free fit lands 0.5% below the prediction, and holding the top coefficient at the prediction costs nothing. One percent either way is already visible. So the data fix the constant to better than 1%, and the predicted value sits at the minimum. Without the factor 7/3 that separates Peyre’s constant from the plain circle-method heuristic, the prediction would be 2.3 times too small, so the data also tell those two apart.

A direct count of primitive pairs was made by a plain search of every number up to 10^15 (cabtaxi12/insights/pairs_bf.c). It finds 8,951,321 numbers with two or more ways and 10,052,408 pairs, the same as the first search, and 2,541,168 of the pairs are primitive. From 10^6 to 10^15 the primitive count is fitted to within counting noise by x^(1/3) times a polynomial of degree 3, a fourth-degree term adds nothing, and the predicted top coefficient 12 C = 3.4722 × 10^-4 fits as well as the free one.

**From all pairs to primitive pairs.** The identity can be carried through at the level of the polynomials. Write L = ln x, and suppose P′(x) = x^(1/3) (q0 + q1 L + q2 L² + q3 L³) up to an error of smaller order x^(1/3 − δ). The sum of (ln k)^m / k over k up to K is (ln K)^(m+1)/(m + 1) + γ_m + O((ln K)^m / K), where γ_0 = 0.5772 is Euler’s constant and γ_1 = −0.0728, γ_2 = −0.0097 are the next two Stieltjes constants. Summing the identity over k then gives P(x) = x^(1/3) (c0 + c1 L + c2 L² + c3 L³ + c4 L⁴) + o(x^(1/3)) with

    c4 = q3/12,   c3 = q2/9 + γ_0 q3,   c2 = q1/6 + γ_0 q2 − 9 γ_1 q3,   c1 = q0/3 + γ_0 q1 − 6 γ_1 q2 + 27 γ_2 q3,

while c0 also holds a constant that the leading terms do not fix. (Proof in two steps. The main terms: put P′(x/k³) = (x^(1/3)/k) × the cubic at L − 3 ln k, expand, and use the sums above with K = x^(1/3). The error terms: for k below x^(1/3)/T they add up to at most a constant times T^(−3δ) x^(1/3); for the other k the arguments x/k³ stay below T³ and the sum is a Riemann sum that tends to x^(1/3) times a fixed integral. Then let T grow.) In the language of Dirichlet series the identity is Z(s) = ζ(3s) Z′(s), where Z and Z′ are the sums of n^(−s) over all pairs and over primitive pairs: the extra logarithm is the pole of ζ(3s) at s = 1/3.

Solved for the q, the quartic fitted to all pairs gives

    P′(x) ≈ x^(1/3) (−0.3169 + 0.05463 L + 0.0080513 L² + 0.00034542 L³).

No count of primitive pairs went into this cubic. It comes from the counts of all pairs between 10^9 and 9.87 × 10^25. It can be held against the primitive pairs that the plain search counted, which lie in another range and were counted another way: below 10^9, 10^12 and 10^15 it gives 7,347, 146,264 and 2,540,674, and the plain search counted 7,333, 146,040 and 2,541,168. Over the 181 points from 10^6 to 10^15 the largest difference is 1.5 times the counting noise (insights1.py, section 8).

The same theory says how the pairs split by sign. A way is a sum of two positive cubes with weight 1/3 and a difference with weight 2/3, so among primitive pairs the shares should tend to 1/9 (two sums, a taxicab pair), 4/9 (one of each) and 4/9 (two differences). At 10^9, 10^12 and 10^15 the plain search has 8.5%, 8.8% and 9.2% taxicab pairs, moving toward 1/9 at the slow rate lower-order terms allow.

*Conjecture (pair count).* P(x) = x^(1/3) Q(ln x) + o(x^(1/3)) for a polynomial Q of degree 4 whose top coefficient is the constant C above. Equivalently, the number of primitive pairs up to x is asymptotic to 12 C x^(1/3) (ln x)³. This is the conjecture of Manin and Peyre for the Fermat cubic surface, with points counted by value. It is not new as a conjecture. What is new here is the test: an exact count up to 9.87 × 10^25, on 3 × 10^11 pairs, where the published numerical test of this surface that we found (Peyre and Tschinkel) reaches height 100,000.

**The usual height.** The conjecture is usually stated for the points whose largest coordinate is at most B. Only the real density changes. For the box it is σ∞ = ∫ from 0 to 2 of h(n)² dn = 6.0442, where h(n) is the density of x1³ + x2³ on the square |x1|, |x2| ≤ 1; h has a closed form with the incomplete beta function (insights1.py, section 9, with a check that h integrates to the area of the square). The prediction is 0.048415 B (ln B)³ points, that is 0.0060518 B (ln B)³ primitive pairs whose four numbers are all at most B in size. The records hold every such pair up to B = 3.67 × 10^8, because such a pair belongs to a number that is at most 2B³. Counting them takes one pass over all 933 billion records (cabtaxi12/insights/pairstat.c and cab12g.py). That pass was made over all 933,042,863,095 records of the search for 12 (insights2.py prints what follows). It read every record file against the fingerprint the search stored for it, and its counts were checked three ways: cell by cell against the plain search to 10^15, against the first search’s census at every power of ten up to 10^22, and against the same pass over the first search’s own records below 1.6 × 10^22. No cell differs.

There are 22,007,346,882 primitive pairs whose four numbers are all below 3.55 × 10^8, which is 176,058,775,056 points of the surface. Peyre and Tschinkel counted 12,137,664 points of height at most 100,000. The records give exactly that number: 1,517,196 primitive pairs below 100,000 and 12 at exactly 100,000, eight points each.

From B = 1,000 to 3.55 × 10^8 the count is fitted by B times a cubic in ln B to 0.45 of counting noise, and a fourth-degree term does not improve it. The free top coefficient is 1.0011 of the prediction. The running totals are not separate counts, so that fit carries no error of its own. Fitted instead to the 111 separate bins, with Poisson weights and the error scaled by the scatter of the fit, the top coefficient is 1.005 ± 0.010 of the prediction. So the count confirms the predicted constant to about 1%.

| Top coefficient held at | Misfit, in units of counting noise |
| --- | --- |
| the prediction, 0.0060518 | 0.45 |
| 1% below, 1% above | 0.65, 0.59 |
| 2% below, 2% above | 0.99, 0.91 |
| 5% below, 5% above | 2.19, 2.10 |
| 10% below, 10% above | 4.26, 4.17 |
| the value printed by Peyre and Tschinkel, 1.3% above | 0.67 |

The table shows how the fit of the running totals answers when the top coefficient is held. At 1% precision the count does not separate the value here from the printed one, which is 1.3% larger. What separates them is the computation of the density itself, in the next paragraph.

*A difference with a published table.* Peyre and Tschinkel’s table gives 0.04904 for this surface, where the value here is 0.048415. The whole difference is in the real density: they print 6.121864, computed numerically, and the closed form here gives 6.044151. Two different formulas for the integral agree on 6.044151 (insights1.py, section 9), and a Monte Carlo of the box with 4.5 × 10^9 points, which uses no formula, gives 6.051 ± 0.007. The same closed form covers the four other surfaces of their table of the shape c1 (x³ + y³) + c2 (z³ + t³) = 0. There too the printed densities are the larger ones, by 0.5% to 1.6%: 4.1053 against 4.0840, 2.3480 against 2.3237, 1.9101 against 1.8806 and 2.4305 against 2.4193. For the third of these a Monte Carlo gives 1.8817 ± 0.0026. We read their paper through an automatic summary and not in full, so a difference of definition that we do not see cannot be excluded; but their count of points at 100,000 is reproduced exactly here, and the largest coordinate is the height in both. If the printed densities are a little too large, the constants in that table are too large by the same percentages. Nothing else there changes.

**Primitive pairs counted directly.** The same pass counts the primitive pairs by value: 47,074,290,027 below 8.91 × 10^25, 16.3% of the 288,664,689,333 pairs there. A cubic in ln x fits them to 0.38 of counting noise from 10^9 up, and its free top coefficient is 0.9991 of 12 C; fitted to the separate bins, 1.002 ± 0.006. The cubic derived above from the count of all pairs, into which no primitive count went, stays within 0.009% of the direct count from 10^18 up (-0.019% at 10^15).

**Signs, counted both ways.** By value, 9.84% of the primitive pairs below 8.91 × 10^25 are taxicab pairs, against the limit of 11.1%. By largest coordinate the limits are different, because the box cuts the surface differently: 17.6% two sums, 47.1% one of each, 35.3% two differences. One relation is exact there: a point with two positive and two negative coordinates gives one pair of two sums and two pairs of two differences, so by largest coordinate the third class is exactly twice the first. In the records the two counts agree exactly at every one of the 172 sizes checked. Below 3.55 × 10^8 the three shares are 16.58%, 50.27% and 33.15%.

For numbers with three or more ways, a polynomial of degree 2 or 3 in ln x fits to 0.05% or better between 10^12 and 9.87 × 10^25. For four or more ways the count stays within 2% of a constant times x^(1/3) between 10^15 and 9.87 × 10^25: those numbers are, in the main, cube multiples of a sparse set of primitive ones.

This answers part of Question 2 below in the range of the data: the count grows like x^(1/3) times a polynomial in ln x, well below the x^(4/9) that the number of rows allows and the x^(5/9 + ε) that is proved.

### 8. How far the lists are complete, by number of ways

Section 6 calls the lists complete below X0 = 9.9 × 10^25 for every number of ways, and above X0 for eleven and twelve ways only. The Cap Theorem gives more than that.

**Corollary (completeness by number of ways).** Let a search solve every row with A d ≤ K for the numbers up to N, and let the count take every number with cover number at least 2 as a candidate and count its ways exactly. Let 3 ≤ m ≤ 13. Then every number n ≤ N with m or more ways and C\_(m−1) n^(4/9) ≤ K is a candidate, and is listed with all of its ways.

Proof. Take m ways of n and set any one of them aside. By the Cap Theorem for m − 1 ways, two of the others lie on a row with A d ≤ C\_(m−1) n^(4/9) ≤ K, and the search recorded that pair. So no single way meets every recorded pair, and the cover number is at least 2. ∎

This is the criterion of section 7(b) with the Cap Theorem put in, and Lean checks it (`Cab.coverTwo_of_ways`, `Cab.ways_list_complete`). So the list of numbers with m or more ways is complete up to X\_m, the largest whole number with C\_(m−1)⁹ X⁴ ≤ K⁹, and never beyond the bound of its search. Rounded down:

| Ways m | Search for 11, K = 6,162,136,409 | Search for 12, K = 289,433,581,691 |
| --- | --- | --- |
| 4 | 3.84 × 10^22 | 2.22 × 10^26 |
| 5 | 6.33 × 10^22 | 3.65 × 10^26 |
| 6 | 9.99 × 10^22 | 5.77 × 10^26 |
| 7 | 1.40 × 10^23 | 8.09 × 10^26 |
| 8 | 1.81 × 10^23 | 1.04 × 10^27 |
| 9 | 2.21 × 10^23 | 1.27 × 10^27 |
| 10 | N | 1.51 × 10^27 |
| 11 to 13 | N | N12 |

The search for 12 therefore lists every number with seven or more ways up to X\_7 = 809766799448453918141249261, eight times as far as X0. Lean checks that this is the largest whole number with C\_6⁹ X⁴ ≤ K⁹ (`Cab.X7_cap`, `Cab.X7_sharp`). The script taxicab/taxicab.py prints the table.

**Checks against two earlier searches.** Christian Boyer’s page records counts from the exhaustive searches of Uwe Hollerbach and Bill Butler. They lie inside the ranges just given, so the lists here must reproduce them. They do.

| As recorded on Boyer’s page | Published | From the lists here |
| --- | --- | --- |
| Hollerbach, April 2010: cabtaxi solutions below 10^22 | 3,535 with six ways, 836 with seven, 170 with eight, 42 with nine, 6 with ten | The same five counts |
| Hollerbach, March 2011: below 2.61858 × 10^22 | 4,246, 997, 222, 53 and 8 | The same five counts |
| Butler, March 2010: taxicab solutions with four or more ways below 10^23 | 867, none with seven ways | 867: 840 with four ways, 26 with five, one with six |

The counts agree when a solution means a primitive number: for Hollerbach’s, no common factor among all the ways; for Butler’s, no common factor among the ways in positive cubes. The two ten-way counts were already among the checks of the first search. The first two lines are counted from the list of primitive numbers with five or more ways (section 6), and the list of the first search gives the same. The third is counted from an extract of the lists: every number below 10^23 with four or more ways in positive cubes, 27,509 numbers with all their ways (taxicab/). The extract was made from the first search’s list. The second search’s list, which is complete for four ways up to 2.22 × 10^26, gives the same extract line for line (compared by SHA-256, range by range, on 27 December 2026), and below 10^23 both lists hold the same 15,150,868 numbers with four or more ways.

### 9. Sums of two positive cubes: Taxicab(7) is above 8.09 × 10^26

Taxicab(m) is the least number that is a sum of two positive cubes in m ways. Taxicab(6) = 24153319581254312065344 is the last known value. For Taxicab(7), Boyer’s page gives the upper bound 24885189317885898975235988544 (Boyer, December 2006) and records that Butler’s exhaustive search had reached 10^23 by March 2010. We found no later published lower bound.

One project reaches further, and it is not finished. Sefika Ozturk’s public project ([Ta(7) in Lean](https://sefikaozturk.com/ta7); page dated 18 December 2026, read on 27 December 2026) sets out to prove that Taxicab(7) is Boyer’s number. Its page says that the mathematics is formalized in Lean, so that the value follows once three computable checks return true; that running those checks is a large computation that has not been done; and that the search itself was run separately in C++, which the page does not count as a formal proof. That search is for two positive cubes and covers the whole range below Boyer’s number, 30.7 times further than the result of this section. If it is right, Taxicab(7) is settled and the bound here follows from it.

**Result.** No number up to X\_7 = 809766799448453918141249261 is a sum of two positive cubes in seven ways. If the search for 12 and its count are right, Taxicab(7) > 8.09 × 10^26.

*Why.* A number with seven ways in positive cubes has at least seven ways. The least such number has no common factor among all its ways: otherwise dividing the factor out gives a smaller number with the same ways. So if it is at most X\_7, it is one of the 168,743 primitive numbers with five or more ways that the search for 12 lists (section 8). Counted by ways in positive cubes, those numbers are:

| Ways in positive cubes | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 or more |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Listed numbers | 14,293 | 43,838 | 67,318 | 36,843 | 6,002 | 427 | 22 | 0 |

The least listed numbers with four, five and six positive ways are Taxicab(4), Taxicab(5) and Taxicab(6).

*Status.* The result rests on the same links as the second claim, and on one more: that the ways in positive cubes were counted right. For that, all the ways of each of the 449 listed numbers with five or more positive ways were found again from the divisors of the number, with separate factoring code, and they agree. So do the ways of every 80th number of the whole list (taxicab/taxicab.py). In Lean: given the scan for 12, and a count that finds no candidate up to X\_7 with seven ways in positive cubes, Taxicab(7) > X\_7 (`Cab.taxicab7_gt_of_scan`). The search for 12 ran once, so this bound is as strong as the second claim and no stronger.

*What it changes.* Between the bounds on Boyer’s page, the range for Taxicab(7) ran from 10^23 to 2.49 × 10^28, a factor of 248,852. With this result it is a factor of 30.7. Ozturk’s project would close the range outright once its checks have run. Beside that project, this section is an independent check of the lowest thirtieth of its range: a different method (rows under a proved cap, for cubes of either sign), different programs, and the list of numbers posted. To close it by this method needs the rows up to C\_6 T^(4/9) = 1.33 × 10^12 for the numbers up to T, Boyer’s bound: 4.6 times the cap of the search for 12, on numbers up to 13.9 times N12. A full search for Cabtaxi(13) up to the best known number has the cap 2.66 × 10^12 and covers that, so it would settle Taxicab(7) on the way.

**Five-way and six-way numbers.** Call a number primitive here when its ways in positive cubes have no common factor, as Butler and Boyer do. Up to N12 the list holds 244 primitive numbers with five or more positive ways, 15 of them with six (taxicab/taxicab\_five\_or\_more\_ways.txt). By section 8 that is every such number up to 3.65 × 10^26 for five ways (181 numbers) and up to 5.77 × 10^26 for six ways (11 numbers). Another 205 listed numbers with five or more positive ways are one of the 244 times a cube.

Bill Butler’s pages list the known primitive taxicab solutions up to Boyer’s bound: 357 with five or more ways and 24 with six, found from multiples of four-way solutions, and said there to be complete to 10^23 and nearly complete beyond. Compared number for number, by the sums that the decompositions on his pages give:

- all 237 of his numbers up to N12 are on our list, and his 15 six-way numbers up to N12 are our 15;
- our list has seven five-way numbers that his does not: 444125936014518171101688, 318019026427463064744488448, 347317478703651780331495488, 611100302727785031137680704, 666063893823607038287619000, 853152244333376252508315072 and 1255837393870010012087208000. The first three lie where our list is complete.

The comparison was made twice: first on his five-digit values, read through a web fetch tool, and then, on 27 December 2026, on his two pages opened in a browser, where every sum was computed from the decompositions printed there. The script is taxicab/butler\_page\_check.js, its fingerprints are in taxicab/butler\_lists\_as\_read.json, and taxicab.py compares them with our list. The AI system made both comparisons; no person has. Whether the seven numbers are listed anywhere else was not checked.

### 10. Numbers with 13 to 100 ways

The searches give no value beyond twelve ways. The curves they met (section 7) do give numbers with many ways, and each such number is an upper bound for a cabtaxi number. Bounds of this kind are published up to 57 ways: by Boyer (2008) up to 30, by Boyer and Wroblewski on Boyer’s page up to 42, and by Su (2016) from 43 to 57. This section carries them to 100 and says in what sense each number is the least of its kind.

**Lemma (ways and points).** Let n = M j³. The ways of n are the rational points of the curve x³ + y³ = M whose denominator divides j, each multiplied by j. In detail: a point (X/Z, Y/Z) in lowest terms with Z dividing j gives the way (X j/Z, Y j/Z), and every way arises once, when a point and its mirror image (Y/Z, X/Z) are taken as one.

Proof. If x³ + y³ = M j³ then (x/j, y/j) is a point of the curve, and in lowest terms its denominator divides j. If X³ + Y³ = M Z³ and Z divides j then (X j/Z)³ + (Y j/Z)³ = M j³. The two steps undo each other. ∎

This is Boyer’s splitting factor and Wilson’s magnification (section 7) said once for all the ways of a number. Two things follow from it.

*Taking a prime out.* If p divides j, the ways of M (j/p)³ are the ways of M j³ whose denominators divide j/p, each divided by p. So a number with r ways can hide a smaller number with r − 1 or r − 2 ways. Boyer and Wroblewski’s number with 35 ways is 3956875867 j³ with j = 2³ · 3³ · 5³ · 7² · 11 · 13² · 17 · 19 · 29 · 37 · 43 · 61 · 67 · 79 · 97 · 109 · 139 · 397 · 457. Taking 43 out of j costs one way, and taking 29 and 43 out costs two. The two numbers left are smaller than the published numbers with 34 and 33 ways, by factors of 567.5 and 1.925.

*The least number is a question about denominators.* On one curve, the least number with r ways is M j³ for the least j that at least r denominators divide.

**The family.** Take the 56 curves that hold the numbers with nine or more ways (section 7), with the independent points found on them (three to seven on a curve; cabtaxi12/insights/insights1.json). Form every whole-number combination of those points on which the curve’s height form is at most 140: 351,395 points. The height form is the program’s floating-point approximation of the canonical height, built from approximate heights of the independent points. So the limit is not a sharp cut at canonical height 140: over the 28,977 combinations with form value between 138 and 142, a second approximation, the height computed from the point itself, differs from the form value by at most 0.046. Keep the points whose denominator is made of primes below 100,000: 7,165 points. (The program tests each denominator against one fixed number made of those primes, each to a bounded power, and checks that the bound on the powers loses no point.) The family is every number M j³ on these curves, with its ways counted from the kept points. By the lemma a kept point is a way of M j³ exactly when its denominator divides j.

The height limit does not seem to cut anything off. The highest kept point has height 101, on 53 of the 56 curves none is above 80, and of the 211,249 enumerated points with height between 101 and 140 not one is kept. Raising the limit from 140 to 150 adds 77,773 combinations, and not one of them is kept either (candidates/check\_height\_limit.py; its output is height\_limit\_check.json).

**Result (upper bounds, checked in Lean).** For every r from 13 to 100 the file candidates/candidates\_13\_to\_100.txt gives a number n\_r with at least r ways, and candidates/candidates\_13\_to\_100\_ways.json.gz lists the ways. So Cabtaxi(r) ≤ n\_r. The Lean kernel checks all 88 lists, 4,972 ways in numbers of up to 709 digits (`Cab.cand_hasWays`, `Cab.cabtaxi_le_cand`), and candidates/check\_candidates.py checks them again in a second.

**Result (least in the family, a computation).** For every r from 13 to 100, n\_r is the least number of the family with at least r ways: the least M j³, over the 56 curves, such that at least r kept points have a denominator dividing j.

*How it is computed.* On one curve write j as a product of prime powers. Each level of a prime p costs ln p, and a point is served when every level its denominator needs has been bought. Wanted is the cheapest purchase that serves at least r points. For a fixed price L per point, the purchase that maximizes L × (points served) − cost is a maximum closure, and one minimum cut finds it (Picard, 1976). As L varies, these purchases are the corners of the lower convex hull of cost against points served, and each corner is the cheapest purchase for its number of points. Between two corners the cut gives a lower bound, and a branch and bound over single levels, bought or forbidden, closes the gap. The costs are whole numbers, ln p to 400 digits, which is enough to compare two numbers j below 10^380 without error. The program is candidates/find\_candidates.py. It solved 44,189 minimum cuts and 6,855 subproblems in about four minutes, and it carries a self-test of the optimizer against brute force: 2,922 small cases, no disagreement. No person has reviewed it.

**Against the published bounds.**

| Ways | The number here against the published bound |
| --- | --- |
| 13 to 32, 35 to 42 | Equal to the bound on Boyer’s page, digit for digit (28 values) |
| 33, 34 | Smaller than Boyer and Wroblewski’s, by factors of 1.925 and 567.5 |
| 43, 44 | Equal to Su’s |
| 45 to 57 | Smaller than Su’s, by factors from 12.65 at 45 ways to 1.2 × 10^28 at 57 ways |
| 58 to 100 | No published bound found |

Su’s paper says of its own bounds for 45 to 57 ways that they “can be improved easily by shifting the splitting factors properly”, and gives no improved values. The remark names the splitting factor 673, which Boyer had pointed out; the numbers here for 46 and for 48 to 53 ways use it. For the 30 values that agree, the published bound is the least number of this family, so it cannot be improved from these points. That is evidence for those bounds and not a proof. A smaller number with r ways would need another curve, a point that is not a whole-number combination of the listed points, a point above the height limit, or a prime of 100,000 or more in j.

Some of the 88 numbers:

| Ways | Digits | Curve M | Largest prime of j | Against the published bound |
| --- | --- | --- | --- | --- |
| 13 | 30 | 116776387 | 37 | equal |
| 14 | 34 | 1423214 | 61 | equal |
| 20 | 52 | 116776387 | 103 | equal |
| 30 | 86 | 3956875867 | 139 | equal |
| 33 | 101 | 3956875867 | 457 | smaller by 1.925 |
| 34 | 106 | 3956875867 | 457 | smaller by 567.5 |
| 42 | 158 | 3956875867 | 457 | equal |
| 44 | 175 | 3956875867 | 503 | equal |
| 45 | 183 | 3956875867 | 521 | smaller by 12.65 |
| 50 | 228 | 3956875867 | 1,459 | smaller by 3.6 × 10^8 |
| 57 | 288 | 116776387 | 1,129 | smaller by 1.2 × 10^28 |
| 58 | 296 | 116776387 | 1,129 | none published |
| 70 | 400 | 116776387 | 1,129 | none published |
| 80 | 493 | 116776387 | 1,447 | none published |
| 90 | 596 | 116776387 | 4,153 | none published |
| 100 | 709 | 116776387 | 8,167 | none published |

**Where the numbers sit, and how they grow.** All 88 lie on three curves: M = 116776387 (13, 15 to 18, 20 and 54 to 100 ways), M = 1423214, the curve of Cabtaxi(11) and Cabtaxi(12) (14 ways), and M = 3956875867 (19 and 21 to 53 ways). For 71 of the 87 steps from r − 1 to r the new j is a multiple of the old one on the same curve. The numbers have 30 digits at 13 ways, 228 at 50 and 709 at 100. One more way costs about 3 digits near 20 ways, 9 near 50 and 11 near 95. Over the whole range the number of digits is roughly 0.36 r^1.64, a fit that misses by up to 23%. No j uses a prime above 8,167, so the same 88 numbers are also the least ones of the smaller family with primes below 10,000.

*Kept-points conjecture.* On each of the 56 curves, every rational point whose denominator is made of primes below 100,000 is one of the kept points. On one curve such points are finite in number, by the theorem of Siegel and Mahler on S-integral points. The conjecture says that the list here is the whole of them. The evidence is the 211,249 enumerated points of height 101 to 140 and the 77,773 further combinations up to 150, with no kept point among them, and that every point the search for 12 saw on these curves is a whole-number combination of the listed ones (section 7). A point above the height limit with such a denominator, or a rational point outside the combinations, would refute it. If it holds, each n\_r is the least number with r ways on these 56 curves among the numbers M j³ whose j has no prime of 100,000 or more.

## Method on one page

The search walks rows, not pairs of cubes. A theorem says which rows a number with many ways must show up on, and a second result solves each row exactly.

1. **Cap.** Among any nine ways of a number n ≤ N, two lie on a row with product at most K = 6,162,136,409 (the Cap Theorem below).
2. **Rows.** Walk every row (A, A + d) with A and d coprime, A × d ≤ K and d ≤ 101,556,759, the whole part of the cube root of 4N. A row can hold a solution only when A and A + d are both norms of Eisenstein integers, so the other rows are skipped. Before the coprime and norm conditions the table has 117,111,997,439 pairs (A, d), and the run accounts for every one.
3. **Row solver.** The Row Theorem writes every solution on a row as a point of a small lattice, one lattice for each divisor of 3((A + d)³ − A³). The program lists the lattice points inside the region that n ≤ N allows and tests each with exact integers.
4. **Records.** Each pair of ways found is written once, from its own row, as (n, s1, s2). The search for N wrote 28,908,865,599 records for 27,340,183,057 numbers.
5. **Count.** Group the records by n and compute the cover number of each n. A number with cover number at least 2 is a candidate. There were 744,978,927. Count each candidate’s ways exactly: factor n and test every divisor s.
6. **Verdict.** By step 1 an eleven-way number at or below N has cover number at least 2, so it is a candidate. The only candidate with eleven ways is N.

Plain search has to list about 5 × 10^15 sums of two cubes to cover the same range. The rows are about 1.2 × 10^11, and the whole search took 2,713 processor-hours.

| Ways, counted exactly | Candidates |
| --- | --- |
| 3 | 724,046,886 |
| 4 | 17,621,310 |
| 5 | 2,854,903 |
| 6 | 396,508 |
| 7 | 53,001 |
| 8 | 5,698 |
| 9 | 584 |
| 10 | 36 |
| 11 | 1 |

Only the last two lines are complete counts. A number with nine or fewer ways can have cover number below 2 and then never becomes a candidate.

## The Cap Theorem

The Cap Theorem says which rows matter. It is proved here in full and checked in Lean 4, for every constant in the table and for both searches.

**Cap Theorem.** Let n ≥ 1 and let r be from 2 to 12. Among any r ways of n, two lie on a row (A, A + d), in one of the three pairings, with

```latex
(A\,d)^9 \;\le\; C_r^{\,9}\, n^4, \qquad\text{that is}\qquad A\,d \;\le\; C_r\, n^{4/9}.
```

| r | C\_r | r | C\_r |
| --- | --- | --- | --- |
| 2 | 0.8088261 | 8 | 0.2595259 |
| 3 | 0.5647847 | 9 | 0.2408251 |
| 4 | 0.4526417 | 10 | 0.2231077 |
| 5 | 0.3694243 | 11 | 0.2080211 |
| 6 | 0.3178907 | 12 | 0.1956982 |
| 7 | 0.2836535 |  |  |

For two ways the bound is exact: 27 (A d)⁹ ≤ 4 n⁴. So C\_2 stands for 4^(1/9) / 3^(1/3).

**At the size of the search.** Let N = 261858398098545372249216 and K = 6,162,136,409, the least whole number that is at least C\_9 × N^(4/9). Among any nine ways of a number n ≤ N, two lie on a row with A × d ≤ K.

**Corollary (cover numbers).** Let n ≤ N have m ways, with m ≥ 9. Whichever m − 9 ways are set aside, two of the others lie on a row under the cap. So a ten-way number has cover number at least 2, and an eleven-way number has cover number at least 3.

Proof of the corollary. Nine ways remain, and the theorem gives two of them on a row under the cap. So no m − 9 ways touch every join. ∎

### Proof

Take two of the ways, with sums s1 > s2, and write σ = s1 − s2 and t1 = x1 − y1.

**Step 1: a product formula.** The three sides that do not contain y1 are τ1 = x1 − x2, τ2 = −s2 and τ3 = x1 − y2. Because the four cubes add to zero,

```latex
3\,\tau_1\tau_2\tau_3 = \sigma\,(3y_1^2 - 3\sigma y_1 + \sigma^2).
```

A cube leaves the same remainder as its base on division by 3, so 3 divides σ. Hence τ1 τ2 τ3 = σ q with q a positive whole number, and

```latex
12\,q = 3\,(s_2 - t_1)^2 + \sigma^2 .
```

This is equation (5) of Wooley (1995) in other letters.

**Step 2: the gcds absorb σ.** Put g\_m = gcd(σ, |τ\_m|), v\_m = |τ\_m| / g\_m and d\_m = σ / g\_m. A number that divides a product of three numbers divides the product of its gcds with them, so σ divides g1 g2 g3. Therefore

```latex
(v_1 d_1)(v_2 d_2)(v_3 d_3) = \frac{q\,\sigma^4}{(g_1 g_2 g_3)^2} \le q\,\sigma^2 ,
```

and for some m we have (v\_m d\_m)³ ≤ q σ².

**Step 3: from v d to the row.** In each pairing the two sides add to σ and have opposite signs, because cubes increase with their base. So the two absolute values differ by σ, their gcd is g\_m, and the row of the pairing is (A, A + d\_m) with A ≤ v\_m. Hence A d ≤ v\_m d\_m.

**Step 4: a form without scale.** Put β = s2 / s1, ρ = t1 / s1 and u = 1 + 3ρ². Then 4n = s1³ u and 12 q σ² = s1⁴ G with

```latex
G(\beta,\rho) = \bigl(3(\beta-\rho)^2 + (1-\beta)^2\bigr)(1-\beta)^2 .
```

By steps 2 and 3, (A d)⁹ ≤ (q σ²)³ = s1¹² G³ / 1728, and n⁴ = s1¹² u⁴ / 256. So (A d)⁹ ≤ 4 F³ n⁴ holds for this pair as soon as

```latex
G^3 \le 27\,F^3\,u^4 . \qquad (\ast)
```

**Step 5: classes and boxes.** For a way with sum s put a = s / (4n)^(1/3), a number above 0 and at most 1. Cut that range into r − 1 classes. Two of the r ways fall in one class, above l and at most h. For that pair, in the letters of step 4, h³ u ≥ 1 > l³ u and β³ > l³ u.

Two facts do the rest. First, for fixed ρ the value G falls as β rises from 0 to 1: with z = 1 − β and c = 1 − ρ it equals z²(3(c − z)² + z²), which rises with z ≥ 0. Second, a square (b − ρ)² on an interval of ρ is largest at an end.

In the first class l = 0. Then G ≤ G(0, ρ) = u, and u³ ≤ 27 F³ u⁴ because 27 F³ u ≥ 27 F³ / h³ ≥ 1 when the first cut is at most 3F.

In each other class the range of ρ is covered by boxes r0 ≤ ρ ≤ r1. For a box choose a fraction b0 with b0³ ≤ l³ (1 + 3 r0²). Then β > b0, and with W the larger of (b0 − r0)² and (b0 − r1)²,

```latex
G \le \bigl(3W + (1-b_0)^2\bigr)(1-b_0)^2 , \qquad
\Bigl(\bigl(3W + (1-b_0)^2\bigr)(1-b_0)^2\Bigr)^3 \le 27\,F^3\,(1+3r_0^2)^4 \le 27\,F^3\,u^4 .
```

The middle inequality is one test on fractions per box. A certificate is a value of F, the cuts and the boxes. When every test passes, (∗) holds in every class, and the two ways that share a class lie on a row with (A d)⁹ ≤ 4 F³ n⁴. ∎

For two ways there is one class and no box: G ≤ u and u ≥ 1 give G³ ≤ u⁴, which is (∗) with F = 1/3.

### The certificates

Each statement has its own certificate. One program wrote them all (gen\_cert.py). A second program that shares no code with it checks them (verify\_cert.py). Lean checks them a third time, box by box, in exact fractions.

| Statement | File | Classes | Boxes |
| --- | --- | --- | --- |
| Nine ways, n ≤ N, cap K | cert9.json | 8 | 157 |
| Ten ways, n ≤ N, cap K, short form | cert10.json | 9 | 31 |
| Ten ways, n ≤ N12, cap K12, for the search for 12 | cert12.json | 9 | 176 |
| r ways, every n, for r = 3 to 12 | certC3.json to certC12.json | r − 1 | 5, 59, 86, 89, 115, 129, 157, 176, 166 and 162 |

The nine-way bound at K has almost no room: its F lies less than one part in a million above the true maximum. It still closes with 157 boxes. The worst case of each class sits at its edge, and the bound falls away from there, so the boxes can widen as they move off.

The value itself needs less. The count step counted every number with cover number at least 2, and eleven ways give cover number 2 already from the ten-way bound. That bound has 26% of room at K and closes with 31 boxes. The short certificate is kept for a reader who wants the smallest thing to check.

### What the data show

On all 4,309,294 pairs of ways with n ≤ 1.4 × 10^14 the two-way bound held. The smallest of the three values v × d was never more than 0.7675 × n^(4/9), and the row product is no larger than v × d. The middle step of the proof is sharp: the cube root of q σ² reached 0.80881 × n^(4/9).

One consequence is used later. Every pair of ways of every n ≤ 17148312372963787071384 (about 1.7 × 10^22) lies on a row under the cap of the search, because 4 n⁴ ≤ 27 K⁹ there. So below that bound the records hold every pair of every number.

### What Lean checked

| Lean theorem | Statement |
| --- | --- |
| `Cab.cap_theorem` | The Cap Theorem, for r from 2 to 12 and every n. |
| `Cab.pair_cap_exact` | Two ways: 27 (A d)⁹ ≤ 4 n⁴. |
| `Cab.nine_cap_rows` | Nine ways of n ≤ N: a row with A × d ≤ 6162136409. |
| `Cab.ten_cover_two_rows` | Ten ways of n ≤ N: cover number at least 2. |
| `Cab.eleven_cover_three_rows` | Eleven ways of n ≤ N: cover number at least 3. |
| `Cab.eleven_cover_two_rows` | Eleven ways of n ≤ N: cover number at least 2, from the 31-box certificate alone. |
| `Cab.cover_rows` | The cover-number rule, for any certificate. |
| `Cab.coverTwo_of_ways`, `Cab.ways_list_complete` | Completeness by number of ways (section 8): a number n ≤ N with r + 1 ways and C\_r⁹ n⁴ ≤ K⁹ is a candidate, so the list of such numbers is complete up to that bound. |
| `Cab.scaled_cover` | The scaled-cover lemma of section 7(b). |
| `Cab.taxicab7_gt_of_scan` | Given the scan for 12 and a count with no seven-way candidate in positive cubes up to X\_7: Taxicab(7) > X\_7 (section 9). |
| `Cab.cabtaxi_le_cand` | Cabtaxi(r) ≤ n\_r for the 88 numbers of section 10. |

The row in these theorems is the one the program uses: the smaller reduced side times the reduced difference.

**Credit.** Claude derived the two-way bound, and ChatGPT sharpened its constant to the exact one. The eleven-way case is ChatGPT’s, found while it refereed the two-way bound. The general statement, the certificates and the Lean proofs are Claude’s. The product formula and the gcd step are Wooley’s (1995).

## The Row Theorem

The Row Theorem solves one row by a formula. Nothing on a row has to be searched for, and nothing on it can be missed. It is proved here and checked in Lean 4. In the project’s notes and letters it is called Proposition R.

### The question

On 21 December 2026, at about 11:50 pm Central by his own record, Ben Diebold put this to ChatGPT, whose approach was to solve one Pell equation after another:

> We keep solving millions of Pell equations that are really variations of the same problem. What if we stopped treating them as separate equations? Each row has a mathematical structure that doesn’t change when we change the scale. Could we extract that structure, find the fundamental building blocks, and describe every possible solution using those building blocks? Instead of searching through every scale, could we find a finite set of divisors that determines where all the possible solutions must live? If those solutions form mathematical lattices, and we know how large the numbers are allowed to get, couldn’t we draw a boundary around each lattice and search only the points inside it?

The Row Theorem answers yes to each part: one structure for every scale, a finite set of divisors, lattices, and a boundary. Claude derived the theorem and its proof in a separate thread between 12:20 and 1:15 am on 22 December, without having seen that message. Claude’s plan for the search, written earlier the same evening, already said the program would solve a small grid problem for each row. A solver of this kind for two positive cubes was already in use, in this project’s earlier attempt on Taxicab(7) and in Ozturk’s public Taxicab(7) project. So the message is not a claim that the ingredients were unknown. It is the first place where the whole shape is stated for this problem.

So the credit reads: conjectured by Diebold, proved by Claude.

### Statement

Notation. Let ω = (−1 + √−3)/2, with norm N(x + yω) = x² − xy + y² and trace Tr(x + yω) = 2x − y, and let θ = 1 + 2ω = √−3. To an ordered pair of integers (Y0, Y1) attach α = Y1 + (Y1 − Y0)ω. Then

```latex
Y_0 + Y_1 = \mathrm{Tr}(\alpha), \qquad Y_0^3 + Y_1^3 = \mathrm{Tr}(\alpha)\, N(\alpha).
```

Four integers Y0, Y1, Y2, Y3 whose cubes add to zero lie on the row (A, B), for coprime 0 < A < B, when Y0 + Y1 = A h and Y2 + Y3 = −B h with an integer h ≠ 0. With α for (Y0, Y1) and β for (Y2, Y3) this says Tr α = A h, Tr β = −B h and A N(α) = B N(β).

**Row Theorem.** Fix one a of norm A and one b of norm B in each class up to units. The quadruples on the row (A, B) are exactly those with

```latex
\alpha = j\, b\, c_0\, e, \qquad \beta = j\,\varepsilon\, a\, c_0\, \bar e, \qquad c_0 = \frac{L}{H}, \quad L = \theta\,\overline{P}, \quad P = B\,b\,e + \varepsilon A\, a\,\bar e ,
```

where a and b run over those representatives, ε = ±1, e is an Eisenstein integer divisible by no rational prime, H is the largest integer dividing L, and j is a nonzero integer. Choices that give h = 0 are dropped. Moreover H divides 3(B³ − A³).

### Proof

**Every such choice lies on the row.** P ≠ 0, because N(B b e) = B³ N(e) differs from N(A a ē) = A³ N(e). Next Tr(c0 P) = N(P) Tr(θ)/H = 0, which reads B Tr α + A Tr β = 0. As A and B are coprime, Tr α = A h and Tr β = −B h for an integer h. Last, N(α)/N(β) = B/A, so the cubes add to h (A N(α) − B N(β)) = 0.

**Nothing else lies on the row.** Take α, β on the row, let γ be their gcd in Z\[ω\], and write α = γα′, β = γβ′ with α′ and β′ coprime. Then A N(α′) = B N(β′), so N(α′) = Bk and N(β′) = Ak for a whole number k ≥ 1. Let e be a gcd of α′ and k. Four facts about e follow.

1. A common divisor of α′, its conjugate and k is a unit. It divides k, which divides N(β′) = β′ times its conjugate. It is coprime to β′, because it divides α′. So it divides the conjugate of β′. It also divides the conjugate of α′, and those two conjugates are coprime.
2. N(e) = k. By fact 1, e and ē are coprime. Both divide k, so N(e) = e ē divides k. In the other direction write e = α′ x + k y. Then N(e) is N(α′) N(x) plus a multiple of k, and N(α′) = Bk, so k divides N(e).
3. No rational prime divides e. An integer that divides e divides α′, its conjugate and k, so by fact 1 it is ±1.
4. ē divides β′. It divides k, hence β′ times its conjugate, and it is coprime to the conjugate of β′ because it divides the conjugate of α′.

So α = γ b′ e and β = γ a′ ē with N(b′) = B and N(a′) = A. Write b′ = v b and a′ = v′ a with the chosen representatives a, b and units v, v′, and v′/v = ε ω^i. Replacing e by ω^i e and γ by c = γ v ω^(−i) gives α = c b e and β = ε c a ē, because ω³ = 1.

The two trace conditions now say Tr(c P) = 0. The numbers of trace zero are the integer multiples of θ, so c P = mθ and c = (m/N(P)) L. The rational multiples of L in Z\[ω\] are the integer multiples of c0, so c = j c0.

Last, e ↦ L(e) is linear over the integers with determinant ±3(B³ − A³). If L(e) = H c0 with no rational prime dividing e, then det(L) e = H adj(L) c0, so H divides det(L). ∎

### Why only norm rows

The proof gives a and b with N(a) = A and N(b) = B. So a row holds a solution only when A and B are both norms of Eisenstein integers. The program recognises a norm by one rule: every prime that leaves remainder 2 on division by 3 divides it to an even power. Every norm passes that rule, because such a prime, if it divides a norm, divides both coordinates. So skipping the rows that fail the rule loses nothing.

### The search on a row is finite

Put Z = ε ā b e², Φ = Tr Z and D = 3(B³ − A³). A direct computation gives

```latex
Y_0 - Y_1 = -\frac{j}{H}\left(2B^2 N(e) + A\,\Phi\right), \qquad H\,N(c_0) + \frac{D}{H}\,N(e) = \frac{3B\,|Y_0 - Y_1|}{|j|} .
```

Since |Φ| ≤ 2√(AB) N(e), the form 2B² N(e) + AΦ is positive, and if every |Y\_i| is at most C then N(e) ≤ C H/(B² − A^(3/2) B^(1/2)) and N(c0) ≤ 6BC/H. For two ways of n ≤ N one may take C = (1 + √(4N/3))/2. For each divisor H of D the candidates form a lattice: all e with L(e) ≡ 0 mod H, or, when H exceeds D/H, all c0 with adj(L) c0 ≡ 0 mod D/H. The program uses the first identity directly. It walks each lattice inside the ellipse 2B² N(e) + AΦ ≤ 2CH, which lies inside these bounds, and it confirms every solution in exact integers.

### What it is worth

- **Completeness.** A searched row cannot hide a solution. That is link 3 of the chain.
- **Speed.** The whole search took 2,713 processor-hours. Plain search of the same range was measured at about 200,000 with untuned code. ChatGPT’s solver, which treats every scale of a row as its own Pell equation, needed about 275 times more computing than the row search by its own estimate, and 1,103 processor-seconds against 88 on four test blocks.
- **Reach.** By rows, the search for Cabtaxi(12) is about 54 times this one. By plain search it is 361 times.

### What Lean checked

| Lean theorem | Statement |
| --- | --- |
| `Cab.row_theorem` | Every quadruple on a row has parameters, for every choice of a and b in their classes. |
| `Cab.RowParam.sound` | Every choice of parameters gives a quadruple with zero sum of cubes and sides A h and −B h. |
| `Cab.RowParam.H_dvd` | H divides 3(B³ − A³). |
| `Cab.RowParam.ellipse`, `Cab.RowParam.second`, `Cab.Qu_pos` | The two identities, and the form 2B² N(e) + AΦ is positive. |
| `Cab.RowParam.bound_e`, `Cab.RowParam.bound_c0` | The two regions the program walks. |
| `Cab.onRow_marked` | A row that holds any quadruple passes the rule of the norm table. |
| `Cab.scanComplete_of_rowsSolved` | If every row of the table is solved, every pair of ways under the cap is recorded. |

The Eisenstein integers are built from scratch in Lean as a Euclidean domain (file Eis.lean).

**Status.** Conjectured by Diebold on 21 December. Stated and proved by Claude on 22 December. Refereed by ChatGPT the same day: it reported every step as verified, and its checker rebuilt the parameters from 64,008 real cases with no failure. Checked in Lean on 24 December. Lean does not check that the C program follows the theorem.

## The Area Theorem

The search does not use this result. It is stated here because it came out of the same work and may be new. It is not in Lean yet.

**Area Theorem.** Let A\_m and B\_m be the two reduced sides of pairing m. For every pair of ways of n, some pairing has A\_m × B\_m ≤ √(n/3). The proof covers n ≥ 40,000, and a direct check covers the 93 pairs of ways below that.

The proof rests on an exact identity. With one q for each of the four coordinates, P = s1 s2, and an explicit positive polynomial E in s1, s2 and n,

```latex
q_0\,q_1\,q_2\,q_3 = \left(\frac{E}{9P}\right)^{2}.
```

The constant looks best possible. The largest value of the least A\_m × B\_m over √n found by computer is 0.57674, at n = 117,156,306,385,027, against 1/√3 = 0.57735. The full statement and proof are in the companion note listed under Files.

## The computation

The search for N ran on Modal on 24 December 2026, from 01:42 to 04:48 Central time, with up to 3,958 chunks running at once. It used 2,713 processor-hours and wrote 694 GB of records. The whole search was then run twice more, as set out below under “The search run three times”.

| Quantity | Value |
| --- | --- |
| Search limit N | 261858398098545372249216 |
| Cap K | 6,162,136,409 |
| Largest d | 101,556,759 |
| Pairs (A, d) in the table | 117,111,997,439 |
| Chunks of the plan | 16,279 |
| Pair records | 28,908,865,599 |
| Numbers with at least one record | 27,340,183,057 |
| Candidates (cover number at least 2) | 744,978,927 |
| Candidates with eleven ways | 1, the number N |

Each chunk ran the same C program (rs14.c) on its own slice of the table. For each chunk the run kept a checksum of the raw output, a fingerprint that does not depend on record order, and the number of pairs (A, d) it walked. The count step then sorted the records into 256 buckets by number, computed cover numbers, and counted the ways of every candidate. A ledger with one line per chunk is in the release (chunks\_m11.csv), so any chunk can be rerun and compared.

### Checks made

| Check | Result |
| --- | --- |
| Pairs (A, d) walked by each chunk against the plan | 16,279 chunks, 0 wrong, total equal to 117,111,997,439 |
| Ledger of chunks against the run totals | Record counts add up to 28,908,865,599; the chunk fingerprints combine to the run fingerprint |
| Records kept from scan to count (fingerprints) | Equal |
| The 37 numbers with ten or more ways, every way cubed back | 0 bad ways |
| Second count with separate code (Python) | All 256 buckets agree; 0 bad records; 0 way counts differ; 549 numbers counted without factoring, 0 differ |
| Ways of all 744,978,927 candidates recounted by a second factoring program (C) | Same table of counts; same 37 numbers |
| Census: a third pass over all 28,908,865,599 records, separate code (NumPy) | Numbers by ways seen equal the first count in every column. Below 1.7 × 10^22 all 9,165,814,005 numbers have every pair of their ways recorded, 0 failures. The first number with m ways is Cabtaxi(m) for m = 2 to 10 |
| Census of the Cabtaxi(10) run against the census of this run | Identical in every cell up to 10^19 |
| Plain search in 7 windows between 3 × 10^19 and N | 11,590 pairs found; the 11,589 under the cap equal the search’s records, 0 missing, 0 extra; 1 pair is over the cap |
| Hollerbach’s counts of primitive ten-way numbers, of April 2010 and March 2011 on Boyer’s page: 6 below 10^22, 8 below 2.61858 × 10^22 | Same counts |
| Boyer’s May 2008 list of primitive ten-way numbers below N | Same 18 numbers |
| Row search against plain search for every n ≤ 1.4 × 10^14 | 4,309,294 pairs, 0 missing, 0 extra |
| Four blind blocks of rows against an independent engine (ChatGPT’s, built on Pell equations) | 45,029 pairs, files identical byte for byte |
| Known values | Cabtaxi(8), (9) and (10) come out |
| Same chunk on an AWS machine and on Modal | 508 of 508 files identical byte for byte |
| Three chunks rerun on a third machine with another compiler, from the release files alone | Table of norms and all three chunk files identical to the ledger |
| Every certificate and every generated Lean file rebuilt from its script | Byte for byte the same |

### The search run three times

| Run | Where | Search program | Split of the table | Rows covered | Pair records | Fingerprint of the records |
| --- | --- | --- | --- | --- | --- | --- |
| First, 24 December | Modal, thousands of one-core containers, gcc 14.2 | rs14.c | 16,279 chunks | 117,111,997,439 | 28,908,865,599 | s1 17970892862347484816, s2 5387199463838281392, xor 12803991171877715900 |
| Second, 24 to 25 December | AWS, one 192-core machine, gcc 16.2, its own driver | rs14.c, compiled there | 90,532 jobs, cut by another rule | 117,111,997,439 | 28,908,865,599 | The same |
| Third, 24 to 25 December | Modal | rs17.c, with the lattice step rewritten | 16,279 chunks | 117,111,997,439 | 28,908,865,599 | The same, and the same in each of the 16,279 chunks |

The fingerprint is three 64-bit sums over all records. It does not depend on the order of the records or on how the table is split. So equal counts and equal fingerprints mean the same set of records.

**The second run** was set up separately. The three C programs were compiled again on the AWS machine, the table of norms was built again there and has the same checksum, the table of rows was cut into 90,532 jobs by a different rule, and a different driver ran the jobs and added up the results. No job failed. It took 2,051 processor-hours against 2,713. It shares the source of the search program with the first run and nothing else, so it tests the platform, the compiler, the split and the bookkeeping. It does not test the method.

**The third run** was made to test a faster program written for the Cabtaxi(12) search. For every system of a row, the Row Theorem names one lattice for each divisor H of a number D. rs14.c builds each of those lattices from nothing. rs17.c walks the divisors as a tree, one prime at a time. Each lattice is built from its parent, and each basis vector carries the exact quotient that proves it lies in the lattice. A whole branch is dropped when its parent already has no vector short enough to reach any search region below it. That drops 39% of the lattices, and the program is 2.16 times as fast: 1,233 processor-hours in the search program against 2,668. Rows solved, systems, lattices, empty lattices, quadruples and records are equal in the two runs. The number of lattice points looked at differs by 626,023 in 5.7 × 10^14, because the edge of the floating-point safety margin depends on which basis of a lattice is used. The same program also reran the searches for 9 and 10, with equal fingerprints.

The third run tests the rewritten lattice step against the old one over the whole table. It does not test what the two programs share: the Row Theorem’s formula as coded, the walk over the points of each lattice, and the record writer.

### The search for 12

The search for N12 ran on Modal from 25 December 2026, 17:14 UTC, to 27 December, 02:38 UTC, on up to 3,000 processors. How it was prepared is told below under “Preparing the search for 12”. What follows is the run.

| Quantity | Value |
| --- | --- |
| Search limit N12 | 1796086752557922708257372544 |
| Cap K12 | 289,433,581,691 |
| Largest d | 1,929,578,421 |
| Pairs (A, d) in the table | 6,354,356,065,503 |
| Jobs of the plan | 352,584 (810 of them single rows run in 5,598 parts) |
| Rows that had to be solved | 137,642,532,933 |
| Lattice points looked at | 66,213,217,138,465,615 |
| Pair records | 933,042,863,095 (22.4 TB, in 294,793 files) |
| Numbers with at least one record | 893,981,193,343 |
| Candidates (cover number at least 2) | 18,775,244,555 |
| Candidates with twelve ways | 1, the number N12 |
| Processor-hours of the scan | 91,881 |

**The scan.** Each job ran the program rs18.c on its own rectangle of the table and kept, in a small status file, the number of pairs (A, d) it walked, its counters and the order-free fingerprint of its records, taken from its own disk before the records were stored. The ledger has one line per job. Every job reports exactly the number of pairs of its rectangle, and the lines add up to the table.

**Checks of what was stored.** The jobs ran on machines that can be stopped at any moment, and wrote to shared storage. During the run it turned out that on this storage a file’s name and size can be visible before its data: a reader then sees a file of the right length filled with zeros, and if the writer is stopped in between, the zeros stay. Two status files were found in that state, deleted, and their jobs run again. Because of this, everything stored was checked against numbers taken before it was stored, or by computing it again: all 351,774 whole jobs have a stored file with the size and fingerprint of their status; the 810 rows that ran in parts were merged again from their parts and equal what is stored; and all 5,598 parts were computed a second time, with the same counters and fingerprints. So the largest rows, with 24.6% of all records, were searched twice.

**The count.** The record files are sorted, so the count merges and never sorts. The files were laid out in 1,026 units and sorted into 1,024 ranges of numbers, cut at points taken from an even sample of the records. Every file was read with the fingerprint of its job, and the fingerprint of all records is the same going into the ranges and coming out. Then each range was counted twice from one copy of its files. The first program merges the range, groups the records by number, computes the cover number of each number, and for every candidate works out the factors and counts all ways. The second program regroups the same files another way and counts with a different way counter. Both list every number with nine or more ways with all its ways.

**The two counts agree** on every range in records, numbers, candidates, the table of exact ways and a digest over every candidate with its ways. On one range, the last, the second count flagged a difference in one table, pair records per number. The first program files every number with 64 or more pair records under 64; N12 has twelve ways and so 66 pair records, and it lies in the last range. The second program’s table says 66. The first program’s own list line for N12 says 66 as well, and both programs list the same twelve ways. In the rehearsal on the records of 11 the most was 55, so the cap in that table never showed.

**A third count.** For the 13,734 numbers with nine or more ways, a short program in plain Python, with SymPy for the factoring, lists all ways from the divisors. Each number has exactly the listed ways.

**Known values.** The smallest numbers in the list with nine, ten and eleven ways are Cabtaxi(9), Cabtaxi(10) and Cabtaxi(11).

**A rehearsal.** Before the run, the count programs were run from start to end on the stored records of the search for 11, laid out like a scan of 12. They gave the published count of 11 in every compared figure.

**What the run cost in time.** The scan took 33 hours. The count took 7.7 hours, more than twice what was planned: sorting 22.4 TB into ranges was limited by how fast the storage takes writes, about 1.7 GB a second in total however many machines write. That cost time and not correctness.

### Rounding in the search programs

The search programs decide three things in floating point: which basis of a lattice to use, whether a lattice or a whole branch of the tree can hold a point at all, and where each row of lattice points starts and ends. Every solution is then confirmed in whole numbers, so rounding cannot add a wrong record. It could only lose one, by cutting off a point that should have been tested. The safety margins in the programs are there to prevent that. Besides the reruns, two things stand behind them.

**An error analysis by ChatGPT (OpenAI).** On 28 December 2026 ChatGPT reviewed the three search programs as released, rs14.c, rs17.c and rs18.c, for exactly this question. Its report and its check files are in review/roundoff/, as delivered (its README gives the commands for a copy that lies beside the release folder; from inside the package that folder is two levels up). Its conclusion: with round-to-nearest arithmetic, doubles of 53 bits and long doubles of at least 64 bits, with or without fused multiply-add, no step of the three programs loses a point that has to be tested. The core of it: for a row write r = B/(B − A). The relative rounding error of a form value is at most 13 × 2^−64 × (4r + 1), which is never more than 6% of the margin the program allows. The report follows that bound through the reduction of the bases, the test that drops a branch, the ends of the rows of points, and the quick screen of a point. It is a proof about the source code under stated conditions: the arithmetic just named, the processor’s default rounding, which the programs never change, and builds that keep the order of operations. It does not check compiled machine code.

**What was checked here.** The report is the work of one AI system. What follows is a check of it by another, Claude, with programs of its own; ChatGPT’s scripts were not run. No person has checked either.

- *The numbers of the report.* The two coordinate caps, 295,442,266,273 and 24,468,256,664,218, and the largest d, 101,556,759 and 1,929,578,421, come out as the report states. On the worst row of each search the error bound is 1.7% of the margin for 11 and 5.3% for 12. The argument for the test that drops a branch, and the main inequality for the ends of the rows of points, were followed by hand. The constants at the ends of the rows and the ranges of the integer steps were not rederived line by line.
- *The rows that ran in parts* (checks/check\_split\_rows.py; its output is cabtaxi12/results/split\_rows\_check.json). A heavy row was run in k parts, and part p takes the lattice rows j ≡ p (mod k), counted in the reduced basis of each lattice. So the parts cover a row only if every part reduces every lattice to the same basis, and the parts ran on machines with different processors, each with its own build of the program. The 810 rows that ran in parts have 7,240 systems and 639,632 lattices. A copy of rs18.c that writes down every reduction and visits no point was built ten ways, with four sets of compiler options and for six processor types, and wrote the same file every time. Every one of the 639,632 reductions was then done again in whole numbers, and the program’s basis is the same every time. On the way there are 1,935,692 comparisons of two lengths and 1,604,470 rounded quotients. All but 1,569 of the comparisons are exact in the program’s precision. 14,284 quotients lie exactly half-way between two whole numbers, with exact operands, and there the rounding rule of the C library decides. Every other decision clears its boundary by more than 60,000 times the bound on its rounding error. So any build that rounds as assumed reaches the same bases. The lattices visited are exactly the divisors of D for all 7,240 systems.
- *The same rows, counted whole.* A second copy of rs18.c sets the rows and ranges of every lattice as released and counts the points instead of visiting them. Run on each of the 810 rows whole, with one basis, it counts for every row exactly the number of points that the parts reported in the ledger of the run: 3,346,644,834,065,122 in all.
- *The builds of the first search.* The ledger of the first search records six different fingerprints of the compiled rs14 among its 16,279 chunks. The rebuild log in the report has the same six, one for each of six processor types. That rebuild needs the same compiler and was not repeated here.

**Two comments in the programs are wrong as written.** The programs are in the release exactly as they ran, comments included, so the corrections are made here and not in the sources.

1. Where a row is set up, rs15.c, rs17.c and rs18.c say that the two forms have condition number at most 1.34 B/(B − A) + 1. That is the bound when lengths are measured with the Eisenstein norm. In the coordinates the programs store, the condition number can reach 4B/(B − A). An example: A = 1, B = 3, a = 1, b = 2 + ω, ε = 1 gives the form 21x² − 24xy + 18y², with condition number 4.27, against 3.01 from the comment and 6 from the right bound. The margin the programs use is computed from the comment’s figure. By the report it is still wide enough: that is the 6% above.
2. At the quick screen of a point, rs14.c, rs15.c, rs17.c and rs18.c say that for a true solution the two Eisenstein numbers have size at most 1.2 Cmax, so that the doubles of that step are exact. The safe bound is √3 × Cmax. The conclusion stands with it: 4√3 × Cmax is below 2^48, so every number of that step is still exact in a double.

Two looser wordings elsewhere are of the same kind. find\_candidates.py and its report call the value of the height form the canonical height; section 10 says what it is. Comments in cab12e.py and ds\_lists.py describe the numbers with no common factor as “not a smaller number scaled by a cube”; section 6 gives the definition.

## Lessons from the two searches

What the two searches taught, apart from their results. The script cabtaxi12/insights/lessons.py recomputes the figures of this section from files of the release; its output is lessons.txt.

**The answers were on small rows, and the time went to large ones.** The search for 12 had to solve every row with A d ≤ 289,433,581,691. Every number with nine or more ways would have been found on the rows with A d ≤ 7,320 (Results, section 7(b)). The jobs that lie wholly on rows with A d ≤ 10,000 took 1,665 processor-hours and all jobs that touch such rows took 2,245, about 2% of the 91,881. By the size of A: the rows with A below 10^5 took 41% of the hours and gave 97.3% of the records; the rows with A from 10^7 on took 18% of the hours and gave 0.0015% of the records; the rows with A from 10^9 on took 2,381 hours and gave no record. Among the pairs of numbers up to 9.9 × 10^25, where every pair is on record, half have an own row with a product of at most 100,000, and 99.5% of at most 10^10. The large rows are searched because the theorem asks for them, and not because pairs are expected there.

**The proved bound leaves little room.** The two-way constant is within 0.14% of the best possible (Question 1). For the many-way constants no better bound is known. One change is free: a number with twelve ways has cover number 2 already under the constant for eleven ways, so a search for m ways can use C\_(m−1) in place of C\_(m−2), because the count takes every number with cover number 2 as a candidate. That lowers the cap by 7%.

**Most of the search is set-up.** The search for 12 built its rows from 8.39 × 10^14 lattices, 6,095 a row on average, and the tree step skipped 42% of them. A fit of the times of the jobs puts about 70% of the time in the set-up of lattices and about 30% in the 6.6 × 10^16 lattice points. A faster program has to start with the lattices.

**How the work grows.** From 11 to 12 the bound grew 6,859 times. The processor-hours of the same family of programs grew 74.5 times, from 1,233 to 91,881, which is the power 0.49 of the bound. The records grew 32.3 times, the power 0.39. On one row the work grows as the square root of the bound: on each of the 177 rows that are a job of their own in both searches, the lattice points grew 82.8 times, the power 0.5000. Scaled the same way, a search for thirteen ways up to the best known number, 171.5 times N12, would take about twelve times the search for 12, about 1.1 million processor-hours, and give about 7 × 10^12 records. Its rows with A d ≤ 10,000 alone would take 22,000 to 29,000 hours. These are scalings and not a sample of that table.

**Running it.** After the scan the storage set the pace, and not the arithmetic: sorting the records into ranges took 4 hours and the two counts 3.6, while the arithmetic of the first count was 343 processor-hours. Machines that can be stopped at any moment gave the scan a long tail, because a stopped job went to the back of the queue, and they left two files filled with zeros, so that everything stored had to be checked again (The search for 12). The scan was forecast at 75,000 to 80,000 processor-hours and used 91,881, and the sort was planned at under an hour. A forecast should come from a test at full size and with all machines at once. Three more passes read all the records after the count, for the lists of four or more ways, the statistics and the lists down to two ways; with the questions known beforehand one pass would do. The records are stored twice, as written and sorted into ranges, and the sorted copy holds everything.

**What the claims need most** has not changed (What is not verified): a second full run of the search for 12, which needs to keep fingerprints only, and a reader who checks the theorems and the Lean statements against this write-up.

**What would shrink the next search**, largest first: a proof that a number with many ways must show on small rows, which would cut the search about fifty times and which this project does not have (section 7(b) says what is proved and what is not); a faster set-up of the lattices; the constant C\_(m−1); and writing the records already sorted into ranges, with one pass after the count.

## What is not verified

No person outside this project has checked anything here. Lean has checked the mathematics. The open items, heaviest first:

- **The search program.** Lean checks theorems, not C code. No person has reviewed rs14.c. It sets lattice ranges in floating point with safety margins and confirms every solution in exact integers. That it visits every parameter the Row Theorem names rests on the tests listed above. The third full run replaced its lattice step and found the same records. The floating-point steps of the three search programs now have an error analysis, written by one AI system and checked in part by another (Rounding in the search programs). No person has checked it, and it covers the rounding only, not the rest of the code.
- **The search for 12 ran once.** For 11 the whole search was run three times. For 12 only the 810 largest rows were run twice. A second full run of the search for 12, or a run by someone else, is the check this claim most needs.
- **The program for 12.** rs18.c is the program of the third run for 11 with one more change, and it is as unreviewed as the others. Its tests are listed under “Preparing the search for 12”.
- **The count programs.** For each search, two programs agree on every candidate. None has been reviewed by a person.
- **Independent rerun.** Nobody outside the project has rerun either search. All three full runs for 11, and the run for 12, are the project’s own. The AWS run uses the same program, so it tests the platform, the compiler and the split. The third run changes the lattice step and nothing else.
- **The Lean statements.** Lean checks that the proofs prove the statements as written. No second reader has compared those statements with this write-up.
- **The Area Theorem.** It has a written proof and exact computer checks. It is not in Lean, and the search does not use it.
- **Section 7.** The observations there are numerical, and the claims do not rest on them. The predicted constants (the real densities, the product over primes, the step from all pairs to primitive pairs), the fits, and the canonical heights on the 56 curves were worked out by the AI system and checked only by the programs in `cabtaxi12/insights/`. No person has checked them. The lower bounds for the ranks are numerical, with no rigorous error bound, and no rank is bounded from above.
- **Sections 8 to 10.** They were worked out, programmed and written by the AI system on 27 December 2026 and have been checked by no person. The bound for Taxicab(7) rests on the one run of the search for 12, exactly as the second claim does. The numbers of section 10 are upper bounds, which Lean checks; that each is the least of its family rests on a program that has a self-test and no reviewer, and the family has the limits stated there. Su’s multipliers, Butler’s lists and Boyer’s bounds were checked on 27 December 2026 against the sources themselves, opened in a browser: the LaTeX source of Su’s paper on the journal’s site, Butler’s two pages, and Boyer’s page with its file of bounds. The AI system did that reading; no person has. One web search found no published bound above 57 ways and no later lower bound for Taxicab(7); that is not proof that none exists.
- **Literature.** The three papers cited for the row idea were read as automatic summaries, not in full. Whether the Cap Theorem or the Row Theorem is already known is not established.
- **Earlier claims.** OEIS, Wikipedia, searches of arXiv and Zenodo, and Boyer’s page show no claim of this value. On 24 December 2026 a search of MathOverflow for cabtaxi gave no posts, the three posts on Mathematics Stack Exchange that use the word are about other things, the NMBRTHRY subject lines back to November 2022 have nothing on cabtaxi numbers, and Google finds the number itself only on Boyer’s page. The older NMBRTHRY and SeqFan archives were searched only through Google, which found nothing. A public benchmark, Math Witness, lists this number as the best known value with eleven ways and gives Cabtaxi(10) + 1 as the lower bound. None of this proves that no claim exists.

## How to falsify the claim

One counterexample of any of these five kinds ends a claim. They are written for the first claim; for the second read N12, twelve ways, ten ways and the cap 289,433,581,691.

1. A number below N with eleven ways. Eleven lines of arithmetic settle it.
2. Nine ways of some n ≤ N with no row under the cap, or a gap between the Lean statements and the theorems as written here.
3. Four integers on some row (A, B) whose cubes add to zero and that the Row Theorem does not produce.
4. A pair of ways of some n ≤ N whose own row is under the cap and that is missing from the records. Any chunk can be rerun and compared by its checksum.
5. A plain exhaustive search up to N, by any method, that disagrees. A GPU search over about 5 × 10^15 pairs of cubes is the natural independent check. For the second claim it is about 1.8 × 10^18 pairs.

For sections 8 to 10: a number at most 809766799448453918141249261 with seven ways in positive cubes ends the bound of section 9; a listed way that fails x³ + y³ = n ends an upper bound of section 10; and a number of the family that is smaller than n\_r and has r kept points ends the statement that n\_r is the least.

## Prior work and credit

The number, the idea of rows and the exponent 4/9 all come from earlier work. This search adds a proven cap for each number, an exact solver for each row, and the finished run.

| Who | What they did | Its part here |
| --- | --- | --- |
| Duncan Moore | Found N as an upper bound for Cabtaxi(11) in March 2008; found Cabtaxi(9) in 2005 | The candidate value |
| Christian Boyer | Upper bounds and lists of primitive solutions (Journal of Integer Sequences 11, 2008, Article 08.1.6, and [his page](http://www.christianboyer.com/taxicab/)); his 2006 bound became Cabtaxi(10) | The candidate, the bound for Cabtaxi(12), and the ten-way list used as a check |
| Uwe Hollerbach | Confirmed Cabtaxi(10) in May 2008 by exhaustive search; Boyer’s page records that his search toward eleven ways reached 2.61858 × 10^22 with none found | His counts of numbers with six to ten ways are a check (section 8) |
| Daniel J. Bernstein | A method for listing equal sums of cubes; Cabtaxi(8) in 1998 | Background |
| Bill Butler | A 2008 program that confirmed Cabtaxi(10); an exhaustive search for Taxicab(7) up to 10^23 (2010), and lists of the known five-way and six-way taxicab solutions ([his page](http://www.durangobill.com/Ramanujan.html)) | His count of 867 solutions is a check (section 8); his lists are compared in section 9 |
| Christian Boyer and Jaroslaw Wroblewski | Upper bounds for Cabtaxi(13) and Cabtaxi(15) to Cabtaxi(42), April 2008, on Boyer’s page | The bounds that section 10 is compared with |
| Po-Chi Su | Upper bounds for Cabtaxi(43) to Cabtaxi(57) (Journal of Integer Sequences 19, 2016) | The same |
| Jean-Claude Picard | The maximum closure of a graph by a minimum cut (1976) | The exact search of section 10 |
| T. D. Wooley | The product formula of step 1 and the gcd step (1995); a count with exponent 5/9 for cubes of either sign (2000) | Steps 1 and 2 of the proof |
| D. R. Heath-Brown | Rows as conic slices of the cubic surface, and the exponent 4/9 for non-negative cubes (1997) | The idea of rows; the ancestor of the cap |
| David Curran | Public notes (October and November 2026) showing on data that pairs of ways lie on cheap chords, with no proven bound; a GPU search of the coprime problem up to 2.5 × 10^23 ([Zenodo record](https://zenodo.org/records/24971098), [repository](https://github.com/cavedave/taxicab)). In December 2026 he suggested keeping every number with five or more ways as a dataset | Independent and earlier than this work; his search with the coprime filter off is the natural outside check |
| Sefika Ozturk | A public project to settle Taxicab(7) in Lean ([page](https://sefikaozturk.com/ta7), dated 18 December 2026). It uses the same product identity and solves rows of two positive cubes by lattices. Its page reports the mathematics formalized, the search run in C++, and the formal check not yet run | Concurrent work, and a forerunner of the Row Theorem for positive cubes. Its search reaches further than the bound of section 9, which says how the two stand |
| Yu. I. Manin, E. Peyre | The conjecture on the number of rational points of bounded height, and the formula for its constant | The prediction tested in section 7 |
| E. Peyre and Y. Tschinkel | Numerical tests of that conjecture on diagonal cubic surfaces, among them this one, with 12,137,664 points counted up to height 100,000 | Their count is reproduced exactly here. The factor 7/18 is taken from them and from Browning |
| T. D. Browning, E. Sofos | A survey with the heuristic for this surface; a proved lower bound of the right order | Section 7 |
| J. H. Silverman | Many integer points on a cubic curve from many independent rational points (1983) | The mechanism behind the 56 curves of section 7 |
| ChatGPT (OpenAI) | The eleven-way case of the Cap Theorem, the exact constant of its two-way case, a referee pass on every proof, and an independent row engine | See Who did what |

### What may be new

- A cap in terms of n itself for cubes of either sign, with the exact constant 4^(1/9) / 3^(1/3) for two ways.
- The cap for r ways with certified constants, and its use with cover numbers to turn a row search into a complete one.
- A complete and fast solution of one row for cubes of either sign (the Row Theorem).
- The finished search: the value, the complete ten-way list, a census of every number with two or more ways up to 1.7 × 10^22, and the whole of its mathematics checked in Lean.
- Both searches’ records as data: every pair of ways below 9.9 × 10^25, and written-out lists of the numbers with four or more ways.
- For the surface x³ + y³ = z³ + w³: the count of points by value with its predicted constant, the real density of the box in closed form, and a test of the conjecture of Manin and Peyre on 3 × 10^11 pairs of ways.
- Completeness of a row search by number of ways (section 8), and from it a lower bound for Taxicab(7) of 8.09 × 10^26, against 10^23 on Boyer’s page. Ozturk’s unfinished project aims at the exact value (section 9).
- Seven five-way taxicab numbers that are not on Butler’s lists of known solutions (section 9).
- Smaller numbers with 33, 34 and 45 to 57 ways than the published bounds, and numbers with 58 to 100 ways, where we found none published (section 10).
- The least number with r ways on a set of points found exactly, by minimum cuts and a branch and bound (section 10).

No specialist has compared these with the literature. Heath-Brown (1997) and Wooley (1995) hold the core identities, and Curran’s notes hold the same picture of rows as chords.

### Sources

For sections 8 to 10 (27 December 2026): the text of Boyer’s page as copied by Ben Diebold that day (last update shown: March 24, 2011), with its lists of bounds up to 42 ways; Butler’s page and its two lists, and Su’s paper, each read through a web fetch tool and then checked in a browser against the pages and against the paper’s LaTeX source on the journal’s site; Wikipedia, Taxicab number, which gives no lower bound for Taxicab(7); and Sefika Ozturk’s project page and the history of its folder in her public repository (last change dated 20 December 2026), both read in a browser on 27 December 2026.

Pages opened for this write-up: [OEIS A047696](https://oeis.org/A047696) (ten terms listed, read 24 December 2026), [Wikipedia, Cabtaxi number](https://en.wikipedia.org/wiki/Cabtaxi_number), Boyer’s page, Butler’s page, Curran’s Zenodo record and repository, and the task entry YB02-11 of the Math Witness benchmark (ZJUVAI, repository read on 24 December 2026).

Papers, read as automatic summaries of their text:

- T. D. Wooley, Sums of two cubes, International Mathematics Research Notices 1995, pages 181 to 185, doi 10.1155/S1073792895000146.
- D. R. Heath-Brown, The density of rational points on cubic surfaces, Acta Arithmetica 79 (1997), doi 10.4064/aa-79-1-17-30.
- T. D. Wooley, Sums and differences of two cubic polynomials, Monatshefte für Mathematik 129 (2000), doi 10.1007/s006050050016.
- P.-C. Su, More upper bounds on taxicab and cabtaxi numbers, Journal of Integer Sequences 19 (2016), Article 16.4.3.
- T. D. Browning, The Manin conjecture in dimension 2, arXiv:0704.1217. Section 2 treats the Fermat cubic surface: Picard rank 4, and a heuristic count c B (log B)³.
- E. Sofos, Rational points on the Fermat cubic surface, arXiv:1402.0303. A lower bound of the order Manin’s conjecture predicts.
- E. Peyre and Y. Tschinkel, Tamagawa numbers of diagonal cubic surfaces of higher rank, arXiv:math/0009092. Numerical tests of the conjecture for eight diagonal cubic surfaces. For x³ + y³ + z³ + t³ = 0 its table has α = 7/18, the real density 6.121864, the constant 0.04904057 and 12,137,664 points of height at most 100,000.
- J. H. Silverman, Integer points on curves of genus 1, J. London Math. Soc. (2) 28 (1983), 1-7. A cubic form whose curve has rank R takes some values in more than C (log m)^(R/(R+2)) ways: many ways come from many independent rational points.
- J.-C. Picard, Maximal closure of a graph and applications to combinatorial problems, Management Science 22 (1976), pages 1268 to 1272, doi 10.1287/mnsc.22.11.1268. Read as an abstract only.
- An effective estimate for the sum of two cubes problem, arXiv:2403.17955. The same mechanism made explicit for x³ + y³, with a curve of rank 11.

## The next value and open questions

Six questions come out of this work.

**The next value.** This project has not searched for Cabtaxi(13). The best known number with thirteen ways is 308110458144384714689809795584 = 116776387 × 13818168³, about 3.08 × 10^29 (Results, section 7(c)). If the second claim holds, Cabtaxi(13) lies above N12 and is at most that number, a factor of 171.5. The constants of the Cap Theorem are proved up to twelve ways. A search for a value with m ways uses the constant for m − 2 ways, so they reach as far as Cabtaxi(14). The table of rows for the next value has not been sampled; by scaling from the two searches it is about twelve times the search for 12 (Lessons). On small rows the best known number shows at once: its pair records have cover number 3 from the cap 14, and section 7(b) says what a search of the small rows alone would prove. A full search for Cabtaxi(13) would also settle Taxicab(7) (section 9). Section 10 gives numbers with 13 to 100 ways, the least of their family; whether any of them is a cabtaxi number is open.

**How the search for 12 was set up.** Cabtaxi(12) = 1796086752557922708257372544 = 19³ × Cabtaxi(11) was the conjecture when the first search ended: Moore’s 2008 upper bound, on the same curve M = 1423214 as Cabtaxi(11).

The mathematics for that search is already proved. Its cap is K12 = 289,433,581,691, the least whole number that is at least C\_10 × N12^(4/9). Lean proves that a twelve-way number at or below the candidate has cover number at least 3 under that cap (`Cab.twelve_cover_three_rows_12`), and that the conjecture follows once every row of that table is solved and no candidate has twelve ways (`Cab.cabtaxi12_of_rows`). Its table of rows is 54 times the one for 11. How it was prepared is told next.

### Preparing the search for 12

This section records how the search for 12 was prepared, as written before it ran. None of it is part of the claim for 11.

**Size.** A sample of 8,000,000 rows of the table puts the search at 1.37 × 10^11 rows to solve, 8.4 × 10^14 lattices and 5.7 × 10^16 lattice points, against 3.0 × 10^9, 1.2 × 10^13 and 5.7 × 10^14 here. Timing 10,000 of those rows for real gives 75,000 to 80,000 processor-hours. The same method gives 1,215 hours for the table of 11, which took 1,233.

**The program changed in three steps. No theorem changed.**

| Step | What changed | How it was tested |
| --- | --- | --- |
| rs14.c to rs15.c | Arithmetic that is safe at the size of 12. Same records in the same order. | Six rectangles of the table of 11. At the size of 12, plain search of three windows near the candidate found 305 pairs of ways, and the program found all 258 that were tested. The other 47 lie on 35 heavy rows that were not run. |
| rs15.c to rs17.c | The lattices of a row are built as a tree over the divisors, each from its parent. A branch is skipped when the lattice at its root has no vector short enough. | The third full run above, and full reruns of the searches for 9 and 10. The facts the step uses are proved in Lean (Prune.lean, seven theorems). |
| rs17.c to rs18.c | A heavy row can be run in parts that visit disjoint sets of lattice points. The parts are sorted and merged. | Six rows run whole and in parts gave the same records. |

Lean does not check the program. For the tree step it proves four things: a lattice lower in the tree lies inside those above it; the program’s test modulo p decides membership in the child lattice; the new basis generates the child lattice; and a branch whose root has no nonzero vector inside the largest ellipse of the branch has no point to find. That the C code computes these objects, and its floating-point margins, rest on the reruns.

**The job list.** The table is cut into 352,584 jobs, with 810 heavy rows run in 5,598 parts. The jobs tile the table exactly, 6,354,356,065,503 pairs (A, d) in all. The script that cuts the list confirms it, a separate script confirms it, and so does check\_claim.py. A model of the time of each piece balances the jobs. It has no effect on what is searched.

**Pilots.** Three pilot runs on Modal used the real driver, and each showed a flaw that was fixed before the next run. The first: a job of a single A that is not a norm has no row to solve. The second: the time per lattice point depends on the shape of the row. The program tests a point fully only when it passes a quick screen on three sums. Measured on 70 rows, the share of points that pass is close to (B/A)/1000, with B = A + d. A screened point costs about 1.2 nanoseconds and a fully tested one about 15, so rows with small A and large d cost up to twelve times more per point. The third: one run can write 248 million records, and the sorter held a whole file in memory. It now sorts a large file in pieces and merges them, with the same output byte for byte.

**The count.** When the scan started, the count that follows it was not built at this size. It was built and rehearsed while the scan ran: the records are sorted into ranges by number first, and the exact count of ways handles factors up to 7.2 × 10^27 (none above 2^64 was met in the run). The program for 12 is as unreviewed as the first one. The release folder prep12/scan/ has the program, its tests, the job list, the driver and the pilot results.

**Question 1: the best constant for two ways.** The Cap Theorem proves 0.8089 × n^(4/9) for two ways. For every pair with n ≤ 1.4 × 10^14 the smallest v × d is at most 0.7675 × n^(4/9), which suggested that the constant could be lowered. The pass over the records says otherwise: among the 300,848,170,208 pairs of numbers up to 9.9 × 10^25, where every pair is on record, the largest own-row product is 0.8077 × n^(4/9), at n = 3432143203644070462587859 (sums 239,367,583 and 271). So the constant cannot be lowered below 0.8077, and the proved value is within 0.14% of the best possible. The record climbs with n: among the pairs of numbers up to 1.7 × 10^22 the largest was 0.8060. Whether 0.8088 itself is reached in the limit is open.

**Question 2: how many numbers have two ways.** For cubes of either sign, Wooley (2000) proves that at most x^(5/9 + ε) numbers up to x have two ways. The Cap Theorem puts all their pairs on about x^(4/9) rows, so a bound on the points of one row would give 4/9. The census gives the count: 7,375,261,117 numbers below 10^22 have two or more ways. Each further power of ten multiplies the count by a factor that falls slowly, from 2.95 at 10^11 to 2.54 at 10^22. At the top of the range that is growth like x^0.40, below 4/9. With the second search the picture sharpens: from 10^6 to 10^26 the count of pairs of ways follows x^(1/3) times a polynomial of degree 4 in ln x, to within counting noise. That is the shape Manin’s conjecture gives for the cubic surface x1³ + y1³ = x2³ + y2³ once cube multiples are counted, and a lower bound of that order follows from a theorem of Sofos (Results, section 7). The matching upper bound is open.

**Question 3: how small the rows of many-way numbers are.** For the 37 numbers with ten or more ways, every pair has a row with product under 2.9 × 10^8, twenty times below the cap, and the least row product of each number is 2, 3, 6 or 234. A proved bound of that kind would shrink the search for higher values. Section 7(b) now has the exact criterion for what a search of small rows can miss, a lemma for numbers whose ways share factors, and the data from five ways up. A bound that holds for every number is open.

**Question 4: a verified search program.** Lean now checks every theorem used here, and none of the C code. A row solver written in a proof assistant and proved to follow the Row Theorem would remove the last assumption.

**Question 5: Taxicab(7).** Is it 24885189317885898975235988544, Boyer’s bound of 2006? Section 9 leaves a factor of 30.7 between the lower and the upper bound. Ozturk’s project is built to settle it, and a full search for Cabtaxi(13) would settle it by a second route.

**Question 6: the numbers with 13 to 100 ways.** Is the kept-points conjecture of section 10 true? And is any of the 88 numbers a cabtaxi number? For 13 ways the number is 171.5 times the claimed Cabtaxi(12), and nothing is known in between.

## Who did what

Ben Diebold is a hobbyist, not a mathematician. Over the past year he finished a master’s in AI from Georgetown and, preparing for a PhD program, took maths classes through UC Berkeley Extension; in one of them he first met the cabtaxi problems. After an AI-assisted proof of the Riemann hypothesis was announced in November 2026, he wanted to put the two skill sets to work on a problem of his own. His position on credit: many of the proposals were his; they were expanded into theorems, and the tools were researched and built, with AI; and he likely could not have done it alone. He ran the project: the questions, the direction and the decisions were his. He put two AI systems on the problem and carried each one’s work to the other. The proofs, the programs and the Lean files were written by the AI systems. No human mathematician has taken part yet.

- **Ben Diebold** conceived the project and set its bar: new mathematics, not an old search on more machines. He chose the row method over a plain search. He posed the question that the Row Theorem answers, quoted above. He proposed studying the output of finished searches for structure, which led to the six curves. He directed the two-model process. He had the search run twice, on Modal and on AWS, set up separately. When a faster program was written for the next search, he had it tried on 9 and 10 and then on the whole of 11. Before the search for 12 started he asked what had changed in the program since 11, and had the answer written into this write-up first. On 27 December he asked what the two searches had taught, had the results compared with Christian Boyer’s page, and asked for the numbers with many ways to be carried to 100 ways; sections 8 to 10 came out of that. He decided what to post.
- **Claude (Anthropic)** derived the two-way cap, the general Cap Theorem with its certificates, the Row Theorem and its proof, and the Area Theorem. It wrote the search and count programs, ran the computation, and wrote the Lean files. Sections 8 to 10, with their programs and Lean files, are its work as well, and so are the checks of the rounding review (checks/check\_split\_rows.py) and of the height limit (candidates/check\_height\_limit.py).
- **ChatGPT (OpenAI)** refereed the proofs, found the exact constant of the two-way cap, supplied the eleven-way case of the Cap Theorem, and wrote the independent row engine used in the blind test. It then adopted this pipeline. On 28 December 2026 it reviewed the rounding in the search programs (review/roundoff/).

## Files

The release holds every program, certificate, plan and result file named here, and a ledger with one line for each chunk or job of each search. The pair records, 694 GB for 11 and 22.4 TB for 12, stay on Modal and are not in it. Any chunk can be made again from the plan and compared with its line of the ledger. The per-job result lines of the AWS run (30 MB) are a separate file, aws\_run\_jobs.tar.gz.

| Folder | What it holds |
| --- | --- |
| lean/ | The Lean project: 34 files, 9,793 lines. Its certificates folder has the 13 cap certificates, the list of 37 numbers, the generators and the independent checker |
| candidates/ | Section 10: the 88 numbers with 13 to 100 ways and every way, the program that finds them (find\_candidates.py) with its report, the published bounds they are compared with, check\_candidates.py, and check\_height\_limit.py with its output |
| taxicab/ | Sections 8 and 9: taxicab.py with its report, the list of the 244 primitive numbers with five or more ways in positive cubes, the extract of every number below 10^23 with four or more such ways, and Butler’s lists as read |
| search/ | rs14.c (the row search), mkbitmap.c (the table of norms), fp.c (fingerprint), collate2.c (cover numbers), cab.py (the Modal driver), and the plans and settings of the runs for 10 and 11 |
| count/ | ways2.c (exact count of ways), cabv.py (second count), cabw.py and waysc.c (recount in C), win.c (plain search in a window), cabc.py (the census) |
| results/ | For the run for 11: the run audit, the ledger of 16,279 chunks, the first count, the second count, the recount, the window check, the census, and the 37 numbers with every way. The audits and counts of the runs for 8, 9 and 10. In results/aws/: the totals, the driver, the job list and the logs of the second full run |
| rerun/ | The third full run: rs17.c and rs15.c, the two scripts that make them from rs14.c, the Modal driver, the totals of the runs for 9, 10 and 11, and a ledger with one line per chunk of the run for 11 |
| prep12/ | First steps toward Cabtaxi(12): the size estimate of its table, the 305 pairs of ways found by plain search near the candidate, the check of the program against them, and the check against the run for 11. In prep12/scan/: the program of the scan (rs18.c), its tests, the job list, the Modal driver and the three pilot runs |
| cabtaxi12/ | The run for 12: the driver as run (scan/), the programs that check the stored files (verify/), the count programs with their tests and rehearsal (count/), the programs that write the lists of numbers with four or more ways, with the two lists of primitive numbers with five or more ways and the curve of each number (dataset/), the programs and outputs of section 7 and of the Lessons (insights/), and in results/ the ledger of 352,584 jobs, the totals, both counts range by range, the 13,734 numbers with nine or more ways, the 89 with eleven or more, the totals of the lists, the statistics of all pair records, and the check of the rows that ran in parts (split\_rows\_check.json) |
| checks/ | check\_claim.py, check\_claim12.py, rerun\_chunk.py and check\_split\_rows.py |
| review/ | In review/roundoff/, as delivered: ChatGPT’s review of the rounding in the search programs (the report in Markdown and PDF, a note on the rows that ran in parts, three scripts, a probe program, the logs of its own runs and its own checksums) |
| writeup/ | This write-up and the companion note |
| SHA256SUMS | A checksum for every file |

The companion note, Row bounds for two ways of writing n as a sum of two cubes, has the first written proofs and the test logs. It uses the project’s earlier names: Theorems A and C are the Cap Theorem, Theorem B is the Area Theorem, and Proposition R is the Row Theorem.

### How to check

Run each line from the top folder of the package.

```text
python3 checks/check_claim.py            # five seconds, Python only: 59 checks, ends with ALL CHECKS PASS
python3 checks/check_claim12.py          # ten seconds, Python only: 46 checks of the run for 12
python3 checks/rerun_chunk.py --quick    # three chunks again, compared with the ledger
(cd lean && lake exe cache get && lake build)     # ten minutes: Lean checks every theorem
(cd lean && sh certificates/regen.sh)    # every certificate and generated Lean file again
python3 candidates/check_candidates.py   # one second: the 88 numbers with 13 to 100 ways, every way
python3 candidates/find_candidates.py --verify    # four minutes: the search of section 10 again, same numbers
python3 taxicab/taxicab.py               # ten seconds: sections 8 and 9, ends with ALL CHECKS PASS
python3 checks/check_split_rows.py       # a minute or two, needs gcc on x86-64 Linux: the 810 rows that ran in parts
python3 candidates/check_height_limit.py # two minutes: the height limit of section 10
```

check\_claim.py checks the ways of N and of the 37 numbers, the limits of the search, that the plan covers the table once, that the ledger adds up to the run totals, that the two counts and the census agree, every certificate, that the second and third full runs covered the same rows and found the same records as the first, and that the job list of the Cabtaxi(12) scan tiles its table exactly. It cannot check that the search found every pair on every row. For that, rerun chunks or run another search. With --rs17, rerun\_chunk.py runs a chunk with the third run’s program. check\_split\_rows.py and check\_height\_limit.py are described under Rounding in the search programs and in section 10; with --quick the first one counts only the 12 lightest rows and takes half a minute.

rerun\_chunk.py needs gcc and about 1 GB of disk. It builds the table of norms, checks it against its checksum, and runs the same command the search ran:

```text
gcc -O3 -march=native -o rs14 rs14.c -lm
gcc -O3 -o mkbitmap mkbitmap.c -lm
gcc -O3 -o fp fp.c
./mkbitmap 6263693184 norms.bin
./rs14 job 261858398098545372249216 out.bin 6162136409 norms.bin Alo Ahi Dlo Dhi 22
./fp out.bin
```

A chunk of the plan is four numbers: a range of A and a range of d. Its output is a list of 24-byte records in the order the program finds them: n in two 64-bit words, then the two sums s1 > s2. The fingerprint that fp prints does not depend on that order, and it must equal the chunk’s line in the ledger. In every rerun so far the files were also the same byte for byte.

### Checksums of the programs and the plan (SHA-256)

```text
b0866a4b8b05f573b5370a57747f42a67e2f59196e36d187c90fda359c95fc0a  search/rs14.c
53b02b64eb5506a2a5800dc163557c4f08f3b0206749edf2633a1a2862bb630d  search/mkbitmap.c
85504bff072eb3a951733e2960cb832659882605fc0444611e56d46cfc33416f  search/fp.c
c8859cbd82e1335ce008061701a6b9fc8711b8315b370cd1e49f5b7efd3f119a  search/collate2.c
95501c74d8b841f4efdfc986d251c85e74b534a18f723d973a894ed9b6350f96  search/cab.py
6ddee859c717f0c2df995e2fcc7b3ef64ccebd5d0981601b2a3c5a9cd8e83115  search/m11/plan.json
2b52d3def9386abfdb46635f758ca5f6c2149b30516cb9784cd36b94c45a6c7a  norms.bin (782,961,649 bytes, built by mkbitmap, not shipped)
5b106ceec22d6324bfb86977a73525ed3e8480e4a9b3e15943bb4d77b51cfd84  count/ways2.c
a5d40af6d0ea22f4accc3a524edc8bd1ba9461881aac71d5fc61e5c6cb1598e0  count/cabv.py
2e93f482b7efa68718631a6f3fc2d5cf6d6f7891e113a49aac25c12c1be5a355  count/cabw.py
b1bbcc6e7f7bdcc895004f3e02d7aed84a45c6183f9cee5f33bdd550f597720e  count/waysc.c
b18e16eaf484dbd89dd37bd88b2b0e450fdab9d21937b9c005d1ee2c214d2891  count/win.c
78128137943d451742d065c2a7b8a589b579525a41ab6f5be9cddc2910828a9f  count/cabc.py
06e13fa57103c873faea1bfd4887dd388431dd92b897be5f0a2fefd2e3802203  results/m11/chunks_m11.csv
13a0cf0f6b441af0b8ad4bc464d2bf348383057ed9d212177b468fcd78afec66  results/m11/certificate_m11_10plus.json
6479f97227d07c3325d3ccf16a6613a71981381246a5a22f33e31ef197f4d542  results/m11/census_m11.json
```

SHA256SUMS in the release lists every other file.
