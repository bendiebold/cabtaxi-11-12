# Results

Every number here comes from the files in `results/`, `rerun/` and `cabtaxi12/results/`. `checks/check_claim.py`
and `checks/check_claim12.py` recheck them. Sections 1 to 6 are about Cabtaxi(11); sections 7 and 8 about
Cabtaxi(12). Sections 9 to 11 were added on 27 December 2026 and are not part of the two claims; their numbers
come from `taxicab/` and `candidates/`.

## 1. The value

Claim: Cabtaxi(11) = **261858398098545372249216** = 568764^3 x 1423214.

It has exactly eleven ways x^3 + y^3:

| x | y | x + y |
| --- | --- | --- |
| 842547006 | -842424030 | 122976 |
| 732974292 | -732811788 | 162504 |
| 84462453 | -69842421 | 14620032 |
| 74724756 | -53761740 | 20963016 |
| 64649508 | -20285916 | 44363592 |
| 64270332 | -15356628 | 48913704 |
| 63985950 | -4834494 | 59151456 |
| 63313364 | 20051188 | 83364552 |
| 60433506 | 34522110 | 94955616 |
| 57692397 | 41180307 | 98872704 |
| 55485234 | 44986158 | 100471392 |

Under the scan and count assumptions stated in the write-up, no smaller positive number has eleven ways.

## 2. Every number below it with ten ways

There are 36. "Primitive" means the twenty coordinates share no common factor. Each number is M x L^3 with M free of cubes.

| # | Number | Primitive | Curve M | L |
| --- | --- | --- | --- | --- |
| 1 | 933528127886302221000 | yes | 152551 | 182910 |
| 2 | 1812528168187500324288 | yes | 4058099857 | 7644 |
| 3 | 5169884720979808431000 | yes | 152551 | 323610 |
| 4 | 7468225023090417768000 | no | 152551 | 365820 |
| 5 | 7912938759446485425024 | yes | 1423214 | 177156 |
| 6 | 8343989314217085215232 | yes | 116776387 | 41496 |
| 7 | 9698459188835013787008 | yes | 1423214 | 189588 |
| 8 | 14500225345500002594304 | no | 4058099857 | 15288 |
| 9 | 17734018105143600938496 | yes | 116776387 | 53352 |
| 10 | 23315682946462073496000 | yes | 152551 | 534660 |
| 11 | 25205259452930159967000 | no | 152551 | 548730 |
| 12 | 33783350415956409051000 | yes | 152551 | 605010 |
| 13 | 34368619125626220629376 | yes | 1423214 | 289044 |
| 14 | 41359077767838467448000 | no | 152551 | 647220 |
| 15 | 48938260541062508755776 | no | 4058099857 | 22932 |
| 16 | 59745800184723342144000 | no | 152551 | 731640 |
| 17 | 63303510075571883400192 | no | 1423214 | 354312 |
| 18 | 66751914513736681721856 | no | 116776387 | 82992 |
| 19 | 77587673510680110296064 | no | 1423214 | 379176 |
| 20 | 81466356445928819269632 | yes | 1423214 | 385392 |
| 21 | 90865893855941112983256 | yes | 152551 | 841386 |
| 22 | 99539733000590974485576 | yes | 284871769 | 70434 |
| 23 | 116001802764000020754432 | no | 4058099857 | 30576 |
| 24 | 116691015985787777625000 | no | 152551 | 914550 |
| 25 | 139586887466454827637000 | no | 152551 | 970830 |
| 26 | 141872144841148807507968 | no | 116776387 | 106704 |
| 27 | 172183888072188862632000 | yes | 152551 | 1041180 |
| 28 | 182142540088152198943752 | yes | 152551 | 1060878 |
| 29 | 182427643564998714792000 | yes | 82652823799 | 13020 |
| 30 | 184681024752434446926144 | yes | 116776387 | 116508 |
| 31 | 186525463571696587968000 | no | 152551 | 1069320 |
| 32 | 187259652318328179839424 | yes | 4058099857 | 35868 |
| 33 | 201642075623441279736000 | no | 152551 | 1097460 |
| 34 | 213649346505055106475648 | no | 1423214 | 531468 |
| 35 | 225287711483861300811264 | no | 116776387 | 124488 |
| 36 | 226566021023437540536000 | no | 4058099857 | 38220 |

All ways of all 37 numbers are in `results/m11/certificate_m11_10plus.json`.

## 3. Census: numbers below 10^k by number of ways

Below X0 = 17148312372963787071384 every pair of ways lies on a row under the cap, so these counts are complete if the search is.

| Below | Two or more | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 10^2 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10^3 | 8 | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10^4 | 33 | 28 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10^5 | 127 | 112 | 15 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10^6 | 485 | 427 | 58 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10^7 | 1,607 | 1,414 | 188 | 4 | 1 | 0 | 0 | 0 | 0 | 0 |
| 10^8 | 5,167 | 4,591 | 556 | 16 | 4 | 0 | 0 | 0 | 0 | 0 |
| 10^9 | 16,215 | 14,559 | 1,572 | 72 | 12 | 0 | 0 | 0 | 0 | 0 |
| 10^10 | 49,148 | 44,606 | 4,275 | 230 | 35 | 2 | 0 | 0 | 0 | 0 |
| 10^11 | 145,081 | 132,972 | 11,382 | 619 | 98 | 8 | 2 | 0 | 0 | 0 |
| 10^12 | 417,942 | 386,270 | 29,816 | 1,563 | 264 | 25 | 4 | 0 | 0 | 0 |
| 10^13 | 1,180,499 | 1,099,813 | 76,041 | 3,912 | 648 | 76 | 9 | 0 | 0 | 0 |
| 10^14 | 3,276,407 | 3,073,738 | 191,509 | 9,388 | 1,555 | 194 | 23 | 0 | 0 | 0 |
| 10^15 | 8,951,321 | 8,449,825 | 475,367 | 21,949 | 3,655 | 468 | 54 | 3 | 0 | 0 |
| 10^16 | 24,112,755 | 22,886,133 | 1,166,740 | 50,281 | 8,358 | 1,106 | 128 | 9 | 0 | 0 |
| 10^17 | 64,147,416 | 61,176,986 | 2,835,016 | 113,692 | 18,864 | 2,527 | 306 | 25 | 0 | 0 |
| 10^18 | 168,759,541 | 161,626,708 | 6,830,639 | 253,793 | 41,938 | 5,680 | 712 | 69 | 2 | 0 |
| 10^19 | 439,517,386 | 422,505,436 | 16,343,606 | 561,587 | 92,332 | 12,652 | 1,602 | 162 | 9 | 0 |
| 10^20 | 1,134,299,814 | 1,093,966,811 | 38,864,832 | 1,234,330 | 201,952 | 27,884 | 3,614 | 365 | 26 | 0 |
| 10^21 | 2,903,245,749 | 2,808,102,871 | 91,935,073 | 2,698,199 | 439,763 | 60,933 | 8,007 | 835 | 67 | 1 |
| 10^22 | 7,375,261,117 | 7,151,817,750 | 216,461,656 | 5,874,824 | 954,823 | 132,439 | 17,588 | 1,861 | 169 | 7 |
| X0 | 9,165,814,005 | 8,893,059,935 | 264,381,226 | 7,045,955 | 1,144,532 | 158,791 | 21,102 | 2,249 | 207 | 8 |

The first numbers with m ways, m = 2 to 10, are the known Cabtaxi(m):

| m | First five numbers with exactly m ways |
| --- | --- |
| 2 | 91, 152, 189, 217, 513 |
| 3 | 728, 3367, 4104, 5824, 5859 |
| 4 | 2741256, 4118877, 6742008, 9016488, 16776487 |
| 5 | 6017193, 32951016, 48137544, 52324993, 162464211 |
| 6 | 1412774811, 3080802816, 15326921736, 24646422528, 38144919897 |
| 7 | 11302198488, 90417587904, 305159359176, 723340703232, 1412774811000 |
| 8 | 137513849003496, 620174235433536, 898603895185416, 1100110792027968, 3399283123846344 |
| 9 | 424910390480793000, 825001442051661504, 1153657786768695936, 3399283123846344000, 6123582409620312000 |
| 10 | 933528127886302221000, 1812528168187500324288, 5169884720979808431000, 7468225023090417768000, 7912938759446485425024 |

## 4. The four runs

The same programs, run from scratch at each size.

| Search | Limit N | Cap K | Rows of the table | Pair records | Processor-hours | Result |
| --- | --- | --- | --- | --- | --- | --- |
| Cabtaxi(8) | 137513849003496 | 610,925 | 7,223,030 | 4,274,416 | 0.1 | only N has 8 ways |
| Cabtaxi(9) | 424910390480793000 | 19,390,409 | 281,911,826 | 129,063,177 | 3.3 | only N has 9 ways |
| Cabtaxi(10) | 933528127886302221000 | 542,297,162 | 9,284,250,991 | 3,019,889,029 | 157.4 | only N has 10 ways |
| Cabtaxi(11) | 261858398098545372249216 | 6,162,136,409 | 117,111,997,439 | 28,908,865,599 | 2,712.7 | only N has 11 ways |

## 5. The run for 11 in numbers

| Quantity | Value |
| --- | --- |
| Rows of the table, pairs (A, d) | 117,111,997,439 |
| Rows with A and A + d coprime norms (solved) | 3,011,932,155 |
| Lattices examined | 11,805,220,223,352 |
| Lattice points examined | 568,471,582,003,976 |
| Quadruples found | 31,613,564,308 |
| Pair records, all distinct | 28,908,865,599 |
| Numbers with at least one record | 27,340,183,057 |
| Candidates (cover number at least 2) | 744,978,927 |
| Chunks | 16,279 |
| Bytes of records | 693,812,774,376 |

Candidates by exact number of ways:

| Ways | Candidates |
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

Only the lines for 10 and 11 are complete counts for the whole range. Below X0 the census above is complete for every number of ways.

## 6. Three full runs of the search for 11

| Run | Where | Search program | Split of the table | Rows covered | Pair records | Processor-hours |
| --- | --- | --- | --- | --- | --- | --- |
| First | Modal, one-core containers | `search/rs14.c` | 16,279 chunks | 117,111,997,439 | 28,908,865,599 | 2,713 |
| Second | AWS, one 192-core machine | `search/rs14.c`, compiled there | 90,532 jobs | 117,111,997,439 | 28,908,865,599 | 2,051 |
| Third | Modal, one-core containers | `rerun/rs17.c` | 16,279 chunks | 117,111,997,439 | 28,908,865,599 | 1,233 |

All three runs have the same order-free fingerprint of their records: s1 17970892862347484816,
s2 5387199463838281392, xor 12803991171877715900. The first and third runs also agree chunk by chunk.

The hours are not measured the same way. First run: container time, of which 2,668 hours were in the search
program. Second run: wall time of the jobs. Third run: time in the search program.

Details: `results/aws/README.md` and `rerun/README.md`.

## 7. The search for 12, as prepared

This table records where the search for 12 stood before it ran. Section 8 has what it found.

| | Cabtaxi(11), as run | Cabtaxi(12), as prepared |
| --- | --- | --- |
| Candidate | 261858398098545372249216 | 1796086752557922708257372544 = 19^3 x Cabtaxi(11) |
| Row cap | 6,162,136,409 | 289,433,581,691 |
| Rows of the table | 117,111,997,439 | 6,354,356,065,503 |
| Rows to solve | 3.01 x 10^9 | 1.37 x 10^11 (estimate) |
| Lattices | 1.18 x 10^13 | 8.4 x 10^14 (estimate) |
| Lattice points | 5.68 x 10^14 | 5.7 x 10^16 (estimate) |
| Search program | `search/rs14.c` | `prep12/scan/rs18.c` |
| Jobs | 16,279 chunks | 352,584 jobs, 810 of them heavy rows run in 5,598 parts |
| Processor-hours | 2,713 (1,233 with the later program) | 75,000 to 80,000 (estimate) |

The scan started on 25 December 2026 at 17:14 UTC. Details: `prep12/README.md` and `prep12/scan/README.md`.

## 8. The search for 12: the result

Claim: Cabtaxi(12) = **1796086752557922708257372544** = 19^3 x Cabtaxi(11).

It has exactly twelve ways x^3 + y^3:

| x | y | x + y |
| --- | --- | --- |
| 16008393114 | -16006056570 | 2336544 |
| 13926511548 | -13923423972 | 3087576 |
| 7420826412 | -7409938644 | 10887768 |
| 1604786607 | -1327005999 | 277780608 |
| 1419770364 | -1021473060 | 398297304 |
| 1228340652 | -385432404 | 842908248 |
| 1221136308 | -291775932 | 929360376 |
| 1215733050 | -91855386 | 1123877664 |
| 1202953916 | 380972572 | 1583926488 |
| 1148236614 | 655920090 | 1804156704 |
| 1096155543 | 782425833 | 1878581376 |
| 1054219446 | 854737002 | 1908956448 |

The run, 25 to 27 December 2026:

| | Estimate before the run | As run |
| --- | --- | --- |
| Rows of the table walked | 6,354,356,065,503 | 6,354,356,065,503, in 352,584 jobs, each reporting exactly its own |
| Rows to solve | 1.37 x 10^11 | 137,642,532,933 |
| Lattice points | 5.7 x 10^16 | 66,213,217,138,465,615 |
| Pair records | | 933,042,863,095 (22.4 TB) |
| Processor-hours of the scan | 75,000 to 80,000 | 91,881 |
| Full runs | | one. The 810 largest rows, with 24.6% of the records, were computed twice |

What the count found:

| Ways | Numbers | Complete up to |
| --- | --- | --- |
| 12 | 1: the claimed value | the claimed value |
| 11 | 88 | the claimed value |
| 10 | 1,193 | 9.9 x 10^25 (419 of them lie below) |
| 9 | 12,452 | 9.9 x 10^25 (4,633 of them lie below) |
| 8 | 113,096 | 9.9 x 10^25 |
| 7 | 1,020,136 | 9.9 x 10^25 |
| 6 | 7,589,535 | 9.9 x 10^25 |
| 5 | 54,639,231 | 9.9 x 10^25 |
| 4 | 338,657,043 | 9.9 x 10^25 |

893,981,193,343 numbers were seen with two or more ways. 18,775,244,555 of them were counted exactly. Below
99040086475670925155950366 every pair of ways of every number is in the table, so the lines are complete
there; above it the lines for ten ways and fewer hold what the search saw (section 9 says how far each line
is complete).

Of the 88 numbers with eleven ways, 18 are Cabtaxi(11) times 1^3, ..., 18^3 and 70 are not. Up to Cabtaxi(11)
this run finds the same 621 numbers with nine or more ways, with the same ways, as the search for 11.

Two programs counted every one of the 1,024 ranges and agree; a third count in Python, with SymPy for the factoring, agrees on all
13,734 numbers with nine or more ways. Details, the checks one by one, and what went wrong on the way:
`cabtaxi12/README.md`.

Written out: every counted number with four or more ways, with all its ways, 402,032,775 lines
(`cabtaxi12/dataset/README.md`). 1,238,079 of them are primitive, that is, no whole number above 1 divides all of their ways:

| Ways | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Primitive numbers | 1,069,336 | 131,109 | 26,475 | 7,829 | 2,458 | 647 | 187 | 37 | 1 |

The 168,743 primitive numbers with five or more ways are in the package as one file. Up to Cabtaxi(11) that
file and the same list made from the search for 11 hold the same 39,612 numbers with the same ways.

## 9. How far the lists are complete, and three published counts

By the Cap Theorem a number n with m ways (3 <= m <= 13) is a candidate of the count as soon as
C_(m-1) n^(4/9) is at most the row cap K. So the list of numbers with m or more ways is complete up to the
largest X with C_(m-1)^9 X^4 <= K^9 (Lean: `ways_list_complete`). Rounded down:

| Ways | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 to 13 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Search for 11 | 3.84 x 10^22 | 6.33 x 10^22 | 9.99 x 10^22 | 1.40 x 10^23 | 1.81 x 10^23 | 2.21 x 10^23 | the bound | the bound |
| Search for 12 | 2.22 x 10^26 | 3.65 x 10^26 | 5.77 x 10^26 | 8.09 x 10^26 | 1.04 x 10^27 | 1.27 x 10^27 | 1.51 x 10^27 | the bound |

Counts recorded on Christian Boyer's page, and the same counts from the lists here (`taxicab/taxicab.py`):

| Search | Published | Here |
| --- | --- | --- |
| Hollerbach, April 2010, cabtaxi solutions below 10^22 | 3,535 six-way, 836 seven-way, 170 eight-way, 42 nine-way, 6 ten-way | the same |
| Hollerbach, March 2011, below 2.61858 x 10^22 | 4,246, 997, 222, 53, 8 | the same |
| Butler, March 2010, taxicab solutions with four or more ways below 10^23 | 867, none with seven ways | 867 (840 four-way, 26 five-way, 1 six-way) |

## 10. Sums of two positive cubes

No number up to X7 = 809766799448453918141249261 is a sum of two positive cubes in seven ways. So, if the search
for 12 and its count are right, **Taxicab(7) > 8.09 x 10^26**. Boyer's page has the lower bound 10^23 (Butler,
2010) and the upper bound 24885189317885898975235988544, which is 30.7 times X7. A concurrent public project by
Sefika Ozturk sets out to prove that Taxicab(7) is that upper bound. Its page reports the search run in C++
and the formal check not yet run (write-up, section 9).

Among the 168,743 listed primitive numbers with five or more ways, the numbers of ways in positive cubes are:
none 14,293; one 43,838; two 67,318; three 36,843; four 6,002; five 427; six 22; seven or more 0. The least
with four, five and six are Taxicab(4), Taxicab(5) and Taxicab(6). All ways of the 449 numbers with five or
more positive ways were found again from the divisors of each number.

Up to the Cabtaxi(12) value there are 244 numbers with five or more positive ways and no common factor among
them, 15 of them with six (`taxicab/taxicab_five_or_more_ways.txt`). All 237 values on Bill Butler's lists of
known solutions in that range are among them, number for number, by the sums that the decompositions on his
pages give; seven of ours are not on his lists. The comparison was made on his pages in a browser on 27 December
2026, by the AI system and not by a person.

## 11. Numbers with 13 to 100 ways

`candidates/candidates_13_to_100.txt` has, for every r from 13 to 100, a number with at least r ways: an upper
bound for Cabtaxi(r). Lean checks all 4,972 ways (`cabtaxi_le_cand`). Each number is the least number M j^3,
over 56 curves, such that at least r of 7,165 kept points have a denominator dividing j; this was computed
exactly, by minimum cuts and a branch and bound (`candidates/find_candidates.py`).

| Ways | Against the published bound |
| --- | --- |
| 13 to 32, 35 to 42 | equal to the bound on Boyer's page (28 values) |
| 33, 34 | smaller than Boyer and Wroblewski's, by factors of 1.925 and 567.5 |
| 43, 44 | equal to Su's (2016) |
| 45 to 57 | smaller than Su's, by factors from 12.65 to 1.2 x 10^28 |
| 58 to 100 | no published bound found |

The numbers have 30 digits at 13 ways, 228 at 50 and 709 at 100. They are upper bounds. Nothing here says that
a smaller number with r ways does not exist.

## 12. Rounding in the search programs, and the height limit

ChatGPT (OpenAI) reviewed the floating-point steps of the three search programs (`review/roundoff/`). Its
conclusion: with round-to-nearest arithmetic, 53-bit doubles and 64-bit long doubles, no step loses a point that
has to be tested. Two programs of this package check what a computation can check (write-up, Rounding in the
search programs, and section 10).

| Check | Result |
| --- | --- |
| The 810 rows of the search for 12 that ran in parts: every reduction of a lattice basis worked out again in whole numbers (`checks/check_split_rows.py`) | 7,240 systems and 639,632 lattices; the program's basis every time, and the same in ten builds; every decision either exact or clear of its boundary by more than 60,000 times the bound on its rounding error |
| The same 810 rows counted whole, against the totals over their parts in the ledger | 810 of 810 rows equal; 3,346,644,834,065,122 points |
| The height limit of the search of section 11, raised from 140 to 150 (`candidates/check_height_limit.py`) | 77,773 more combinations of points, none with a denominator made of primes below 100,000 |

The review and these checks are the work of AI systems. No person has checked them.
