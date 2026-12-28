# Every counted number with four or more ways

A by-product of the count. The count works out the exact ways of every candidate and lists the numbers with
nine or more ways. This pass writes out the same numbers from four ways up, with all their ways. The idea of
keeping the numbers with five or more ways as a dataset is David Curran's.

Status of this folder: the programs, their tests on the complete search for Cabtaxi(8) and on the stored
records of the Cabtaxi(11) search, and the result for the search for Cabtaxi(12) (section 5). The full lists
are large and are kept with the records, apart from the package. One extract is small enough to be here:
`cabtaxi12_ways5plus_primitive.txt.gz`, every listed number with five or more ways and g = 1.
Beside it, `cabtaxi12_ways5plus_primitive_curves.txt.gz` gives the curve of each of those numbers: one line
`n M z ways`, where n = M z^3 and M has no cube factor, so that the ways of n are points of x^3 + y^3 = M z^3
(made and checked by `../insights/curves_census.py`; 168,743 numbers on 52,839 curves).

## 1. The format

One line a number, sorted by n, in files of plain text packed with gzip, one file for each range of the
count (`0000.txt.gz`, `0001.txt.gz`, ...). The files in order give one sorted list.

    n ways g tau seen pairs x1 y1 x2 y2 ...

| Field | Meaning |
| --- | --- |
| n | the number |
| ways | how many ways n is a sum of two integer cubes, zero and negative numbers allowed. All of them are listed |
| g | the greatest common divisor of all the x and y. If g > 1, n is the number n / g^3 scaled by the cube g^3, and has the same number of ways |
| tau | the cover number of the pair records of n: the least number of ways that meet every recorded pair |
| seen | how many of the ways the search itself met in its pair records |
| pairs | how many pair records the search holds for n |
| x y | one way: n = x^3 + y^3 with x >= y. y can be zero or negative |

Example, the smallest number with four ways:

    2741256 4 1 3 4 6 207 -183 168 -126 140 -14 114 108

## 2. What is complete and what is not

A number is listed if its cover number in the records is at least 2. The ways of a listed number are counted
exactly, from the full factorisation of n, so no way of a listed number is missing.

Which numbers are listed is a different matter.

| Range of n | What the list holds |
| --- | --- |
| up to X0 | every number with four or more ways. Below X0 every pair of ways lies on a row of the search (Theorem A), so the records hold all pairs of all ways |
| above X0 | every number with enough ways for the Cap Theorem: ten or more in the search for 11, eleven or more in the search for 12. For fewer ways: the numbers the search saw. Some may be missing |

X0 is 17148312372963787071384 (1.7 x 10^22) for the search for 11 and 99040086475670925155950366
(9.9 x 10^25) for the search for 12. Both statements hold if the search itself is right.

Added on 27 December 2026: the second line can be sharpened. By the Cap Theorem for m - 1 ways, a number with
m ways (3 <= m <= 13) is listed as soon as C_(m-1) n^(4/9) is at most the row cap of the search. For the
search for 12 that makes the list complete for four ways up to 2.22 x 10^26, five ways 3.65 x 10^26, six
5.77 x 10^26, seven 8.09 x 10^26, eight 1.04 x 10^27, nine 1.27 x 10^27, ten 1.51 x 10^27 (write-up, section 8;
Lean `Cab.ways_list_complete`; `../../taxicab/taxicab.py`, Part 1).

## 3. The checks inside the pass

For every range (`cab12d.py`, `dataset`):

1. every file read has the fingerprint that stage A stored for it;
2. everything the way counter prints (records, fingerprint, numbers, candidates, every histogram, both
   digests) equals the first count of the same range;
3. the lines with nine or more ways are, line for line, the first count's list;
4. the number of lines with k ways equals the count's histogram for every k from 4 up;
5. every listed way is checked by itself in Python: x^3 + y^3 = n, in whole numbers;
6. the numbers are strictly increasing and lie in the range.

`verify` reads every stored file back and compares its checksums and counts with its marker. `total_ds` adds
up the ranges and compares the sums with the totals of the count.

## 4. Tests

**The complete search for 8.** 12,566 numbers up to 137513849003496 with four or more ways: 10,572 with
four, 1,744 with five, 224 with six, 25 with seven and one with eight, as the count's histogram says. The
first number with 4, 5, 6, 7 and 8 ways is the known Cabtaxi number in each case. A changed way and two
swapped lines are both refused.

**The records of the search for 11.** All 256 ranges of the rehearsal count: 20,932,041 numbers below
261858398098545372249216 with four or more ways.

| Ways | Numbers | Of these with g = 1 |
| --- | --- | --- |
| 4 | 17,621,310 | 223,289 |
| 5 | 2,854,903 | 31,178 |
| 6 | 396,508 | 6,366 |
| 7 | 53,001 | 1,570 |
| 8 | 5,698 | 376 |
| 9 | 584 | 103 |
| 10 | 36 | 18 |
| 11 | 1 | 1 |

The numbers by ways equal the count's histogram in every line, all the checks of section 3 passed in every
range, and every stored file was read back and matched its checksums (256 of 256). The list is 2.4 GB of text,
1.05 GB packed. The first line is 2741256, the known Cabtaxi(4), and the last is the number itself with its
eleven ways.

## 5. The records of the search for 12

All 1,024 ranges of the count: 402,032,775 numbers up to 1796086752557922708257372544 with four or more ways.

| Ways | Numbers | Of these with g = 1 |
| --- | --- | --- |
| 4 | 338,657,043 | 1,069,336 |
| 5 | 54,639,231 | 131,109 |
| 6 | 7,589,535 | 26,475 |
| 7 | 1,020,136 | 7,829 |
| 8 | 113,096 | 2,458 |
| 9 | 12,452 | 647 |
| 10 | 1,193 | 187 |
| 11 | 88 | 37 |
| 12 | 1 | 1 |

The numbers by ways equal the count's histogram in every line, all the checks of section 3 passed in every
range, and every stored file was read back and matched its checksums (1,024 of 1,024). No candidate was left
unresolved. The list is 51.7 GB of text, 22.8 GB packed, in 1,024 files (`results/dataset_index.json` has
the totals and, for every file, its lines, size and checksums).

What section 2 says holds here: below 9.9 x 10^25 the list has every number with four or more ways; above
that it has every number with eleven or more ways and, for fewer ways, the numbers the search saw.

Two extracts were made from the list by `cab12e.py`, which reads every file back against its checksums and
checks its own output the same way:

| Extract | Lines | Packed | Where |
| --- | --- | --- | --- |
| Five or more ways | 63,375,732 | 4.10 GB (9.48 GB of text) | one file, `cabtaxi12_ways5plus.txt.gz`, kept with the records (`results/list_ways5plus.json`) |
| Five or more ways and g = 1 | 168,743 | 11.5 MB | in this folder, `cabtaxi12_ways5plus_primitive.txt.gz` (`results/list_ways5plus_primitive.json`) |

The first line of both is 6017193, the known Cabtaxi(5), and the last is the twelve-way number with its
twelve ways. The second extract is the list without the cube multiples: a number with g > 1 is a smaller
listed number scaled by a cube, with the same ways scaled.

**The two searches against each other.** The same extract was made from the records of the search for 11
(`cabtaxi11_ways5plus_primitive.txt.gz`, 39,612 numbers up to 261858398098545372249216, 2.3 MB). The two
searches used different caps and different tables of rows. Up to that number the two files hold the same
39,612 numbers, each with the same ways (`checks/check_claim12.py` compares them).

## 6. Down to two ways

`klist.c` is the count's way counter with one change: it writes a line for every number, not only for the
numbers the count needs. `cab12h.py` runs it on one range at a time and checks, for each range, that the files
read have the fingerprints of their markers, that everything the counter prints equals the first count, that
there is one line a number, and that the lines of the counted numbers with four or more ways are, byte for
byte, the list of section 5. The format is the format of section 1. For a counted number (cover number at
least 2) `ways` is exact. For any other number the ways written are the ways the search saw: all of them
below X0, possibly not all above.

Tests: on the complete search for Cabtaxi(8), 3,767,355 lines, each compared with an independent grouping of
the raw records. On the stored records of the Cabtaxi(11) search, range 7: 50,690,128 lines (48,995,000 with
two ways, 1,637,169 with three), 3.34 GB of text; the stored file was read back against its checksums, and
the first 3,000,000 lines were checked again by a separate Python script (every way gives its number, g is
the common factor, the numbers increase).

The list of the search for 12 has 893,981,193,343 lines, one for every number the search saw with two or more
ways: 875,205,943,448 with two ways, 18,373,217,120 with three, 338,657,043 with four, and so on up to the one with
twelve. That is the count's number of numbers, to the last one. It is 72.9 TB of text, 30.4 TB packed, in
1,024 files `ds2/NNNN.txt.gz` kept with the records. `../results/list_ways2plus.json` gives, for each file,
its lines, sizes, checksums and first number. Of the lines with three ways, 5,340 belong to numbers above X0
that the count did not need to count: their three ways are the ways the search saw.

The same list for the records of the first search has 27,340,183,057 lines (26,595,203,001 with two ways),
1.98 TB of text, 823 GB packed, in 256 files. Its index is `../../results/m11/list_ways2plus.json`.

Every file of both lists was read back from storage after it was written: the checksum of the file, and the
checksum, size and line count of its text, are the ones in its marker.

## 7. Who wrote this

The program and this text were written by an AI system (Claude, by Anthropic) under Ben Diebold's
direction. No mathematician has reviewed them.
