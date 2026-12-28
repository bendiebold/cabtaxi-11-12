# The Cabtaxi(12) run

**Result.** Up to 1796086752557922708257372544 exactly one number is a sum of two integer cubes in twelve or
more ways: that number, with exactly twelve. So, if the scan is right,

    Cabtaxi(12) = 1796086752557922708257372544 = 19^3 x Cabtaxi(11).

This folder holds the run that says so: the programs as they ran, the checks, and the results. The mathematics
it rests on is in `../lean/` and `../writeup/`; the preparation (the program, the job list, the pilots) is in
`../prep12/`.

Run `python3 ../checks/check_claim12.py` first. It takes ten seconds and recomputes every sum on this page
from the files in `results/`.

## 1. The run in order

| Step | When (UTC) | What happened | Where |
| --- | --- | --- | --- |
| Scan | 25 Dec 17:14 to 27 Dec 02:38 | 352,584 jobs walked the whole table of rows, 6,354,356,065,503 pairs (A, d), and wrote 933,042,863,095 pair records (22.4 TB) in 294,793 files. 91,881 processor-hours on up to 3,000 processors | `scan/`, `results/ledger_1.csv.gz` and `ledger_2.csv.gz`, `results/scan_total.json` |
| Checks of the stored files | during the scan, last at 02:40 | Every record file read back: size and fingerprint as in its job's status. The 810 largest rows computed a second time | `verify/`, `results/verify_verdict.json` |
| Count, sorting | 27 Dec 02:45 to 06:49 | The record files, in 1,026 units, sorted into 1,024 ranges of numbers. Fingerprints in and out equal the scan's | `count/`, `results/count_total.json` |
| Count, counting | 06:53 to 10:27 | Each range merged and counted by two different programs from one copy of its files | `results/count_first_by_range.jsonl.gz`, `results/count_second_by_range.jsonl.gz` |
| Third count | 09:58 | Plain Python with SymPy on all 13,734 numbers with nine or more ways | `count/third_count.py`, `results/third_count.txt` |
| Lists | 10:30 to 13:07 | Every counted number with four or more ways written out with all its ways: 402,032,775 numbers, the same by number of ways as the count. Two extracts with five or more ways | `dataset/`, `results/dataset_index.json` |
| List down to two ways | 15:40 to 22:28 | One line for every number the search saw with two or more ways: 893,981,193,343 lines, the count's number of numbers. Every file read back against its checksums | `dataset/klist.c`, `dataset/cab12h.py`, `results/list_ways2plus.json` |
| Statistics of all records | 13:07 to 15:08 | One pass over every pair record: pairs by size, by sign, by largest coordinate and by own row. Every file read against its fingerprint from the search. | `insights/pairstat.c`, `insights/cab12g.py`, `insights/insights2.py`, `results/pair_stats_total.json` |

## 2. What the scan produced

| | |
| --- | --- |
| Jobs | 352,584, all finished. 351,774 ran whole; 810 single rows ran in 5,598 parts |
| Pairs (A, d) of the table | 6,354,356,065,503. Every job reports exactly the pairs of its rectangle |
| Rows that had to be solved | 137,642,532,933 |
| Lattice points looked at | 66,213,217,138,465,615 |
| Pair records | 933,042,863,095 in 294,793 files; 58,303 jobs found none |
| Largest job | the single row A = 1, d = 3: 9,447,069,066 records, run in 98 parts |
| Fingerprint of all records | count 933042863095, sums 2713515904822231063 and 8840529564231861117, xor 11242512079564012447 |

A pair record is (n, s1, s2): the number, and the sums x + y of two of its ways. The fingerprint is taken
over the records in any order, so it can be added up job by job, unit by unit and range by range. It is the
thread that ties the scan to the count: the same four numbers come out of the ledger, out of the sorting
step on its way in and on its way out, and out of both counts.

## 3. What the count found

893,981,193,343 numbers have at least one pair record. Almost all of them have a single one. The count
takes every number whose records cannot all be met by one way (a "candidate": 18,775,244,555 numbers),
works out its factors, and counts all its ways exactly.

| Ways | Numbers seen with that many ways | Candidates with exactly that many |
| --- | --- | --- |
| 2 | 875,205,943,448 | (not candidates) |
| 3 | 18,373,217,120 | 18,373,211,780 |
| 4 | 338,657,043 | 338,657,043 |
| 5 | 54,639,231 | 54,639,231 |
| 6 | 7,589,535 | 7,589,535 |
| 7 | 1,020,136 | 1,020,136 |
| 8 | 113,096 | 113,096 |
| 9 | 12,452 | 12,452 |
| 10 | 1,193 | 1,193 |
| 11 | 88 | 88 |
| 12 | 1 | 1 |

No candidate had a way the scan had not seen. No number was left unresolved, and no record was bad.

**What is complete.** The cap theorem for this search says: among any ten ways of a number up to the claimed
value, two lie on a row of the table. So the pair records of a number with twelve ways cannot all be met by
fewer than three of its ways, and those of a number with eleven ways not by fewer than two: both are
candidates. The lists of numbers with eleven and with twelve ways are therefore
complete up to the claimed value: 88 and 1. Below 99040086475670925155950366 (about 9.9 x 10^25) every pair of
ways of every number is in the table, so there every line of the table above is complete: among them 4,633
numbers with nine ways, 419 with ten and 21 with eleven. Above that bound the lines for ten ways and fewer
hold what the search saw. The Cap Theorem gives more (write-up, section 8): the line for m ways is complete
up to the largest X with C_(m-1)^9 X^4 <= K^9, which is 1.51 x 10^27 for ten ways, 1.27 x 10^27 for nine,
8.09 x 10^26 for seven and 2.22 x 10^26 for four (`../taxicab/taxicab.py`, Part 1).

**The 88 numbers with eleven ways.** 18 of them are Cabtaxi(11) times 1^3, 2^3, ..., 18^3. Cabtaxi(11) times
19^3 is the number with twelve. The other 70 are not multiples of Cabtaxi(11) by a cube. All 89 are in
`results/certificate_m12_11plus.json` with their ways.

**Agreement with the search for 11.** Up to Cabtaxi(11) this run finds 584 numbers with nine ways, 36 with
ten and one with eleven: the same 621 numbers, with the same ways, as the search for 11.

## 4. The checks, and what each one stands for

1. **The whole table was walked.** The job list tiles the table (`../checks/check_claim.py`). The ledger has
   one line for every job, and every job reports exactly the number of pairs of its rectangle.
2. **What is stored is what the scan wrote.** For each of the 351,774 whole jobs the stored file has the size
   and fingerprint that the job took from its own disk before storing. This matters because of the storage
   fault described in `verify/README.md`.
3. **The largest rows twice.** The 810 rows that ran in parts were computed a second time, part by part:
   5,598 of 5,598 with the same counters and fingerprints. These rows hold 24.6% of all records.
4. **Nothing lost on the way to the count.** Every record file went into the count with the fingerprint of its
   job. In equals out for the sorting step. Both counts read the same 933,042,863,095 records.
5. **Two counts.** `kcount.c` merges a range and counts in one pass. `kregroup.py` with `waysc12.c` regroups
   the same files another way and counts with a different way counter. They agree on every range in records,
   numbers, candidates, the tables and a digest over every candidate with its ways.
6. **A third count.** For the 13,734 numbers with nine or more ways: plain Python, with SymPy for the
   factoring. Each has exactly the listed ways.
7. **Known values come out.** The smallest numbers with nine, ten and eleven ways in the list are the known
   Cabtaxi(9), Cabtaxi(10) and Cabtaxi(11).
8. **A rehearsal.** Before the run, the same count programs were run on the stored records of the search for
   11 and gave the published count of 11 in every figure (`count/README.md`).

## 5. What went wrong on the way

- **Zero-filled status files.** Twice during the scan a status file had its name and size but no data,
  because the container that wrote it was stopped at the wrong moment. Both were caught by the sweep that
  reads every status file, deleted, and their jobs run again (`verify/README.md`).
- **One flagged difference between the two counts.** On the last range the second count reported a
  difference in one table: pair records per number. The first count's program files every number with 64 or
  more pair records under "64". The claimed value has twelve ways, so 66 pair records, and it is in the last
  range. The second program's table says 66. Everything else on that range is equal, the first program's own
  list line for the number says 66 pair records, and both programs list the same twelve ways. In the
  rehearsal on 11 the most was 55, so the cap never showed. `check_claim12.py` accepts this difference only
  in exactly this form.
- **The count took 7.7 hours, not the 3 planned.** Sorting 22.4 TB into ranges was limited by how fast the
  storage takes writes, about 1.7 GB a second in total however many machines write. This cost time, not
  correctness.

## 6. What is not verified

- **The scan for 12 ran once.** Only the 810 largest rows ran twice. For 11 there were three full runs.
- **The scan program** `rs18.c` is C that no person has reviewed. Lean checks the theorems, not the program.
  What stands behind the program is in `../prep12/` and `../rerun/`: plain search of windows near the claimed
  value, the full searches for 9, 10 and 11 run again with the changed lattice step, rows run whole and in
  parts. The rounding in it has an error analysis by ChatGPT (`../review/roundoff/`), checked in part by
  Claude with its own programs (`../checks/check_split_rows.py`). No person has read either, and they cover
  the rounding only.
- **No outside rerun, no review.** Nobody outside the project has run or read any of this.
- **The proof takes two facts from the computation**: that the scan found every solution on every row of the
  table, and that the count is right. Lean proves that these two facts give the claim
  (`cabtaxi12_of_rows`). It does not prove the two facts.

## 7. What the results show

`insights/insights1.py` reads the files in `results/` and prints its findings (`insights/insights1.txt`,
15 seconds, standard library only). Sections 1 to 4: the curves x^3 + y^3 = M z^3 that carry the many-way
numbers, how small the rows of those numbers are, the upper bounds for 13 to 17 ways that scaling on the
curves gives, and the census at the cut points. Section 5: how the count of pairs of ways grows (it also reads
the first search's census, `../results/m11/census_m11.json`). Section 6: the constant that Peyre's form of
Manin's conjecture predicts for that count, tested against the data. Section 7: the plain search to 10^15.
Section 8: from the formula for all pairs to the formula for pairs without a common factor, and its check
against the plain search. Section 9: the same constant for the usual height. Section 10: the 56 curves as
elliptic curves: independent points, the groups they generate, and the least numbers with 10 to 14 ways in
those groups. `insights/curves_census.py` (with `insights/mfree.c`; needs gcc) writes each listed number with five or more
ways as M z^3 and counts the curves: output in `insights/curves_census.txt`.

`insights/insights2.py` reads the statistics of all pair records and prints its checks against the plain search, the census and the
first search, the count of primitive pairs, the test by largest coordinate, the sign classes and the own rows
(`insights/insights2.txt`).

`insights/pairs_bf.c` is a plain search of every number up to a bound; its output for 10^15 is
`insights/pairs_to_1e15.txt.gz` (7 minutes on two cores), with the bin edges in `insights/edges.txt`.
`insights/pairstat.c` reads pair records once and counts them by size, by sign, by largest coordinate and by
own row; `insights/cab12g.py` runs it over every range of the count and checks every file it reads against
the count's fingerprints. `insights/mc_box_density.py` is a Monte Carlo of the real density that the write-up
uses for the count by largest coordinate (`insights/mc_box_density.txt` has the runs), and
`insights/edge_height.c` counts the pairs whose largest coordinate is exactly a given number. All of this is
discussed in the write-up, section 7. None of it is used by the claim.

`insights/lessons.py` (standard library only, half a minute; output `insights/lessons.txt` and
`insights/lessons.json`) makes the figures of the write-up's section "Lessons from the two searches" and of
the small-row paragraphs of its section 7(b). From the job ledgers: where the processor-hours went by size of
A and by size of row, the share of set-up, and how hours, records and the points of one row grew from the
search for 11 to the search for 12. From the statistics of all pair records: pairs by the size of their own
row. From the list of primitive numbers with five or more ways: for every number the least cap at which its
pairs have cover number 3, the largest set of ways that are pairwise far, and the bound of the scaled-cover
lemma, which it checks on every number, with the case of one pair checked in whole numbers on every pair of
ways. Last, the same for the best known numbers with 13 to 17 ways.

## 8. Files in `results/`

| File | What it is |
| --- | --- |
| `ledger_1.csv.gz`, `ledger_2.csv.gz` | One line per job (jobs 0 to 175,999 and 176,000 to 352,583): its rectangle of rows, its counters, its records, its fingerprint, its processor seconds |
| `scan_total.json` | The run's own totals |
| `verify_verdict.json` | The result of the checks of the stored files |
| `cuts.bin`, `cuts.json` | The 1,023 cut points of the 1,024 ranges |
| `count_total.json`, `count_total2.json` | Totals of the first and the second count |
| `count_first_by_range.jsonl.gz`, `count_second_by_range.jsonl.gz` | The result file of every range, one line a range |
| `nine_or_more_ways.json` | The 13,734 numbers with nine or more ways. A line is: n, ways, cover number, ways seen, pair records, then s and t of each way, where x = (s + t) / 2 and y = (s - t) / 2 |
| `unresolved.json` | The numbers the count could not resolve: none |
| `certificate_m12_11plus.json` | The 89 numbers with eleven or more ways, each with its ways as (x, y) |
| `final_check12.txt`, `third_count.txt` | Output of `count/final_check12.py` and `count/third_count.py` as run on 27 December |
| `dataset_index.json`, `list_ways5plus.json`, `list_ways5plus_primitive.json` | Totals of the written-out lists (`dataset/README.md`) |

The 22.4 TB of pair records are not in the package. Any job can be run again from the job list and compared
with its line of the ledger.

## 9. Who wrote this

The programs and this text were written by an AI system (Claude, by Anthropic) under Ben Diebold's
direction. No mathematician has reviewed them.
