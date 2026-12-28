# The Cabtaxi(12) scan: program, job list, driver

Nothing in this folder is part of the Cabtaxi(11) claim. It is the preparation of the next search, and it is
posted with the claim so that the starting point of that search is on record.

**Status.** The scan started on 25 December 2026 at 17:14 UTC on Modal, with the program, the job list and the driver in this folder, and ended on 27 December at 02:38 UTC. Its results, the count and the checks are in `../../cabtaxi12/`. This page is left as it was written before the run.

The scan lists every pair of ways on every row of the table for 12. It is the long step. The count that follows
it (which numbers have twelve ways) is not built yet at this size.

## 1. What changed in the search program

The Cabtaxi(11) claim rests on `search/rs14.c`. The scan for 12 uses `rs18.c`, which is three steps away from it.
Each step is a script whose every replacement must match the older file exactly once, so the chain can be read and
rebuilt: `rerun/make_rs15.py`, `rerun/make_rs17.py`, `make_rs18.py` in this folder.

| Step | What changed | How it was tested |
| --- | --- | --- |
| `rs14.c` to `rs15.c` | Arithmetic that is safe at the size of 12: no overflow when a pair is written, faster factoring, a margin in the floating-point tests that grows with the shape of the row, a table of norms that can be loaded as a window. Same records in the same order. | Same records on six rectangles of the 11 table. At the 12 size: 258 pairs found by a plain search in three windows, all 258 found again (`prep12/README.md`). |
| `rs15.c` to `rs17.c` | The lattices of a system are built as a tree over the divisors, one prime at a time, each from its parent. A branch is skipped when the lattice at its root has no vector short enough for any ellipse in the branch. This is the change that makes 12 affordable: the 11 table takes 1,233 processor-hours instead of 2,668. | The whole searches for 9, 10 and 11 were run again with it. Same records each time, and for 11 the same count and fingerprint in every one of the 16,279 chunks (`rerun/`). The facts the step uses are proved in Lean (`lean/CabLean/Prune.lean`). |
| `rs17.c` to `rs18.c` | A row can be run in parts. With `RS_PART=p/k` the program walks, in every lattice, only the lattice rows j with j = p (mod k). Four lines of code. Without `RS_PART` it is `rs17`. | Six rows at the 11 and 12 sizes, in 3 to 16 parts: the parts together give exactly the whole row's records (`split_test.py`, `split_test.log`). The merged file of the sorted parts equals the sorted file of the whole row byte for byte (`merge_test.sh`, and the driver's own test). |

No theorem changed. The Cap Theorem, the Row Theorem and the reduction to the two statements about program output
are as posted for 11. The cap for 12 was proved in Lean before any of this (`Cap12.lean`).

What Lean now holds about the tree step (`Prune.lean`, seven short theorems): a lattice lower in the tree lies
inside every lattice above it; the test the program makes modulo p decides membership in the child lattice; in each
of the three cases the new basis generates the child lattice; and if the root of a branch has no nonzero vector
inside the largest ellipse of the branch, no lattice of the branch has one. Lean does not check the program. It
does not check that the C code computes these objects, and it does not check the floating-point margins. The
evidence for the code is the three complete reruns.

## 2. Why rows are run in parts

A few rows are very heavy. The row A = 1, d = 6 has about 8.7 x 10^13 lattice points in its search regions, more
than a day of processor time. Jobs that long are lost when a machine is taken away. `rs18` cuts such a row into
parts that visit disjoint sets of lattice points. One solution is met at several points of a row, so two parts can
write the same record. The parts are sorted, merged, and repeats are removed (`rsort.c`, `rmerge.c`).

## 3. How big the scan is, and how long

**Size.** `dry3.py` draws 8,000,000 rows of the table at random with known probabilities and sets each one up
without searching it. Weighted sums give the totals (`dry3_summary.json`): 1.373 x 10^11 rows to solve (standard
error 0.009 x 10^11), 8.44 x 10^14 lattices, 5.69 x 10^16 lattice points. The sample gives the known size of the
table to within 0.01%. Half of all lattice points lie in rows with more than 10^8 points each.

**The heavy corner.** `heavy_region.py` sets up every row with (A + d) d <= 5,000,000, not a sample:
1,166,212 rows to solve, 1.28 x 10^16 lattice points (22% of all). 1,101 of these rows have more than 10^12 points and
59 have more than 10^13 (`heavy_region_summary.json`).

**Time.** `time_sample.py` runs 10,000 rows of the sample for real and scales up. The same method on the 11 table
gives 1,215 processor-hours. The run took 1,233. For 12 it gives 75,000 to 80,000 processor-hours
(`time_sample_summary.json`).

**The shape of a row.** The program tests a lattice point fully only when it passes a quick screen on three sums.
The share of points that pass depends on the shape of the row, B / A with B = A + d, and is close to
(B / A) / 1000 up to 1 (`pass_frac.py`, `pass_frac.log`: 70 rows from 10^8 to 10^13 points). A screened point costs
about 1.2 nanoseconds and a fully tested one about 15 (`ns_by_shape.py`). So rows with small A and large d cost up
to twelve times more per point than the others. They hold little of the total, but a job list that ignores this
has jobs that run for hours.

## 4. The job list

`plan12.py` cuts the table into rectangles of rows, one job each, with a model of the time of every piece. The
model only balances the jobs. What is searched is fixed by the rectangles, and the check that they tile the table
is exact and uses no model.

The list was cut three times. Each pilot run showed something the model had missed.

| Version | What the pilot before it showed | Jobs |
| --- | --- | --- |
| 1 | | 326,857 |
| 2 | Pilot 1: when A is not a norm, a job of that single A has no row to solve and takes no time, and the others take longer than planned. | 361,596 |
| 3 | Pilot 2: jobs of small A and large d ran up to ten times longer than planned. The cause is the screen described above. | 352,584 |

Version 3 is the one the scan uses (`plan12_modal_v3.json.gz`):

- 352,584 jobs. 810 heavy rows are split into 5,598 parts, so 357,372 runs in all.
- Its rectangles tile the table exactly, and the pairs (A, d) in them add up to 6,354,356,065,503, the size of the
  table (`plan12_modal_v3.log`).
- `verify_plan.py`, written separately, checks the tiling A by A at 977,415 values of A, among them every edge of
  a job: no fault (`verify_plan_v3.log`).
- Model total 79,695 processor-hours. No run is planned above 30 minutes.
- sha256 of the unpacked JSON: `81afdbd4ee5c8c18dc94b9f5a0fca223ff6895214ef6dbeaffd8996107a59c4c`. Packed for the
  driver by `mkplanbin.py` (five 64-bit integers per job): `6bbfac2b4755fd5543c864f29e025ae4811ab076dfc41b12b4da41bef843857e`.

`plan12.py` reads two data files that are not in this package because of their size (133 MB together): the
sample of `dry3.py` and the rows of `heavy_region.py`. Both scripts are here and write them again. Against the 111
pilot jobs that had finished under versions 1 and 2, the version 3 model gives actual time over planned time
between 0.15 and 2.5, median 0.97 (`pilot_model_check.json`).

## 5. The driver

`cab12.py` runs one job in one Modal container (`gen_deploy.py` fills in the run name, the plan and the
checksums). For each job it:

1. checks the sha256 of every source file and of the plan, and compiles the programs;
2. loads the table of norms: one shared table of 2^31 bits for most jobs, or a window built for the job when its
   rows reach further (`rerun/mkbitmap2.c`);
3. runs `rs18` on the rectangle, or on one part of a split row;
4. sorts the records by (n, s1, s2), removes repeats, and takes the order-free fingerprint (`search/fp.c`);
5. writes the records and a status file with every counter of the program.

A split row is finished by `merge`: a k-way merge of its sorted parts with repeats removed, a fingerprint of the
merged set, and a check that the counters that must agree in every part do agree. `scan` and `combine` add up the
status files into totals and a ledger with one line per job.

`local_test.py` runs the driver's own code on a small made-up plan without Modal: 9 checks, among them two split
rows whose merged output equals the whole row, and jobs that need a window of the table.

## 6. Pilots

All three ran on Modal with the real driver, on jobs taken from the job list of the time.

| Pilot | Job list | Runs | Result |
| --- | --- | --- | --- |
| 1 | version 1 | 96 jobs and 2 split rows in 9 parts | No run failed. 94 of the 96 jobs finished, at 0.60 to 3.55 times the planned time, median 0.97. Two jobs of one A with a long range of d were stopped after two and a half hours. Both split rows merged. |
| 2 | version 2 | 56 jobs and 1 split row in 3 parts | All finished, none failed. 0.17 to 5.28 times the planned time, median 0.93. The job at 5.28 was A = 9 with d from 9,484 to 16,917. It led to the measurement of the screen. |
| 3 | version 3 | 83 jobs and 4 split rows in 37 parts | All finished, none failed. 0.09 to 3.56 times the planned time, median 0.90, nine in ten under 1.9. The longest took 64 minutes. All four split rows merged. The largest, A = 1 and d = 15, gave 2,316,179,261 records from 28 parts. |

Pilot 3 also showed that one run can write hundreds of millions of records (the largest wrote 653,815,757, about 16 GB), and that the sorter of the time
held a whole file in memory. `rsort.c` was rewritten before the scan: a large file is sorted in runs of 2^24
records and the runs are merged. Its output is the same byte for byte, on made-up files and on a real file of
23,659,358 records, and the driver's local test passes with it (`local_test.log`). The pilots used the older sorter.

`pilot1.json`, `pilot2.json` and `pilot3.json` list the jobs with the planned time of each.
`pilot1_results.json`, `pilot2_results.json` and `pilot3_results.json` hold what each finished run reported:
processor time, records, lattice points, live rows, lattices.

## 7. What is not done

- The count step at the 12 size. At 11 every counting job read every chunk file. That does not scale, so the
  records have to be partitioned by n first. And the exact count of ways needs a primality proof for numbers up
  to 7.2 x 10^27, above the range where the test used for 11 is proved.
- In the window check of `prep12/README.md`, 47 of the 305 pairs lie on the 35 heaviest rows and were not
  tested. The scan itself covers those rows, so its records can be compared with these pairs when it is done.
- No mathematician has reviewed any of this, and nobody outside the project has run it.

## Files

| File | What it is |
| --- | --- |
| `rs18.c`, `make_rs18.py` | The program of the scan, and the script that makes it from `rerun/rs17.c` |
| `split_test.py`, `split_test.log`, `merge_test.sh` | A row whole against the same row in parts |
| `rsort.c`, `rmerge.c` | Sort a record file and drop repeats; merge sorted files and drop repeats |
| `dry3.py`, `dry3_summary.json` | The size estimate from 8,000,000 rows |
| `heavy_region.py`, `heavy_region_summary.json` | Every row with (A + d) d <= 5,000,000, set up without searching |
| `time_sample.py`, `time_sample_summary.json` | The time estimate |
| `ns_by_shape.py`, `ns_by_shape.log`, `pass_frac.py`, `pass_frac.log` | Time per lattice point and the share of points that pass the screen, against B / A |
| `cost_fit12_v3.json`, `plan12.py` | The time model and the script that cuts the job list |
| `plan12_modal_v3.json.gz`, `plan12_modal_v3.log` | The job list of the scan and what the script printed |
| `verify_plan.py`, `verify_plan_v3.log`, `mkplanbin.py` | The separate check of the tiling; the packer |
| `cab12.py`, `gen_deploy.py`, `launch_batch.py`, `local_test.py`, `local_test.log` | The Modal driver, its deploy step, the launcher, the local test and its output |
| `pilot1.json`, `pilot2.json`, `pilot3.json`, `pilot1_results.json`, `pilot2_results.json`, `pilot3_results.json`, `pilot_model_check.json` | The pilots |

The scripts were run from one working folder with the compiled programs next to them. Several write scratch files
under `/tmp`. `norms.bin` in two of them is the table of norms of the 11 run (`search/README.md`).
