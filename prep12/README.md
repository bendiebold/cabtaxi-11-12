# First steps toward Cabtaxi(12)

Nothing in this folder is part of the Cabtaxi(11) claim. These are the first measurements and checks for the
search for 12, written before it ran. The run itself and its result are in `../cabtaxi12/`. What came after them is in `scan/`: the program of the scan, the job list, the driver and the pilot
runs (`scan/README.md`).

**Conjecture.** Cabtaxi(12) = 1796086752557922708257372544 = 19^3 x Cabtaxi(11). This is Duncan Moore's 2008
upper bound. Call it N12.

The cap for that search is proved in Lean (`lean/`, `Cap12.lean`): 289,433,581,691. The limit on d is
1,929,578,421. The table of rows has 6,354,356,065,503 pairs (A, d), 54 times the table for 11.

## 1. How big the search is

`dry_estimate.py` draws rows of the 12 table at random, with known probabilities, and asks `rs15` (in a mode
that sets up a row without searching it) how many lattices the row has and how many lattice points lie in its
search regions. Weighted sums over the sample estimate the totals of the whole table.

| Quantity | Estimate for 12 | Standard error | The 11 run, for scale |
| --- | --- | --- | --- |
| Rows of the table (exact: 6.354 x 10^12) | 6.340 x 10^12 | 0.011 x 10^12 | 1.171 x 10^11 |
| Rows to solve (A and A + d coprime norms) | 1.37 x 10^11 | 0.02 x 10^11 | 3.01 x 10^9 |
| Lattices | 8.40 x 10^14 | 0.31 x 10^14 | 1.18 x 10^13 |
| Lattice points in the search regions | 5.64 x 10^16 | 0.10 x 10^16 | 5.68 x 10^14 |

From 2,000,000 sampled rows (`dry_estimate_2.json`, printed summary in `dry_estimate_2.log`). A first sample of
20,000 rows is in `dry_estimate_1.json`. The first line of the table is the check on the method: the sample
gives the known size of the table to within 0.3%.

So the 12 search has about 45 times the rows to solve, 71 times the lattices and 99 times the lattice points of
the 11 search. The lattice step is the one `rerun/rs17.c` speeds up.

The files also hold set-up times (`prep`, `lats`). They were measured on a small shared test machine with
`rs15` and are not a cost estimate.

## 2. The program at the 12 size, against plain search

`count/win.c` is a plain search: it lists every sum of two cubes in a window of numbers and reports the numbers
hit twice. It uses no rows and no lattices. Three windows were searched: the 3.5 x 10^17 numbers just below N12,
3.0 x 10^17 numbers below 1.2 x 10^27 and 2.4 x 10^17 numbers below 6 x 10^26.

| Window ends at | Sums of two cubes in the window | Pairs of ways found |
| --- | --- | --- |
| N12 | 255,234,301 | 128 |
| 1.2 x 10^27 | 249,313,550 | 75 |
| 6 x 10^26 | 251,243,735 | 102 |

`pairs_w0.txt`, `pairs_w1.txt` and `pairs_w2.txt` list the 305 pairs: n, then s and t of each way, where
s = x + y, t = x - y and 4n = s (s^2 + 3 t^2).

The first window contains N12 itself. Its twelve ways make 66 of the 128 pairs there.

Every one of the 305 pairs has its own row under the cap. The largest row product is 193,399,925,652. They lie
on 287 different rows. `rs15` was then run on those rows at the 12 size and had to find each pair:

| Rows | Pairs | Result |
| --- | --- | --- |
| 88 rows, run on a test machine | 88 | all found |
| 164 rows, run on Modal (33 processor-hours) | 170 | all found |
| 35 rows, not run | 47 | not tested |

So 258 of the 305 pairs were tested and all 258 were found. That includes 50 of the 66 pairs of N12 itself. The
35 rows left out are the heaviest ones (more than 3 x 10^12 lattice points each at this size). `window_rows_m12.json` lists every row with its pairs and
which of the three lines it is on. `window_check_m12.json` is the summary.

This check was made with `rs15`. `rs17` was compared with `rs15` separately (`rerun/README.md`).

## 3. The program at the 12 size, against the 11 run

A pair is written only from its own row. So if `rs15` is run with the 12 limits on a rectangle of the 11 table,
the records it finds with n up to Cabtaxi(11) must be exactly the records `rs14` finds there with the 11
limits. `scale_check.py` runs both and compares the sets.

`scale_check_c.log` holds three rectangles with records: 125,495, then 1,059, then 69,978 records in common,
same set each time, out of 3,538,604, then 80,685, then 1,911,098 records found with the 12 limits.
`scale_check_a.log` and `scale_check_b.log` hold four rectangles that turned out to have no record up to
Cabtaxi(11), so they show little. Two more rectangles with records (114 and 19,358 in common) gave the same
sets. Their output was not kept as a file.

## Files

| File | What it is |
| --- | --- |
| `dry_estimate.py`, `dry_estimate_1.json`, `dry_estimate_2.json`, `dry_estimate_2.log` | The size estimate |
| `pairs_w0.txt`, `pairs_w1.txt`, `pairs_w2.txt` | The pairs of ways the plain search found in the three windows |
| `window_rows_m12.json`, `window_check_m12.json` | The window check, row by row, and its summary |
| `winrow_check.py`, `cabx.py` | The window check on one machine, and its Modal function for the heavier rows |
| `scale_check.py`, `scale_check_a.log`, `scale_check_b.log`, `scale_check_c.log` | The scale check |

The programs they call are `rerun/rs15.c`, `search/rs14.c` and `count/win.c`.
