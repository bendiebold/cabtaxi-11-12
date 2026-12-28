# The count for Cabtaxi(12)

The row scan leaves pair records: one record (n, s1, s2) for every pair of ways of a number n that the scan
found, where s1 > s2 are the sums x + y of the two ways. The count turns the records into the answer: which
numbers below the bound have how many ways.

Status of this folder: the programs, their tests, a full rehearsal on the stored records of the
Cabtaxi(11) search, and in section 5 the results of the count for 12 (27 December 2026).

## 1. What the count has to do, and how

Every record file of the scan is sorted by (n, s1, s2) and holds no record twice. So the count never sorts.
It merges.

| Step | What it does | Program |
| --- | --- | --- |
| Plan | Lists every record file of the scan with its number of records, and groups the files into units of about 10^9 records | `cab12c.py`, `plan_units` |
| Cut points | Divides the numbers n into 1,024 ranges that hold about the same number of records, from an even sample of the records. Any increasing list of cut points gives the same count; they only balance the work | `cab12c.py`, `sample_part`, `finish_cuts` |
| Stage A | One unit at a time: merges the unit's files and cuts the merged stream into the ranges | `ksplit.c` |
| First count | One range at a time: merges the range's files from all units, groups the records by n, finds the cover number of every n, and counts the ways of every candidate exactly | `kcount.c` |
| Second count | The same range again with a second program written for this purpose | `kregroup.py`, `waysc12.c` |
| Totals | Adds up the ranges and checks every fingerprint | `cab12c.py`, `total`; `cab12c2.py`, `total2` |
| Third count | Takes the full list of numbers with nine or more ways and counts each one again from nothing | `third_count.py` |

A candidate is a number whose cover number is at least 2. The cover number of n is the least number of ways
that meet every recorded pair of n. By the cover corollary of the Cap Theorem (Lean: `CoverTwo`,
`twelve_cover_three_rows_12`, `eleven_cover_two_rows_12`), a number below the bound with twelve ways has
cover number at least 3 in a complete set of records, and one with eleven ways has cover number at least 2.
So counting every candidate with cover number 2 or more misses no number with eleven or twelve ways.

For a candidate the ways are counted exactly, with no use of the records beyond the hint they give for
factoring: n is factored completely, and every divisor s of n with s^3 <= 4n is tested. The divisor s is the
sum of a way exactly when (4n/s - s^2)/3 is a perfect square. A cofactor is accepted as prime only by a
deterministic test (13 Miller-Rabin bases, valid below 3.3 x 10^24). A number with a larger cofactor is not
counted: it is written out as unresolved, and `bigprime.py` then settles it with a Lucas certificate.

## 2. Fingerprints: how a lost or changed record would show

A fingerprint of a set of records is four numbers: the count, two sums and one exclusive-or over the
records. It does not depend on order, and the fingerprint of two sets with no record in common is the sum
(and exclusive-or) of theirs.

The scan stores the fingerprint of each job's records in the job's status. The count then checks:

1. Stage A recomputes the fingerprint of every input file while it reads it, and stops if it differs from
   the status of the job.
2. Stage A stores the fingerprint of every output file in a marker. The fingerprints of all inputs and of all
   outputs of a unit must agree.
3. The first count recomputes the fingerprint of every file it reads and compares it with the marker.
4. The totals add everything up. The count is called complete only if every unit and every range is there,
   every job of the plan was read with its own fingerprint, the fingerprint of all stage A inputs equals the
   fingerprint of the plan, the fingerprint of all stage A outputs equals the fingerprint of all inputs of
   the first count, and the scan's own total agrees.

A file's name is never taken as proof that the file is whole. Outputs are written under a temporary name,
saved, and only then renamed. The reason is in `../verify/README.md`: on the storage used, a file's name
and size can appear before its data.

## 3. Two counts, and a third

The first and the second count share nothing but the input files.

| | First count | Second count |
| --- | --- | --- |
| Merge and grouping | `kcount.c` (C) | `kregroup.py` (Python with NumPy) |
| Cover number | in `kcount.c` | in `kregroup.py` |
| Exact ways | divisors built largest prime first, with their cofactors | `waysc12.c`: every divisor s with s = n (mod 6), its own arithmetic |

For every range the two must agree on the number of records, of numbers and of candidates, on every
histogram, and on three digests. A digest is an order-free sum over all candidates of a mix of (n, ways), so
two programs that agree on the digests agree on the way count of every candidate. In the run both counts
read one local copy of the range's files (`cab12c2.py`, `count_both`).

The third count (`third_count.py`) is plain Python with SymPy's factoring. It takes the complete list of
numbers with nine or more ways. For each one it checks every listed way by x^3 + y^3 = n, then finds all
ways from the factorisation alone and compares.

## 4. Tests done before the run

**The complete case of 8.** `local_test.py` runs the drivers' own code, without Modal, on the complete
search for Cabtaxi(8): 46 checks pass. The count reproduces the published count of 8: the record
fingerprint, the numbers, the candidates, every histogram, the cover numbers and the exact ways. The checks
also make faults on purpose. A changed record file, a record file that grew after the plan, a changed range
file and a missing or empty status are each refused.

**Rehearsal on the Cabtaxi(11) records.** The 28,908,865,599 stored records of the Cabtaxi(11) search were
laid out like a scan of 12 (`cab12r.py`) and counted with the programs of this folder, start to end: plan,
cut points, stage A in 33 units, both counts over 256 ranges, totals, third count. `rehearsal/compare_m11.py`
compares the result with the published count of 11 (`results/m11/count_result.json`): all 19 compared
quantities are equal. Among them: 27,340,183,057 numbers, 744,978,927 candidates, 20,931,959 with cover
number 3 or more, every histogram, 621 numbers with nine or more ways (584 with nine, 36 with ten, one with
eleven), no unresolved number, no bad record. The third count finds exactly the listed ways for each of the
621 numbers. The files are in `rehearsal/`.

| File in `rehearsal/` | What it is |
| --- | --- |
| `first_count.json`, `second_count.json` | Totals of the two counts as run by `count_both` |
| `first_count_stage_b.json`, `second_count_recount.json` | The same two counts run earlier as separate jobs |
| `nine_or_more_ways.json` | The 621 numbers with all their ways |
| `compare_m11.py`, `compare_cb.py` | The comparisons |

**The way counters on random numbers.** `stress_ways.py` compares a way counter with a plain count by
SymPy on numbers up to 2^91 built to be hard: many small primes, large primes, with and without known
divisors. About 15,000 numbers over several seeds: no difference for `kcount.c` and none for `waysc12.c`.

**Real records of the 12 scan.** While the scan ran, 31 units (29,599,002,656 records) were counted in 32
ranges as a test. The second count agreed with the first on all 32 ranges. An earlier version of `kcount.c`
was also run on the same ranges: 28 ranges equal in every field, none different (3 had been restarted with
the newer program, 1 has no old result). This test is a sample of the records and says nothing about the
answer.

## 5. Results of the count for 12

The count ran on 27 December 2026 from 02:45 to 10:27 UTC. All files named here are in `../results/`.

| | |
| --- | --- |
| Record files read | 294,793 in 1,026 units, each job with the fingerprint of its status |
| Records | 933,042,863,095 in, the same out of the sorting step, no record twice |
| Ranges | 1,024, each counted by both programs |
| Numbers with at least one pair record | 893,981,193,343 |
| Candidates (cover number 2 or more), each counted exactly | 18,775,244,555 |
| Candidates with cover number 3 or more | 402,032,429 |
| Candidates with a way the scan had not seen | 0 |
| Unresolved numbers, bad records | 0 and 0 |
| Numbers with nine, ten, eleven, twelve ways | 12,452, then 1,193, then 88, then 1 |
| Calls of the rho factoring step | 1,072,853,845. No factor above 2^64 was met, so no Lucas certificate was needed |
| Processor-hours of the first count | 342.6 |

**The answer.** One number has twelve or more ways: 1796086752557922708257372544, with exactly twelve (cover
number 11, all 66 pairs of its ways recorded).

**The two counts against each other.** The second count compares itself with the first on every range in 15
items (`kregroup.py`, `compare`). On 1,023 ranges all 15 are equal. On the last range 14 are equal and one
differs: the table of pair records per number. `kcount.c` files every number with 64 or more pair records
under 64 (the line `hp[g<64?g:64]++`), and the number with twelve ways has 66. The second count's table says
66. The digests over every candidate with all its ways are equal on that range too, and both programs list
the same twelve ways. `final_check12.py` and `../../checks/check_claim12.py` accept a difference only in
exactly this form: the single difference of its range, and gone once both tables file 64 and more alike.

**The third count.** `third_count.py` on `nine_or_more_ways.json`: 13,734 numbers checked, each with exactly
the listed ways; the largest prime factor met is 21,019 (`third_count.txt`).

**Agreement with known values and with the search for 11.** The smallest listed numbers with nine, ten and
eleven ways are the known Cabtaxi(9), (10) and (11). Up to Cabtaxi(11) the list holds the same 621 numbers,
with the same ways, as the count of the search for 11.

`final_check12.py` reads the two totals and the list and prints these checks (`final_check12.txt`: all 16 pass).

## 6. Who wrote this

The programs and this text were written by an AI system (Claude, by Anthropic) under Ben Diebold's
direction. No mathematician has reviewed them.
