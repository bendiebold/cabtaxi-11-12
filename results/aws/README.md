# Second full run, on AWS

The whole Cabtaxi(11) search was run a second time, on a different platform, set up separately from the first
run. Both runs found the same records.

| | First run | Second run |
| --- | --- | --- |
| Platform | Modal, thousands of one-core containers | AWS, one hpc7a machine (AMD EPYC 9R14, 192 cores), 190 jobs at a time |
| System and compiler | Debian, gcc 14.2 | Ubuntu 26.04, gcc 16.2 (conda-forge) |
| Driver | `search/cab.py` | `aws_driver.py` (this folder) |
| Split of the table of rows | 16,279 chunks, `search/m11/plan.json` | 90,532 jobs, `jobs.json`, cut by the driver's own rule |
| Rows covered | 117,111,997,439 | 117,111,997,439 |
| Pair records | 28,908,865,599 | 28,908,865,599 |
| Fingerprint s1 | 17970892862347484816 | 17970892862347484816 |
| Fingerprint s2 | 5387199463838281392 | 5387199463838281392 |
| Fingerprint xor | 12803991171877715900 | 12803991171877715900 |
| Failed jobs | 0 | 0 |
| Processor-hours | 2,713 | 2,051 |
| Ran | 24 December 2026 | 21:14 UTC 24 December to 08:47 UTC 25 December 2026 |

The fingerprint is order-free: three 64-bit sums over all records. Two runs with the same record count and the
same fingerprint wrote the same set of records, whatever the order and whatever the split.

## What was set up again, and what was shared

Set up again on the AWS machine: the three C programs were compiled there from source, the table of norms
(783 MB) was built there by `mkbitmap` and has the same checksum as the first run's, the table of rows was cut
into jobs by a different rule, and a different driver ran the jobs and added up the results.

Shared: the source of the search program `search/rs14.c`, of `search/fp.c` and of `search/mkbitmap.c`. The
checksums of the three source files on the machine equal the ones in `SHA256SUMS`.

So this run tests the platform, the compiler, the split and the bookkeeping. It does not test the method or the
logic of the search program. The third run in `rerun/` changes part of the program.

## Files

| File | What it is |
| --- | --- |
| `total.json` | The totals, as written by `aws_driver.py total` at 08:47:14 UTC on 25 December. `modal` is the first run's fingerprint, built into the driver for the comparison. `fp_raw` is before, and `fp` after, the removal of repeats inside a job (none were found: `removed` is 0) |
| `aws_driver.py` | The driver: `plan`, `test`, `run`, `total` |
| `jobs.json` | The 90,532 jobs. `python3 aws_driver.py plan` writes this file again, byte for byte |
| `run_0_of_2.log`, `run_1_of_2.log` | Progress logs of the two halves (even and odd job numbers), times in UTC. The first half was stopped and started again twice in its first 40 minutes. Finished jobs are kept and skipped on a restart |
| `chain.log` | The watcher that started the second half when the first closed and then wrote the totals |

The 90,532 result lines (one per job: its rectangle, rows covered, records, fingerprint, time) are 30 MB and are
published next to this package as `aws_run_jobs.tar.gz`:

    a4d0d2233732c3fa9e14f5d8e492b813262f657f1ef4dfbf062305bba077795f  aws_run_jobs.tar.gz
    34aeb900bd81f30ef6e1581fe7b62905786cd45219ed6bf52a0d3fb0ff1fd527  results_0_of_2.jsonl   (45,266 jobs, 1,038 hours)
    9aa0b97532b8e30dd5655931ee1357b877568510790c46b2f7dffb10dd16a67e  results_1_of_2.jsonl   (45,266 jobs, 1,013 hours)

`python3 aws_driver.py total results_0_of_2.jsonl results_1_of_2.jsonl` adds them up to `total.json`.

## Run it again

The driver expects `~/cab/src/rs14`, `~/cab/src/fp` and `~/cab/norms.bin` (built as in `search/README.md`).

    python3 aws_driver.py plan            # writes ~/cab/jobs.json and prints its checksum
    python3 aws_driver.py test            # three chunks of the first run, compared with its ledger
    python3 aws_driver.py run 0 2 190     # half 0 of 2 with 190 workers; run 1 2 190 for the other half
    python3 aws_driver.py total ~/cab/results_0_of_2.jsonl ~/cab/results_1_of_2.jsonl
