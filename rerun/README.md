# Third full run, with a changed search program

After the claim's run and its repeat on AWS, the whole Cabtaxi(11) search was run a third time on Modal with a
changed program, `rs17.c`. It was written to make the Cabtaxi(12) search affordable. Running it over the whole
11 table, and over the 9 and 10 tables, is its test: it has to find the same records.

It does.

| Search | Chunks | Pair records | Fingerprint | Lattices skipped by the new step | Search program time, first run | With rs17 | Ratio |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Cabtaxi(9) | 242 | 129,063,177 | same | 5,834,473,496 of 17,358,405,872 (34%) | 3.2 hours | 1.9 hours | 1.73 |
| Cabtaxi(10) | 2,368 | 3,019,889,029 | same | 286,407,689,054 of 771,548,102,592 (37%) | 154.6 hours | 80.5 hours | 1.92 |
| Cabtaxi(11) | 16,279 | 28,908,865,599 | same | 4,632,626,905,668 of 11,805,220,223,352 (39%) | 2,668.5 hours | 1,233.1 hours | 2.16 |

Times are processor time inside the search program. The Cabtaxi(11) run was on 24 and 25 December 2026.

For Cabtaxi(11) the comparison is also made chunk by chunk: all 16,279 chunks have the same number of records
and the same fingerprint as in the first run's ledger (`t11_ledger.csv` against `results/m11/chunks_m11.csv`).
`checks/check_claim.py` compares the two files line by line.

The counters agree as well: rows, rows solved, systems, lattices, empty lattices, quadruples and records are
equal in the two runs. One counter differs, the number of lattice points looked at: 568,471,582,629,999
against 568,471,582,003,976, a difference of 626,023 spread over 231 chunks. The program looks at every lattice
point in a region slightly larger than the exact one, and where the edge of that margin falls depends, in
floating point, on which basis of the lattice is used. The records are the same, as the fingerprints show.

## What changed

The Row Theorem turns each row into a list of small systems, and each system into one lattice for every divisor
H of a number D. `rs14.c` built every lattice from nothing.

`rs17.c` walks the divisors as a tree, one prime at a time. Each lattice is built from its parent, and with
each basis vector it carries the exact quotient that proves the vector is in the lattice. Every division is
checked to be exact. If a lattice already has no vector short enough to reach the search region of anything
below it in the tree, the whole branch is counted as empty and never built. `make_rs17.py` states the step and
why it is exact.

`rs17.c` is made from `rs14.c` in two steps, each by a script whose every replacement must match exactly once:

    python3 make_rs15.py ../search/rs14.c rs15.c     # safe arithmetic for the Cabtaxi(12) size, faster factoring
    python3 make_rs17.py rs15.c rs17.c               # the lattice tree

Both scripts write the files in this folder again, byte for byte.

## What this run does and does not show

It tests the part of the program that was rewritten, the lattice set-up, against the old code on the full table:
two differently written versions of that step give the same records everywhere.

It does not test what the two programs share: the Row Theorem's formula as coded, the walk over the points of
each lattice, the rule that writes a pair from its own row only, and the record writer. It used the same plan
and the same table of norms as the first run.

## Other tests of rs15 and rs17

- A test build of `rs17.c` (`-DCHECKID`) checks at every lattice that the basis has the right index and that
  every quotient is exact. It ran clean on five blocks of the 11 table, the largest with 117 million lattices.
- `rs17` against `rs15`, record sets and all counters: eight blocks of the 11 table and three blocks at the
  Cabtaxi(12) size. All equal.
- `rs15` against `rs14`: six rectangles of the 11 table, same records. And at the Cabtaxi(12) size, see
  `prep12/`.

The output of these tests was not kept as files.

## Files

| File | What it is |
| --- | --- |
| `rs17.c`, `make_rs17.py` | The changed search program and the script that makes it from `rs15.c` |
| `rs15.c`, `make_rs15.py` | The step between: `rs14.c` made safe for the Cabtaxi(12) size |
| `mkbitmap2.c` | Builds a window of the table of norms, for sizes where the whole table is too big to load |
| `cabt.py` | The Modal driver of this run: one chunk per container, the records fingerprinted and not kept |
| `t9_total.json`, `t10_total.json`, `t11_total.json` | Totals of the three runs. `first_run` holds the first run's totals for comparison |
| `t11_ledger.csv` | One line per chunk of the Cabtaxi(11) run: records, fingerprint, time, lattices skipped |

## Run a chunk yourself

    python3 checks/rerun_chunk.py --rs17 --quick      # three chunks with rs17, compared with the first run's ledger
    python3 checks/rerun_chunk.py --rs17 IDX ...      # any chunk

`rs17` takes the same command line as `rs14` (see `search/README.md`). `RS_STAT=1` prints the number of
lattices skipped. `RS_OLDLAT=1` makes it build the lattices the old way.
