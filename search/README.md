# The search

| File | What it does |
| --- | --- |
| `rs14.c` | The row search. `rs14 job N out.bin K norms.bin Alo Ahi Dlo Dhi 22` solves every row (A, A + d) with Alo <= A <= Ahi, Dlo <= d <= Dhi, A d <= K, A and A + d coprime norms, and writes each pair of ways found, once, from its own row. A record is 24 bytes: n in two 64-bit words, then the sums s1 > s2 as 32-bit words. The last line it prints has its counters, among them `raw_pairs`, the number of pairs (A, d) the job covers |
| `mkbitmap.c` | Builds the table of norms: bit i is 1 when i is a norm of an Eisenstein integer. `mkbitmap 6263693184 norms.bin` |
| `fp.c` | Fingerprint of a record file that does not depend on the order of the records |
| `collate2.c` | Sorts records into buckets by number and computes cover numbers |
| `cab.py` | The driver used on Modal: plans the run, runs the chunks, keeps one small file per chunk, runs the first count. Its image is Debian with gcc 14.2 |
| `m11/config.json`, `m11/plan.json`, `m11/plan.sha256` | The settings and the 16,279 rectangles of the run for 11. `windows.json` lists the seven windows of the plain-search check |
| `m10/` | The same for the run that reproduced Cabtaxi(10) |

The mathematics behind `rs14.c` is the Row Theorem (`THEOREMS.md`). The program sets the ranges of its lattice
walks in floating point with safety margins and confirms every solution in exact integers before writing it.
No person has reviewed this program. The rounding in it has an error analysis by ChatGPT (`review/roundoff/`),
checked in part by Claude (write-up, Rounding in the search programs); they cover the rounding only.
`checks/rerun_chunk.py` reruns any chunk and compares it with the ledger `results/m11/chunks_m11.csv`.

The ledger has one line per chunk: the rectangle, the counters, the number of records, the SHA-256 of the
chunk's output file, the fingerprint, and the processor time.

A later version of the search program, `rs17.c`, is in `rerun/` with the third full run of the search. It was
written for the Cabtaxi(12) size and builds its lattices another way.
