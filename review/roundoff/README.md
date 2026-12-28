# Cabtaxi numerical coverage supplement

This review is specific to Ben Diebold's [Cabtaxi(11) and Cabtaxi(12), version 1.0](https://doi.org/10.5281/zenodo.25707426). The source archive remains unchanged. No step here enumerates the solution points for either search.

## Read first

**Cabtaxi-roundoff.md** contains the numerical argument. The PDF has the same substance. **SPLIT.md** gives the detailed justification for the finite check of the 810 partitioned rows. All scalar checks use exact fractions or integers. The finite setup check compares the C reduction with an integer implementation and checks separation of every rounding decision. Proof of the analytic inequalities still requires reading the note.

## Reproduce

Use an extracted, trusted copy of the release. In these commands the original directory `cabtaxi-11-12` is a sibling of this supplement. Python 3 uses only the standard library. The last two checks require Linux x86-64, GCC and the C math library. The binary comparison also requires GNU objdump. The checks write temporary builds outside the original directory.

```sh
python3 check_bounds.py ../cabtaxi-11-12
python3 split_audit.py ../cabtaxi-11-12
python3 rebuild_ids.py ../cabtaxi-11-12
```

- `check_bounds.py` also works with no arguments. In that mode it skips comparing the three scanner hashes and the two run configurations. It tests the constants used after the analytic reductions, with no input-row sampling.
- `split_audit.py` checks the split-row inventory and verifies the basis decisions before point enumeration. It requires a matching release source and plan. It enables `CHECKID` and uses a temporary source copy with `lat_enum` replaced by an immediate return. It verifies the sector representatives, divisors, exact quotients, indices and tie rules, and compares ledger counts. The three local builds produced the same results. The counts are per build.
- `rebuild_ids.py` is an optional provenance check. It builds for six explicit targets without executing those binaries. A different toolchain can produce different IDs. Example targets do not identify the historic CPUs uniquely. Only the first 16 hexadecimal characters of each SHA-256 digest are available for comparison.
- `logs/` contains actual outputs from this review. SHA256SUMS covers the files in this supplement apart from itself.

## Optional environment check

For a retained worker image, compile the small probe in that image with the scanner's compiler options. The probe reads the operating mode of its own process. A match supports the numerical assumptions. It cannot recreate the state of a past worker or certify a compiler. The stored example was run on the review host.

```sh
gcc --version
gcc -dumpmachine
gcc -O3 -march=native probe.c -o probe -lm
./probe
```

To strengthen the historical record without repeating any search, preserve any available original image identifiers, compiler details, binaries, launch commands and per-worker logs. Distinguish contemporaneous evidence from a later probe. If a retained build contradicts the model, identify its affected workers and rows before deciding whether any recalculation is necessary.

## Source guide

Numbers below identify the start of a relevant definition or statement in release 1.0. The production tree paths in rs17 and rs18 use `red_pair`.

| Decision | search/rs14.c | rerun/rs17.c | prep12/scan/rs18.c |
| --- | ---: | ---: | ---: |
| Form evaluation | 125 | 176 | 178 |
| Final reduction routine | 150 | 391 | 394 |
| Point screen | 241 | 312 | 315 |
| Single lattice | 395, 413 | 430 | 433 |
| Subtree pruning | none | 455 | 458 |
| Ellipse endpoints | 286 | 473 | 476 |
| Split residue | none | none | 493 |
| Row setup | 347 | 567 | 571 |
| C form assembly | 383 | 609 | 613 |
| Coordinate cap | 437 | 671 | 675 |

Relevant launchers are `search/cab.py`, `results/aws/aws_driver.py`, `rerun/cabt.py` and `cabtaxi12/scan/cab12s.py`. The setup and integer-root discussion additionally concerns `search/mkbitmap.c`, `rerun/mkbitmap2.c`, `count/ways2.c`, `count/waysc.c`, `cabtaxi12/count/kcount.c` and `cabtaxi12/count/waysc12.c`.

## Suggested manuscript wording

> For the released search bounds, a separate rounding-error analysis establishes that the scanner's floating-point tests preserve all required points under binary round-to-nearest arithmetic with 53 significand bits in double precision and at least 64 in long double, subject to the execution conditions stated in the supplement. The proof allows inexact reduction decisions. A finite integer check of all 810 partitioned rows verifies consistent basis selection under this model. The remaining assumptions include the correspondence between the released source and the historical executions and the correctness of the implementation outside these numerical tests.

Two source comments deserve clarification in a future revision. The small condition number is measured in the Eisenstein metric, while the matrix in the stored coordinates admits the bound $4B/(B-A)$. A safe complex magnitude for a normalized valid pair is $\sqrt{3}\,C$, and the cubic screen itself uses a rounding allowance. Neither correction requires changing a production threshold under the stated arithmetic model.
