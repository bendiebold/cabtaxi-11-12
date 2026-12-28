# Cabtaxi(11) = 261858398098545372249216 and Cabtaxi(12) = 1796086752557922708257372544

**The claims.** The smallest positive whole number that is a sum of two integer cubes in eleven ways
(negative cubes and zero allowed) is

    261858398098545372249216 = 568764^3 x 1423214

and the smallest that is one in twelve ways is

    1796086752557922708257372544 = 19^3 x 261858398098545372249216

The numbers are not new. Duncan Moore found both in 2008 as upper bounds, and Christian Boyer's page lists
them. What is claimed here is the other half: nothing smaller has eleven ways, and nothing smaller has twelve.
I could not find a published claim that either range has been searched completely.

**Status: claimed, complete, and open for checking.** First posted 28 December 2026.

- The mathematics is checked in Lean 4: 34 files, 9,793 lines, no `sorry`.
- **For 11** the computation walked 117,111,997,439 rows and wrote 28,908,865,599 records in 2,713
  processor-hours. It was run in full three times, and all three runs found the same records: on Modal; on AWS,
  set up separately and split a different way (`results/aws/`); and on Modal again with a changed search
  program (`rerun/`).
- **For 12** the computation walked 6,354,356,065,503 rows and wrote 933,042,863,095 records in 91,881
  processor-hours on Modal, from 25 to 27 December 2026. It was run once. Every record file was read back
  against its fingerprint, the 810 largest rows were computed a second time, and the records were counted by
  two different programs and, for every number with nine or more ways, a third time by a short Python
  program that uses SymPy's factoring (`cabtaxi12/`).
- No mathematician has reviewed any of this. Nobody outside the project has rerun it.

Please read it as two claims with their evidence attached, not as accepted results. If you can break either,
I want to know.

**Two further claims** (added 27 December 2026; write-up, sections 8 to 10):

- **Claim 3: numbers with 13 to 100 ways.** Each is an upper bound for a cabtaxi number. They equal the
  published bounds in 30 cases, are smaller for 33, 34 and 45 to 57 ways, and for 58 to 100 ways I found no
  published bound. Lean has checked every way. Each is also the least number of a stated family built from
  the curves the search met (`candidates/`).
- **Claim 4: Taxicab(7) > 8.09 x 10^26.** No number up to 809766799448453918141249261 is a sum of two positive
  cubes in seven ways, if the search for 12 is right. The lower bound on Christian Boyer's page is 10^23, and
  the known upper bound is 2.49 x 10^28 (`taxicab/`).
  Sefika Ozturk's public Lean project on Taxicab(7) aims at the exact value and is not finished: its page
  reports the search run in C++ and the formal check not yet run. If that search is right, this bound
  follows from it. Mine is an independent check of the lowest thirtieth of the range.
- **Outside checks.** The lists of the two searches reproduce the counts that Uwe Hollerbach and Bill Butler
  published in 2010 and 2011 (`taxicab/`).

These have the same standing as the first two: worked out by the AI system, checked by scripts and in part by
Lean, reviewed by no one. The first two claims do not depend on them.

## Who made this

I am Ben Diebold. I am a hobbyist and an AI geek, not a mathematician. Over the past year I finished a master's
in AI from Georgetown and, to get ready for my PhD program, started taking a lot of maths classes through UC
Berkeley Extension. It was in one of those classes that I first got interested in the cabtaxi problems. As the
Riemann hypothesis and other old problems started to fall to AI, I wanted to blend my skill sets and try some
fun maths work of my own. In December 2026 I put two AI systems on this problem and carried each one's work
over to the other.

Where I stand on credit: many of the proposals were mine. We expanded them into theorems, and researched and
built the tools, with AI. It is a streamlined way to work, and one I likely could not have done alone.

My part: the questions, the direction and the decisions. I picked the problem and set the bar, which was a new
idea and not an old search on more machines. I chose the row method over a plain search. I asked the question
that became the Row Theorem (it is quoted in the write-up). I pushed to study the output of finished searches
for structure. I had the search run twice, on Modal and on AWS, set up separately. When a faster program was
written for the next search, I had it tried on 9 and 10 first and then on the whole of 11. Before the search for 12
started I asked what had changed in the program since 11, and had the answer written into this package first.
And I decided to post everything, with what could still be wrong.

The AI systems' part: the proofs and the programs. Claude (Anthropic) derived the theorems, wrote the proofs,
the programs and the Lean files, and ran the computation. ChatGPT (OpenAI) refereed the proofs, found the exact
constant of the two-way bound, supplied the eleven-way case of the Cap Theorem, and wrote an independent engine
that was used as a blind test. On 28 December 2026 it also reviewed the rounding in the search programs
(`review/roundoff/`), and Claude checked that review with programs of its own.

## Check it yourself

Run each command from the top folder of the package.

| Time | What to run | What it shows |
| --- | --- | --- |
| 5 seconds | `python3 checks/check_claim.py` | 59 checks with plain arithmetic: the eleven ways, the 37 numbers with ten or more ways, the search limits, the plan, the ledger, the counts, the certificates, the second and third runs, the job list of the Cabtaxi(12) scan |
| 10 seconds | `python3 checks/check_claim12.py` | 46 checks of the 12 run with plain arithmetic: the twelve ways, the ledger of 352,584 jobs against the job list and the size of the table, the fingerprints from the scan through the count, both counts range by range, every way of the 13,734 numbers with nine or more ways, the 89 numbers with eleven or more, and the written-out lists (every line of the list of 168,743 primitive numbers with five or more ways, and its agreement with the list from the search for 11) |
| 1 second | `python3 candidates/check_candidates.py` | The 88 numbers with 13 to 100 ways: every way of every number, and the comparison with the published bounds |
| 10 seconds | `python3 taxicab/taxicab.py` | How far the lists are complete, the counts of Hollerbach and Butler, and that no listed number has seven ways in positive cubes |
| 4 minutes | `python3 candidates/find_candidates.py --verify` | Finds the 88 numbers again from the points of the 56 curves |
| 2 minutes | `python3 candidates/check_height_limit.py` | The height limit of that search: raising it from 140 to 150 adds 77,773 points, none of which counts |
| 1 to 2 minutes | `python3 checks/check_split_rows.py` | Needs gcc on x86-64 Linux. The 810 rows of the search for 12 that ran in parts: every lattice basis worked out again in whole numbers, and every row counted whole against the ledger. With `--quick`, half a minute |
| 3 minutes | `python3 checks/rerun_chunk.py --quick` | Builds the table of norms and reruns three chunks of the search. Each must match its line of the ledger |
| 1 minute more | `python3 checks/rerun_chunk.py --rs17 --quick` | The same three chunks with the changed program of the third run |
| 10 minutes | `(cd lean && lake exe cache get && lake build)` | Lean checks every theorem |
| Hours | `python3 checks/rerun_chunk.py IDX ...` | Rerun any of the 16,279 chunks you like |
| Days | Your own search | The real test. A plain search of all sums of two cubes up to the number, by any method, settles it |

## The eleven ways

| x | y |
| --- | --- |
| 842547006 | -842424030 |
| 732974292 | -732811788 |
| 84462453 | -69842421 |
| 74724756 | -53761740 |
| 64649508 | -20285916 |
| 64270332 | -15356628 |
| 63985950 | -4834494 |
| 63313364 | 20051188 |
| 60433506 | 34522110 |
| 57692397 | 41180307 |
| 55485234 | 44986158 |

## The twelve ways

| x | y |
| --- | --- |
| 16008393114 | -16006056570 |
| 13926511548 | -13923423972 |
| 7420826412 | -7409938644 |
| 1604786607 | -1327005999 |
| 1419770364 | -1021473060 |
| 1228340652 | -385432404 |
| 1221136308 | -291775932 |
| 1215733050 | -91855386 |
| 1202953916 | 380972572 |
| 1148236614 | 655920090 |
| 1096155543 | 782425833 |
| 1054219446 | 854737002 |

Eleven of them are 19 times the eleven ways above. The third, 7420826412 and -7409938644, is the new one.

## How the search works

Two ways of writing n as a sum of two cubes give four numbers whose cubes add to zero. Pair them up and the
two pair sums have a ratio A : B. Call that a row.

1. **The Cap Theorem** says which rows matter. Among any nine ways of a number n up to the claimed value, two
   lie on a row with A x (B - A) at most 6,162,136,409. So an eleven-way number has to show up on those
   rows, even after any two of its ways are set aside.
2. **The Row Theorem** solves one row completely. Every solution on a row comes from one formula with a few
   small parameters, so the program lists them instead of searching for them.
3. **The search** walks every row under the cap. For 11 it found 28,908,865,599 pairs of ways for
   27,340,183,057 numbers. For 12, with the cap 289,433,581,691, it found 933,042,863,095 pairs of ways for
   893,981,193,343 numbers.
4. **The count** takes every number that shows up often enough to matter and counts its ways exactly:
   744,978,927 numbers for 11 and 18,775,244,555 for 12. Up to the first claimed value one number has eleven
   ways, the value itself, and 36 have ten. Up to the second, one number has twelve ways, the value itself,
   and 88 have eleven.

Plain search has to look at about 5 x 10^15 sums of two cubes for the range of 11, and about 1.8 x 10^18 for
the range of 12. The rows are about 1.2 x 10^11 and 6.4 x 10^12.

## What may be new

- A proved cap, in terms of n itself, on the rows that two ways of n must lie on. For two ways the constant is
  exact: 27 (A d)^9 <= 4 n^4.
- The same cap for r ways, r up to 12, with certified constants, and its use to make a row search complete.
- A complete solution of one row for cubes of either sign.
- The finished search for 11: the value, the complete list of ten-way numbers below it, and a census of every
  number up to 1.7 x 10^22 with two or more ways.
- The finished search for 12: the value, and the complete list of the 88 eleven-way numbers below it.
- The records themselves: every pair of ways the two searches found, 962 billion of them, and from them a
  written-out list of every counted number with four or more ways: 402,032,775 numbers up to the twelve-way
  number, each with all its ways (`cabtaxi12/dataset/`). The 168,743 of them with five or more ways and no
  factor common to all their ways are in the package as one file.
  A further list has one line for every number the searches saw with two or more ways: 893,981,193,343 lines
  for the second search and 27,340,183,057 for the first, kept with the records and read back whole.
- Four observations from the second search, none of them proved (write-up, section 7): the 13,734 numbers with nine
  or more ways lie on 56 curves x^3 + y^3 = M z^3; each of them shows up already on rows with A d <= 7,320, where
  the proof needed 289,433,581,691; scaling on those curves gives back the known upper bounds for 13 to 17 ways;
  and the count of pairs of ways follows x^(1/3) times a polynomial of degree 4 in ln x from 10^6 to 10^26. That is
  the shape Manin's conjecture gives for the cubic surface x^3 + y^3 = z^3 + w^3 once cube multiples are counted,
  and the leading constant that Peyre's formula predicts, 2.8935 x 10^-5, agrees with the fitted one to 0.5%. So
  the two searches are a test of that conjecture on 300 billion points. Two conjectures are stated: one on small
  rows (new), one on the pair count (Manin and Peyre's, in this setting).
- Why those 56 curves: each is an elliptic curve on which the search saw at least three independent rational
  points (up to seven). The curve of both claimed values has at least five, with small generators. From the
  groups those points generate, with no search, the least numbers with ten, eleven and twelve ways come out as
  Cabtaxi(10) and the two claimed values (write-up, section 7; `cabtaxi12/insights/insights1.py`, section 10).
- The known values sit on the same curves: written as M z^3, Cabtaxi(6) to Cabtaxi(10) are all 152551 z^3, and
  the two claimed values are 1423214 z^3. The 168,743 listed primitive numbers with five or more ways lie on
  52,839 curves; 56 of them hold a number with nine or more ways, 7 with eleven or more
  (`cabtaxi12/insights/curves_census.py`).
- The test in its usual form. One pass over all 933,042,863,095 records of the search for 12 counts the points
  by largest coordinate: 22,007,346,882 primitive pairs up to 3.55 × 10^8. A count published by Peyre and
  Tschinkel, 12,137,664 points up to 100,000, is reproduced exactly. The fitted leading constant is 1.005 ± 0.010
  of the predicted one. The real density in the prediction is a closed form, 6.0442; the published numerical value
  is 6.1219, and the write-up says how the two were compared (section 7).
- What is proved about small rows, and what is not (write-up, section 7(b); `cabtaxi12/insights/lessons.py`): an
  exact criterion for what a search of the small rows alone can miss, and a lemma for numbers whose ways share
  a factor, checked on every pair of ways of the 168,743 numbers. The cap a number needs falls fast with its
  ways: at most 7,320 for nine ways, 392 for eleven, 36 for the twelve-way number, and 14 for the best known
  number with thirteen. A statement for every number is open; numbers with five, six and seven ways exist all
  of whose pairs lie on large rows.
- Lessons from the two searches (write-up): where the time went, how the work grows, and what would make the
  claims stronger or the next search smaller.
- How far a row search is complete for each number of ways (write-up, section 8), proved in Lean. From it:
  no number up to 8.09 x 10^26 has seven ways in positive cubes, so Taxicab(7) is above that, if the search
  for 12 is right. Boyer's page has 10^23. Sefika Ozturk's unfinished project aims at the exact value
  (write-up, section 9).
- Seven five-way taxicab numbers that are not on Butler's lists of known solutions (write-up, section 9).
- Numbers with 13 to 100 ways (write-up, section 10): smaller than the published bounds at 33, 34 and 45 to
  57 ways, and for 58 to 100 ways I found none published. Each is the least number with that many ways that
  can be made from 7,165 points on 56 curves, found exactly by minimum cuts and a branch and bound.
- All of the mathematics that the two claims use, in Lean 4, and with it the completeness by ways, the lemma
  on shared factors, the reduction for Taxicab(7) and the 88 upper bounds.

No specialist has compared these with the literature. The write-up lists the earlier work this builds on:
Wooley, Heath-Brown, Boyer, Moore, Hollerbach, Bernstein, Butler, and the concurrent public work of David
Curran and Sefika Ozturk.

## What is not verified

- **The search program.** Lean checks theorems, not C code. No person has reviewed `search/rs14.c`. That it visits
  everything the Row Theorem names rests on tests: plain search of small ranges and of seven windows, a blind
  test against an independent engine, published lists, and the known values Cabtaxi(8), (9) and (10). A third
  full run with the lattice step rewritten found the same records (`rerun/`). The rounding in the three search
  programs has an error analysis by ChatGPT (`review/roundoff/`), checked in part by Claude with its own
  programs (`checks/check_split_rows.py`). No person has read either, and they cover the rounding only.
- **The search for 12 ran once.** The program is `rs18.c`, made from the program of the third run for 11 by
  the changes listed below, and it is as unreviewed as the others. What stands behind the one run: every
  stored file read back against its fingerprint, the 810 largest rows computed twice with equal results, the
  count done by two programs and a third time in Python with SymPy's factoring, and the known values Cabtaxi(9), (10) and (11)
  coming out as the first numbers with nine, ten and eleven ways. A second full run has not been done.
- **An outside rerun.** All three full runs for 11, and the run for 12, are mine. The run on AWS uses the same program, so it tests the
  platform, the compiler and the split. The third run changes how the program builds its lattices and nothing
  else. Neither is a rerun by someone else with their own program.
- **The Lean statements.** Lean checks that the proofs prove the statements as written. Nobody else has yet
  compared those statements with the write-up. `lean/README.md` lists the few definitions to read.
- **The added results** (write-up, sections 8 to 10). No person has checked them. The bound for Taxicab(7) rests
  on the one run of the search for 12. The numbers with 13 to 100 ways are upper bounds, which Lean checks;
  that each is the least of its family rests on a program with a self-test and no reviewer. Su's bounds,
  Butler's lists and Boyer's bounds were checked against the sources themselves in a browser on 27 December
  2026, by the AI system and not by a person.
- **The literature.** The key papers were read as summaries, not in full.

## What is in this package

| Folder | What it holds |
| --- | --- |
| `writeup/` | The write-up: statements, proofs, the computation, every check, prior work |
| `lean/` | The Lean 4 project, the cap certificates, their generators and an independent checker |
| `search/` | The row search program, the table-of-norms program, the plan of 16,279 chunks |
| `count/` | The count programs, the window search and the census |
| `results/` | Run audits, the ledger with one line per chunk, the counts, the census, the 37 numbers, and the second full run on AWS (`results/aws/`) |
| `rerun/` | The third full run: the changed search program `rs17.c`, the scripts that make it from `rs14.c`, its totals and its ledger |
| `prep12/` | The preparation of the Cabtaxi(12) search: first measurements and checks, and in `prep12/scan/` the program, the job list, the driver and the pilot runs of the scan |
| `cabtaxi12/` | The Cabtaxi(12) run: the driver as run, the programs that check the stored files, the count programs, the programs that write the lists, a first analysis of the results (`cabtaxi12/insights/`), and in `cabtaxi12/results/` the ledger with one line per job, the totals, both counts range by range, the 13,734 numbers with nine or more ways and the certificate of the 89 with eleven or more |
| `candidates/` | The 88 numbers with 13 to 100 ways and every way, the program that finds them, the published bounds they are compared with, a checker, and a check of the height limit |
| `taxicab/` | Sums of two positive cubes: the script and report behind Taxicab(7) > 8.09 x 10^26, the 244 primitive numbers with five or more positive ways, every number below 10^23 with four or more, and Butler's lists as read |
| `checks/` | `check_claim.py`, `check_claim12.py`, `rerun_chunk.py` and `check_split_rows.py` |
| `review/` | ChatGPT's review of the rounding in the search programs, as delivered: report, scripts and logs (`review/roundoff/`) |
| `SHA256SUMS` | A checksum for every file |

The raw pair records are not here: 694 GB for 11 and 22.4 TB for 12. Any chunk or job of them can be made
again from the plan and compared with its line of the ledger. For now the records of both searches are kept
online; write to me for access. The 30 MB of per-job result lines of the AWS run are in a separate file,
`aws_run_jobs.tar.gz`.

## The search for 12

Cabtaxi(12) = 1796086752557922708257372544 = 19^3 x Cabtaxi(11) was the conjecture: Moore's 2008 upper bound.

The mathematics for the search was proved in Lean first, with its cap of 289,433,581,691. The table of rows
is 54 times the size of the one for 11.

Getting ready took three changes to the search program. Each was tested before it was used:

1. Arithmetic that is safe for the larger numbers. It gives the same records in the same order.
2. A faster way to build the lattices of a row. The whole searches for 9, 10 and 11 were run again with it and
   found the same records, and the facts it rests on are proved in Lean (`lean/CabLean/Prune.lean`).
3. A way to run one heavy row in parts. Rows run whole and in parts gave the same records.

No theorem changed. The table for 12 is cut into 352,584 jobs that tile it exactly, which three separate pieces
of code confirm. Three pilot runs on Modal sized the jobs, and each one showed a flaw that was fixed before
the next run. All of that is in `prep12/scan/`.

The scan ran on Modal from 25 December 2026, 17:14 UTC, to 27 December, 02:38 UTC, on up to 3,000 processors.

| | |
| --- | --- |
| Jobs | 352,584, all finished |
| Rows of the table walked | 6,354,356,065,503, the whole table, job by job |
| Pair records | 933,042,863,095 (22.4 TB) |
| Numbers with two or more ways seen | 893,981,193,343 |
| Numbers counted exactly | 18,775,244,555 |
| With nine, ten, eleven, twelve ways | 12,452, then 1,193, then 88, then 1 |
| Processor-hours of the scan | 91,881 |

The one number with twelve ways is the claimed value. The list with eleven or more ways is complete up to the
value. The lists with nine and ten ways are complete up to 1.27 x 10^27 and 1.51 x 10^27 (write-up, section 8)
and hold what the search saw beyond.

The count was rehearsed first on the stored records of the search for 11 and gave the published count of 11
in every figure. `cabtaxi12/README.md` tells the run step by step, with what went wrong on the way.

## Cite, license, contact

- Cite as: Ben Diebold, with Claude (Anthropic) and ChatGPT (OpenAI), "Cabtaxi(11) and Cabtaxi(12):
  a row search with a machine-checked cap", December 2026. DOI: 10.5281/zenodo.25707426.
- License: code under the MIT License, text and data under CC BY 4.0. See `LICENSE`.
- Archive: https://doi.org/10.5281/zenodo.25707426
- Repository: https://github.com/bendiebold/cabtaxi-11-12
- Project page: https://bendiebold.com/cabtaxi/
- Contact: https://bendiebold.com
