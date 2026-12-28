# Checks of what the Cabtaxi(12) scan stored

Status of this folder: the check programs and what they found. The scan ended on 27 December 2026 at 02:38
UTC; the last pass of these checks ran right after it, before the count started (`../results/verify_verdict.json`).

## 1. Why these checks exist

The scan ran on about 3,000 rented containers that can be stopped at any moment, and it wrote to shared
storage (a Modal volume). During the run this was found:

**A file's name and size can be visible on the volume before its data is saved.** A reader then sees a file
of the right length filled with zero bytes. Normally the data follows within seconds. But if the writing
container is stopped in between, the zeros stay.

For the scan this matters in one way. A job writes its records, then a small status file, and a restarted job
skips work whose status file exists. A status file of zeros would make a restarted job skip work that was
never finished.

Two such cases stayed and were found:

| Case | What was there | What was done |
| --- | --- | --- |
| Part 22 of split row 2758 | status file of zero bytes | status deleted, part run again on a container that is not stopped |
| Whole job 10960 | status file of 990 zero bytes beside a record file | status deleted, job run again the same way |

The cause given above is a reading of the storage provider's documentation (changes are saved in the
background every few seconds). It was not confirmed with the provider.

The scan program was not changed during the run. The guarantee comes from checking everything that was
stored, against numbers taken before it was stored or by computing it a second time.

## 2. The checks

| Check | What it does | Program |
| --- | --- | --- |
| Status sweep | Reads every status file. One that does not parse is flagged; one that is still unreadable after ten minutes is deleted and its job run again. Repeated at every check during the run | `cab12q.py`, `bad_status` |
| Whole jobs | For every whole job: the status parses and names the job of the plan, and the stored record file has the size and the fingerprint written in the status. The fingerprint in the status was taken from the container's own disk before the file was stored | `cab12v.py`, `audit` |
| Parts of split rows | Every part of every split row is computed a second time. The second run's counters must equal the stored status, and its record fingerprint must equal the fingerprint of the stored part | `cab12v.py`, `check_part`, with `fpipe.c` |
| Merged rows | Every merged row: each stored part is read (strictly increasing, no zero record, count as its status) and merged again without writing. The count and fingerprint must equal the row's status, and the stored merged files must have that fingerprint and size | `cab12v.py`, `check_row`, with `rmergev.c` |
| Verdict | Adds everything up | `cab12v.py`, `verdict` |

The 810 largest rows of the table were split into 5,598 parts. So for those rows the scan was computed
twice, and the two runs agree part by part.

The count that follows repeats the fingerprint check of every record file it reads (`../count/README.md`,
section 2).

## 3. What the checks found

| Check | Result |
| --- | --- |
| Parts of split rows | 5,598 of 5,598 computed again: all counters equal, all 5,598 fingerprints equal |
| Merged rows | 810 of 810: the stored parts merged again give the stored merged files |
| Whole jobs | 351,774 of 351,774: the stored file has the size and the fingerprint written in the status. None bad, none cut short |
| Status files unreadable for more than ten minutes | 2 in the whole run, the two cases above. The last sweep, after the last job, read all 358,182 status files (351,774 whole jobs, 5,598 parts, 810 merged rows): none unreadable |

## 4. What these checks do not show

They show that what is stored is what the scan program produced, and that a second run of the largest rows
gives the same records. They do not show that the scan program is right. For that see the tests of the
program in `prep12/scan/` and the three full runs of the Cabtaxi(11) search. The whole jobs of the 12 scan
were computed once.

## 5. Who wrote this

The programs and this text were written by an AI system (Claude, by Anthropic) under Ben Diebold's
direction. No mathematician has reviewed them.
