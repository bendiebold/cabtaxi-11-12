# The counts

| File | What it does |
| --- | --- |
| `ways2.c` | First count. For each candidate n it factors n and tests every divisor s: s is the sum of a way when (4n/s - s^2)/3 is a square |
| `cabv.py` | Second count, separate code in Python: regroups all records, recomputes cover numbers, recounts ways |
| `cabw.py`, `waysc.c` | Third pass over the candidates: a second factoring program in C recounts the ways of all 744,978,927 |
| `win.c`, part of `cabc.py` | Plain search of a window of numbers, used to check that the row search missed nothing there |
| `cabc.py` | The census: every number in the records, by size and number of ways, and the test that below X0 each number has all pairs of its ways |

The candidates are the numbers whose records have cover number at least 2. By the Cap Theorem every number up to
the claimed value with ten or more ways is a candidate. Results are in `results/m11/`.
