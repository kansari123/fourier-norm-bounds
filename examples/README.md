# Fourth moments of exponential sums

[Two waves](two-waves.md) show why the frequencies matter. The calculation below uses eight waves and can be checked with Python.

## Eight waves, two different fourth moments

Take eight waves of equal strength. At time zero they all line up. Divide their sum by eight so its peak is one. How much of that peak survives across the interval?

The fourth moment gives extra weight to large values. The second choice of frequencies cuts that moment by about 65% while keeping the same peak.

| Harmonic indices | Fourth moment | Peak divided by the L⁴ norm |
| --- | ---: | ---: |
| 0, 1, 2, 3, 4, 5, 6, 7 | 43/512 | 1.8576 |
| 1, 2, 4, 8, 16, 32, 64, 128 | 15/512 | 2.4171 |

The fractions are exact. The last column gives their reciprocal fourth roots, rounded to four decimals.

## Why a pair count works

For a set of $n$ distinct integers $K$, write

$$
f(t)=\frac{1}{n}\sum_{k\in K}e^{2\pi i k t}.
$$

Squaring the sum adds pairs of indices. For example, $1+4$ and $2+3$ both give the harmonic 5. Let $r(s)$ count **ordered** pairs in $K$ whose sum is $s$. Different integer harmonics are orthogonal on $[0,1]$, so

$$
\int_0^1 |f(t)|^4\,dt
=\int_0^1 |f(t)^2|^2\,dt
=\frac{1}{n^4}\sum_s r(s)^2.
$$

For consecutive integers the counts rise from 1 to $n$ and fall back to 1. Their squares sum to $(2n^3+n)/3$. With powers of two, each unordered pair has its own sum by binary expansion. The $n$ equal pairs each contribute 1, and every pair of different indices contributes 4 across its two orderings. The total is $2n^2-n$.

## Why the paper allows arbitrary real frequencies

For integer harmonics with **any** complex coefficients, orthogonality and Cauchy–Schwarz give

$$
\|f\|_\infty \le \sqrt{n}\,\|f\|_2 \le \sqrt{n}\,\|f\|_4.
$$

Thus even the best choice of integer harmonics on this interval cannot realize the unbounded logarithmic gain in the [main theorem](../README.md). That gain comes from using the wider class of real frequencies. The paper combines peaks of different widths in one sum.

## Reproduce the calculation

Run these commands from the repository root with Python 3.10 or later. Both scripts use only the standard library.

```sh
python3 examples/fourth_moment.py
python3 examples/test_fourth_moment.py
```

The tests compare the pair counts with the two formulas for $1\le n\le64$ and with a direct count of matching quadruples on small examples.
