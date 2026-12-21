# Sharp Fourier norm bounds above two<br>and the transition at four

**Kamran Ansari** · Research manuscript · December 2026

[Read the paper](paper/fourier-norm-bounds.pdf) · [LaTeX source](paper/main.tex) · [Lean proof](lean/README.md) · [Verification log](lean/replay.txt)

## How tall can a sum of waves get?

Imagine adding $n$ waves together. They can line up at one instant and cancel almost everywhere else. How high can that one peak rise if we fix the average size of the sum?

The answer depends on how we measure size. The $L^q$ norm raises the magnitude to the power $q$, averages it over the unit interval, then raises that average to the power $1/q$. Larger exponents give more weight to tall peaks.

**At four, the answer changes.** Two familiar ways of building a peak both give a scale of $\sqrt n$. Combining peaks of several widths in a single sum gives an extra factor of $(\log(2n))^{1/4}$. The proof shows that no construction can improve that growth rate.

## Two waves you can check by hand

Each signal is a sum of two complex exponentials and reaches height one. The curves show the fourth power of each signal’s magnitude. The shaded area is the fourth moment, so a smaller area means a larger peak relative to the $L^4$ norm.

![Fourth powers of two signals with peak one. The area is 0.375 for the first pair and about 0.227 for the second.](assets/two-waves.svg)

For the second signal, squaring once gives $1-\sin(\pi t)$. Squaring again and integrating from zero to one gives $3/2-4/\pi$. Its peak divided by its $L^4$ norm is about **1.449**, already above $\sqrt{2}$.

This small example illustrates concentration. The growing logarithmic factor requires an argument for arbitrarily large $n$. [Try an exact eight-wave calculation](examples/README.md) to see why integer harmonics alone cannot produce that factor.

## The theorem

Take any nonzero sum of at most $n$ waves with complex amplitudes and arbitrary real frequencies on $[0,1]$. The frequencies can be as close together as we like.

$$
f(t)=\sum_{j=1}^{n} a_j e^{i\lambda_j t}.
$$

Normalize $\|f\|_q=1$. The largest possible peak, understood as a supremum, has the following order of growth.

| Input exponent | Peak scale $B_q(n)$ |
| --- | --- |
| $2<q<4$ | $n^{2/q}$ |
| $q=4$ | $\sqrt{n}\,(\log(2n))^{1/4}$ |
| $q>4$ | $\sqrt{n}$ |

The same orders hold if we measure the height at zero. For every fixed pair $2<q<p\leq\infty$ the full result is

$$
\sup_{f\ne 0}\frac{\|f\|_p}{\|f\|_q}\asymp_{q,p}B_q(n)^{1-q/p}.
$$

The two sides agree up to positive factors that may depend on $q$ and $p$. The theorem does not give their best numerical values.

## How the proof works

1. **Build the peak.** Combine narrow and wide peaks so that they add at zero. Their squared amplitude profiles overlap less as their widths move farther apart. Section 2 explains why the fourth moment stays small.
2. **Bound every possible peak.** A polynomial with prescribed zeros expresses the first sample as a weighted sum of the others. A second polynomial controls the distant samples. Sections 3–5 show why the resulting bound matches the construction.

## What was checked

[The formal statement](lean/tests/Statement.lean) spells out the functions, norm ratios and growth rates. The Lean 4.19.0 kernel replayed 576 theorems and their dependencies. Both statement tests passed. [Reproduce the verification](lean/README.md).

The formal proof covers the growth rates in Theorem 1.1. Its scope excludes historical priority and the wording of the paper. OpenAI ChatGPT and Codex were used extensively in the mathematical development, formalization, literature search and writing.

## The original question

Tamás Erdélyi posed the question in [Remark 2.8 of the 2016 preprint](https://arxiv.org/pdf/1602.02315#page=7), published as [Remark 2.1, page 439](https://doi.org/10.1070/SM8670). The paper credits [Jean Bourgain’s selection theorem](https://doi.org/10.1007/BF02392838) and adapts the localization in [Jon McBee’s Lemma 2.1](https://hexagonmath.org/2612.01750v1), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
