# Sharp Fourier norm bounds above two<br>and the transition at four

**Kamran Ansari** · Research manuscript · December 2026

[**Read the paper**](paper/fourier-norm-bounds.pdf) · [LaTeX source](paper/main.tex) · [Lean proof](lean/README.md) · [Verification log](lean/replay.txt)

**How big a spike can an average hide?** A signal made of $n$ waves can look small on average even when all the waves line up at one instant. The question is how large that peak can be if we know only the number of waves and the average size of the signal.

**The original growth law survives beyond two, but only for exponents below four.** At four, combining several peak widths gives a logarithmic gain. The paper proves that no choice of frequencies can improve on this growth rate.

## What was open

The root mean square measures a signal by squaring its magnitude, averaging and taking the square root. To compute $\|f\|_q$, average $|f|^q$ over $[0,1]$ and raise the result to the power $1/q$. Larger exponents give more weight to tall peaks.

For $0<q\le 2$, Tamás Erdélyi’s results give a sharp peak scale of $n^{2/q}$ when $\|f\|_q=1$. Extending that rule past four would predict peaks smaller than examples he already knew. **Where does the rule break, and what replaces it?** He raised the problem in [Remark 2.8 of his 2016 preprint](https://arxiv.org/pdf/1602.02315#page=7).

> The question of the best way to extend Theorems 2.4 and 2.5 to $q > 2$ remains open.
>
> — Tamás Erdélyi, [*Inequalities for exponential sums*, Remark 2.1, p. 439 (2017)](https://doi.org/10.1070/SM8670)

Those two theorems correspond to two questions about the same signal.

1. **Peak height.** If the $L^q$ norm is one, how fast can the largest possible peak grow as we add waves?
2. **Other averages.** What if we measure the result with a higher, finite exponent $p$ instead of taking the peak?

At $q=4$, set the average of $|f(t)|^4$ on the unit interval to one. Here is the gap the original paper left.

| At four | What the estimate says |
| --- | --- |
| Erdélyi’s examples, Theorem 2.7 and Remark 2.1 | Some signals reach at least a constant times $\sqrt n$. |
| Erdélyi’s upper bound, Theorem 2.9 | Every signal stays below a constant times $n^{3/4}$. |
| **This paper, Theorem 1.1** | **The sharp scale is $\sqrt n\,(\log(2n))^{1/4}$.** Some signals reach this scale, and all obey a matching upper bound. |

The first two estimates differ by a factor of $n^{1/4}$ in their dependence on $n$. The new upper and lower bounds differ only by a constant independent of $n$.

## Why the answer matters

**A bound for ordinary harmonics can fail by an arbitrarily large factor.** If every wave completes a whole number of cycles on $[0,1]$, orthogonality gives

$$
\|f\|_\infty \le \sqrt n\,\|f\|_2 \le \sqrt n\,\|f\|_4.
$$

With unrestricted real frequencies, no fixed multiple of $\sqrt n$ works for every $n$ when $\|f\|_4=1$. The extra factor grows slowly, but it grows without bound. The theorem quantifies precisely what is lost when the frequencies need not lie on the harmonic grid.

**The same result gives a limit on concentration.** Fix the peak height at one instead. How small can the average fourth power be? A peak of width $1/n^2$ suggests a fourth moment of order $1/n^2$. So does a signal that usually has magnitude $1/\sqrt n$, since raising that magnitude to the fourth power gives $1/n^2$. Combining many widths in one signal beats both predictions. The smallest possible fourth moment, understood as an infimum, has order

$$
\inf_{\|f\|_\infty=1}\int_0^1 |f(t)|^4\,dt
\asymp \frac{1}{n^2\log(2n)}.
$$

That is a full logarithmic gain in concentration. The theorem gives the worst-case growth rate over sums of at most $n$ waves. It does not specify the exact leading constants or predict the behavior of a typical signal.

## Two waves you can check by hand

Both signals below reach height one. The curves show the fourth power of each signal’s magnitude. The shaded area is the quantity we want to make small.

![Fourth powers of two signals with peak one. The area is 0.375 for the first pair and about 0.227 for the second.](assets/two-waves.svg)

For the second signal, squaring once gives $1-\sin(\pi t)$. Squaring again and integrating from zero to one gives $3/2-4/\pi$. Its peak divided by its $L^4$ norm is about **1.449**, already greater than $\sqrt 2$.

This example shows the effect for two waves. Proving that the gap grows without bound requires a construction for arbitrarily large $n$. [Try the exact eight-wave calculation](examples/README.md) to explore how different choices of harmonics affect the fourth moment.

## The full answer

Let $f$ be any nonzero sum of at most $n$ complex exponentials on $[0,1]$. The amplitudes are complex and the frequencies are real. There is no minimum spacing between frequencies.

$$
f(t)=\sum_{j=1}^n a_j e^{i\lambda_j t},
\qquad
\|f\|_q=\left(\int_0^1 |f(t)|^q\,dt\right)^{1/q}.
$$

Write $B_q(n)$ for the growth scale of the largest possible peak when $\|f\|_q=1$.

| Input exponent | Peak scale $B_q(n)$ | What produces it |
| --- | --- | --- |
| $2<q<4$ | $n^{2/q}$ | Closely spaced frequencies create a narrow peak near an endpoint. |
| $q=4$ | $\sqrt n\,(\log(2n))^{1/4}$ | Peaks of several widths reinforce one another at the same point. |
| $q>4$ | $\sqrt n$ | The waves align near zero and largely cancel elsewhere. |

Measuring only the height at zero gives the same orders. For every fixed pair $2<q<p\leq\infty$, the answer to the second question is

$$
\sup_{f\ne0}\frac{\|f\|_p}{\|f\|_q}\asymp_{q,p}B_q(n)^{1-q/p}.
$$

For example, going from $L^4$ to $L^8$ gives a factor of order $n^{1/4}(\log(2n))^{1/8}$. The symbol $\asymp_{q,p}$ allows constant factors depending on the two exponents, uniformly over all amplitudes, frequencies and positive integers $n$.

## Why four is special

**Constructing the peak.** One wide peak and one narrow peak can reinforce each other at zero while overlapping very little elsewhere. Section 2 combines about $\log n$ different widths in one sum and controls the fourth moment of the result.

![Three endpoint polynomials from Section 2. Each starts at height one. As m increases from 2 to 4 to 8 the main peak gets narrower.](assets/peak-widths.svg)

**Proving the limit.** Sections 3–5 use a polynomial with prescribed zeros to express the first sample in terms of the others. A second polynomial controls the more distant samples. At four, the key weight enters the estimate squared. Its integral is

$$
\int_0^1 \frac{dt}{(n^{-1}+\sqrt{t})^2}
=2\left(\log(n+1)-\frac{n}{n+1}\right).
$$

One square root turns this integral into a norm. A second converts squared height to height. Together they explain the fourth root of the logarithm.

**Relation to other work.** [Bourgain’s selection theorem](https://doi.org/10.1007/BF02392838) gives the lower bound above four. Section 3.3 explains how [McBee’s Lemma 2.1](https://hexagonmath.org/2612.01750v1) yields both noncritical upper powers. At four that argument gives a logarithm raised to $3/4$. Controlling the scales together brings the exponent down to $1/4$, and the construction proves it cannot be reduced further. Section 4 adapts McBee’s localization argument, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Verification and scope

The [independently stated theorem](lean/tests/Statement.lean) defines the waves, norm ratios and growth rates in the paper’s notation. The Lean 4.19.0 kernel replayed 576 theorems and their dependencies. Both statement checks passed. [Reproduce the verification](lean/README.md) or [inspect the log](lean/replay.txt).

The formal proof covers the growth rates in Theorem 1.1. It does not establish historical priority or validate every sentence in the manuscript. OpenAI ChatGPT and Codex were used extensively in the mathematical development, formalization, literature search and writing.
