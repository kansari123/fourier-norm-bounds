# Sharp Fourier norm bounds above two and the transition at four

Kamran Ansari · December 2026  
[Paper (PDF)](paper/fourier-norm-bounds.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Erdelyi.lean#L83) · [Worked examples](examples/README.md)

Add up $n$ waves and measure the average size of their sum over one second. How large can the sum get at a single instant?

If the root mean square is one, the largest possible peak grows in proportion to $n$. [In 2016, Tamás Erdélyi asked](https://arxiv.org/pdf/1602.02315#page=7) what happens if we use higher powers, which give more weight to the peaks.

I proved matching upper and lower bounds for every fixed power above two. For powers $2<q<4$, the peak still grows like $n^{2/q}$ when the average of the $q$th power is fixed. At four this formula underestimates the peak.

<a name="what-was-open"></a>

## The fourth power

Call the sum $f$ and fix the average of $|f|^4$ at one. [Erdélyi’s examples](https://doi.org/10.1070/SM8670) reached peaks of order $\sqrt n$. His upper bound allowed $n^{3/4}$.

The sharp growth rate, up to constant factors, is

$$
\sqrt n\,(\log(2n))^{1/4}.
$$

To reach this scale, I lined up [peaks of different widths](assets/peak-widths.svg) at time zero. Their heights add up there, but the narrow peaks quickly fall away, limiting how much they overlap. I then proved that no choice of frequencies or amplitudes can improve the growth rate.

<a name="why-the-answer-matters"></a>

If each wave completes a whole number of cycles in that second, the peak can never exceed $\sqrt n$. With arbitrary frequencies, it can exceed **any fixed multiple** of $\sqrt n$ as $n$ grows. [Even two waves show the difference](examples/two-waves.md).

## Theorem 1.1

Let $f$ be a sum of at most $n$ complex exponentials on $[0,1]$ with arbitrary real frequencies. Write $\|f\|_q$ for the $q$th root of the average of $|f|^q$. When $\|f\|_q=1$, the largest possible peak has order $B_q(n)$.

| Exponent | $B_q(n)$ |
| --- | --- |
| $2<q<4$ | $n^{2/q}$ |
| $q=4$ | $\sqrt n\,(\log(2n))^{1/4}$ |
| $q>4$ | $\sqrt n$ |

The same rates hold for the largest possible $|f(0)|$. Erdélyi also asked how to bound one average by another. For every fixed $2<q<p<\infty$,

$$
\sup_{f\ne 0}\frac{\|f\|_p}{\|f\|_q}\asymp_{q,p} B_q(n)^{1-q/p}.
$$

The constants may depend on the exponents. The theorem leaves the exact leading constants open.

## Reading the proof

[Section 2](paper/main.tex#L147) constructs the examples. [Sections 3–5](paper/main.tex#L271) prove the upper bounds. [Section 1.1](paper/main.tex#L103) explains which estimates follow from Bourgain and McBee. Section 4 adapts [McBee’s localization argument](https://hexagonmath.org/2612.01750v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The [Lean statement](lean/tests/Statement.lean#L26) uses the paper’s notation. See the [verification instructions](lean/README.md) and [recorded run](lean/replay.txt).

I used ChatGPT and Codex extensively to develop the proofs, write and check the Lean formalization, review the literature and draft the paper.
