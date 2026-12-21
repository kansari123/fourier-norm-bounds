# The Fourier norm theorem in Lean

Start with [the statement in the paper’s notation](tests/Statement.lean). It defines the exponential sum, the norms, the three growth rates and the two-sided comparison without using the project’s definitions. The proof of `ExternalCheck.answer` applies [`Erdelyi.sharp_orders`](Erdelyi.lean) directly. The second test specializes the endpoint estimate to $q=4$.

For each fixed $2<q<p\leq\infty$, the theorem bounds the supremum of the norm ratios from both sides by positive constant multiples of the stated growth rate for **every** positive integer $n$. It includes the variant with $|f(0)|$ in the numerator. The frequencies are strictly increasing real numbers. The coefficients are complex and may vanish. Every ratio has a positive denominator.

The formalization uses $s,p,r$ for the paper’s $n,q,p$. It treats the maximum over the closed interval separately from the finite output exponents.

## Reproduce the check

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. The project specifies Lean 4.19.0 and Mathlib v4.19.0. Run these commands from this directory.

```sh
lake update
lake exe cache get
lake env python3 check.py
```

The first two commands download the dependencies. The last command compiles all local sources into an empty temporary directory and runs the checks. On a machine with limited memory use `JOBS=1 lake env python3 check.py`. Python uses only its standard library.

A successful run ends with the following line.

```text
PASS. Kernel replay, named axiom reports and both statement checks succeeded.
```

[The recorded run](replay.txt) used Lean 4.19.0 with locally installed Mathlib v4.19.0 dependencies. All 76 proof modules and the import-only module compiled without warnings. The replay covered 576 theorem declarations and their dependencies, totaling 665 local declarations. These counts include auxiliary results generated during elaboration.

## How to read the proof

| Mathematical step | Entry point |
|---|---|
| Form a polynomial with the specified zeros by projection and spectral factorization | [`Circ.firstPoly`](FirstPoly.lean) |
| Locate the arcs where the logarithm can be large | [`Circ.arc_pack`](ArcPack.lean) |
| Construct a second polynomial by Fejér averaging and control the loss from averaging twice | [`Circ.fejer_outer`](Fejer.lean) and [`Circ.two_kernel`](Jensen.lean) |
| Control the weighted coefficient sum | [`Circ.annihilator`](Universal.lean) |
| Prove the polynomial estimate required by the conditional reduction in [EClaims.lean](EClaims.lean) and deduce the integral inequality | [`Weighted.uniform_certificate` and `Weighted.weighted_fourier`](ErdelyiUpper.lean) |
| Construct matching examples for each regime and convert frequency lists to increasing order | [`EMulti.lower_peak` and `EMulti.lower_pairs`](EMultiUnified.lean), [`Weighted.ordered`](Ordered.lean) |
| Take the suprema and combine the bounds | [`Erdelyi.sharp_orders`](Erdelyi.lean) |

## Scope of the check

[The checker](check.py) verifies that the modules listed in [modules.txt](modules.txt) are exactly the local imports reachable from the main theorem’s module. It checks axiom reports for [21 named results](targets.txt) and both statement tests. The accepted axioms are `propext`, `Classical.choice` and `Quot.sound`.

[The replay program](ReplayProject.lean) starts from a fresh environment containing the imported Mathlib dependencies. It submits each project theorem and its local dependencies to Lean’s kernel and rejects local axioms, unsafe declarations and partial declarations in that dependency closure. This uses the same Lean kernel a second time. Lean and the external libraries remain trusted.

The checks concern the formal statements. They do not establish priority, validate every sentence of the paper or determine the best leading constants. The proof allows the comparison constants to depend on the fixed exponents.

## Sources

Tamás Erdélyi asks the question in [*Inequalities for exponential sums*, Remark 2.8 of the preprint](https://arxiv.org/abs/1602.02315), corresponding to [Remark 2.1 of the journal article](https://doi.org/10.1070/SM8670).

The localization argument adapts Lemma 2.1 of Jon McBee’s [*Sharp leverage bounds for sparse Fourier sums*](https://hexagonmath.org/2612.01750v1), available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The formalization uses a radial perturbation and a finite covering, then constructs the second polynomial and estimates the weighted coefficient sum. OpenAI Codex assisted in development and checking.
