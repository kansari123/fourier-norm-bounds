# Two waves can beat the whole-cycle bound

If each of two waves completes a whole number of cycles on $[0,1]$, the peak of their sum is at most $\sqrt 2$ times its $L^4$ norm. The [orthogonality argument](README.md#why-the-paper-allows-arbitrary-real-frequencies) works for any number of waves.

Here is what changes when we allow fractional cycles. Both signals below peak at one in absolute value. Shading shows the area under the fourth power of each signal.

![The area is 3/8 for cos(πt) and about 0.227 for cos(πt/2) minus sin(πt/2).](../assets/two-waves.svg)

The second signal uses two complex exponentials with frequencies $\pi/2$ and $-\pi/2$.

$$
f(t)=\cos(\pi t/2)-\sin(\pi t/2)
=\frac{1+i}{2}e^{i\pi t/2}+\frac{1-i}{2}e^{-i\pi t/2}.
$$

Square once to get $|f(t)|^2=1-\sin(\pi t)$. This quantity stays between zero and one on the interval and equals one at both endpoints. Squaring again and integrating gives

$$
\int_0^1 |f(t)|^4\,dt
= \int_0^1 (1-2\sin(\pi t)+\sin^2(\pi t))\,dt
=\frac32-\frac4\pi \approx 0.22676.
$$

The peak divided by the fourth root of this area is about $1.449$, already greater than $\sqrt 2\approx1.414$.

This example beats the bound for two waves. [Theorem 1.1](../README.md#theorem-11) determines how much the ratio can exceed the whole-cycle bound as the number of waves grows.
