"""Exact fourth moments of two sums of n harmonics, each with peak one."""

from collections import Counter
from fractions import Fraction


def fourth_moment(harmonics):
    """Integrate |sum_k exp(2 pi i k t) / n|^4 over [0, 1] for integer k."""
    # The Fourier coefficients of the square count ordered pairs, divided by n².
    counts = Counter(a + b for a in harmonics for b in harmonics)
    return Fraction(sum(count**2 for count in counts.values()), len(harmonics)**4)


def compare(n):
    consecutive = fourth_moment(range(n))
    powers = fourth_moment([2**j for j in range(n)])
    return consecutive, powers


if __name__ == "__main__":
    print(" n     consecutive     powers of two")
    for n in (2, 4, 8, 16, 32):
        consecutive, powers = compare(n)
        print(f"{n:2} {str(consecutive):>15} {str(powers):>17}")
