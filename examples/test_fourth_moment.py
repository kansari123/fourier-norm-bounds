"""Check the pair count against closed forms and direct integration by expansion."""

import unittest
from fractions import Fraction
from itertools import product

from fourth_moment import compare, fourth_moment


class FourthMomentTests(unittest.TestCase):
    def test_eight(self):
        self.assertEqual(compare(8), (Fraction(43, 512), Fraction(15, 512)))

    def test_formulas(self):
        for n in range(1, 65):
            with self.subTest(n=n):
                self.assertEqual(compare(n), (
                    Fraction(2*n**3 + n, 3*n**4),
                    Fraction(2*n**2 - n, n**4),
                ))

    def test_direct_expansion(self):
        for ks in ([0], [-3, 0, 1, 2, 5], range(8), [2**j for j in range(8)]):
            matches = sum(a + b == c + d for a, b, c, d in product(ks, repeat=4))
            self.assertEqual(fourth_moment(ks), Fraction(matches, len(ks)**4))


if __name__ == "__main__":
    unittest.main()
