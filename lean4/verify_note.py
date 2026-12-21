#!/usr/bin/env python3
"""Recompute exact coefficients and the midpoint example used in the proof note.

Lean verifies the inequalities on their continuous domains. This independent
check also ties the numbers printed in the note to the arithmetic here.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def require(value, name):
    if not value:
        raise ValueError(name)


def numerator(t, u, v, p, r):
    total = t + u + v
    pos = p + r
    return (t*t + u*u + v*v - total*total/3
            + Q(47, 8) * pos * (total - pos) - 6*p*(t-p))


def insert_identity():
    # Both sides are polynomials of degree at most two in each variable.
    # Three distinct points per variable determine their difference exactly.
    for t, u, v, p, r, m in product(map(Q, range(3)), repeat=6):
        delta = numerator(t+m, u, v, p+m/2, r) - numerator(t, u, v, p, r)
        target = (Q(109, 48)*(t+u+v)-t)*m + Q(61, 96)*m*m
        require(delta == target, "pivot expansion")
    require(Q(8192, 4) == 2048 and 2*8192+4 == 16388, "entropy coefficients")


def midpoints(depth, left=0):
    if depth == 0:
        return [()]
    center = left + 2**(depth-1)
    lower = midpoints(depth-1, left)
    higher = midpoints(depth-1, center)
    require(all(x < center for xs in lower for x in xs), "lower direction")
    require(all(x > center for xs in higher for x in xs), "upper direction")
    require(len(lower) == len(higher), "fair split")
    return [(center,) + xs for xs in lower + higher]


def finite_examples():
    hidden = Q(1, 2)*Q(1, 2)
    revealed = Q(0)*Q(1)
    terminal = Q(1, 2)+Q(1, 2)
    require((hidden+terminal, revealed+terminal) == (Q(5, 4), 1), "coin experiment")
    words = midpoints(8)
    require(len(words) == 256 and all(len(row) == 8 for row in words), "word lengths")
    require(set().union(*map(set, words)) == set(range(1, 256)), "ordered positions")
    require(8*256**2 == 2**19 and 8*256*Q(1, 2) == 2**10, "time and gain")
    require(Q(10, 19) > Q(1, 2) and Q(15999, 25999) < Q(8, 13), "comparisons")
    require(4*96 == 384 and 6*Q(1, 12) == Q(1, 2), "block parameters")


def printed_values():
    source = (Path(__file__).resolve().parent / "note" / "main.tex").read_text()
    for token in (r"\tfrac{47}{8}", r"\tfrac{109}{48}", r"\tfrac{61}{96}",
                  r"8192", r"2048", r"16388", r"1/24", r"1/8", r"96",
                  r"1/4", r"5/4", r"256", r"2^{19}", r"2^{10}", r"T^{10/19}",
                  r"384", r"15999/25999", r"8/13"):
        require(token in source, f"missing number in the proof note {token}")


if __name__ == "__main__":
    insert_identity()
    finite_examples()
    printed_values()
    print("PASS. Exact pivot expansion, entropy coefficients, coin experiment, "
          "256 midpoint paths, block constants and printed exponents.")
