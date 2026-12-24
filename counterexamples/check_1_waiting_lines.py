"""Waiting lines: the 'worst case' of a 2011 conjecture is not the worst.   Run: python check_1_waiting_lines.py
Two servers, customers arrive at random. Exact fractions, no packages needed."""
from fractions import Fraction as F

claimed = {0: F(1, 20), 3: F(1, 2), 5: F(9, 20)}      # the conjecture says: nothing with these averages waits longer
other   = {1: F(3, 20), 4: F(3, 4), 6: F(1, 10)}      # our example

def moment(S, n): return sum(p * F(x) ** n for x, p in S.items())

def J(S, i):
    """integral over x >= 0 of (average of max(service time - x, 0)) to the power i"""
    total, cuts = F(0), sorted({0, *S})
    for a, b in zip(cuts, cuts[1:]):                   # between two cuts the function is a straight line c - s*x
        s = sum(p for v, p in S.items() if v >= b)
        c = sum(p * v for v, p in S.items() if v >= b)
        total += ((c - s * a) ** (i + 1) - (c - s * b) ** (i + 1)) / (s * (i + 1))
    return total

print("first four moments, claimed worst case:", *[moment(claimed, n) for n in range(1, 5)])
print("first four moments, our example       :", *[moment(other, n) for n in range(1, 5)])
assert all(moment(claimed, n) == moment(other, n) for n in range(5))

# Theorem A of ../queue-moments/README.md, for 2 servers and arrival rate L:
#   L^2 J2/2 - L^3 J3/3  <=  average wait  <=  (L^2 J2/2) / (1 - L*mean - L^2 J1)
L = F(1, 3000)
at_least = L**2 * J(other, 2) / 2 - L**3 * J(other, 3) / 3
at_most  = L**2 * J(claimed, 2) / 2 / (1 - L * moment(claimed, 1) - L**2 * J(claimed, 1))
print(f"average wait at arrival rate 1/3000: our example at least {float(at_least):.10e}")
print(f"                              claimed worst case at most {float(at_most):.10e}")
assert at_least > at_most
print("CONJECTURE BROKEN: our example waits longer.")
