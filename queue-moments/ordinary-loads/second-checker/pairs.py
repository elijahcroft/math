"""pairs (first, second): the claim to prove is E[W_first] > E[W_second].
Each distribution: (sizes, weight numerators, common denominator).  n = number of common moments.
For n = 4 `second` is the lower principal representation D* (atom at 0 + 2 atoms), conjectured to give the LARGEST wait.
For n = 5 `first` is the lower principal representation D_* (3 positive atoms), conjectured to give the SMALLEST wait."""
from fractions import Fraction as Fr
from math import lcm
def mk(d):
    den = 1
    for p in d.values(): den = lcm(den, Fr(p).denominator)
    return (list(d.keys()), [int(Fr(p) * den) for p in d.values()], den)
F = Fr
RAW = {
 '4s':   (4, {3: F(3, 8), 5: F(9, 16), 9: F(1, 16)}, {0: F(1, 64), 4: F(27, 32), 8: F(9, 64)}),
 '4low': (4, {1: F(2, 9), 6: F(3, 4), 10: F(1, 36)}, {0: F(3, 28), 4: F(5, 12), 7: F(10, 21)}),
 '4low2': (4, {1: F(9, 110), 6: F(48, 55), 9: F(1, 22)}, {0: F(16, 385), 5: F(27, 55), 7: F(36, 77)}),
 '4mid': (4, {7: F(16848, 34789), 9: F(16016, 31127), 26: F(693, 591413)}, {0: F(11, 1831), 8: F(9009, 9155), 18: F(91, 9155)}),
 '5low': (5, {1: F(40, 259), 4: F(30, 37), 8: F(9, 259)}, {0: F(9, 185), 3: F(144, 259), 5: F(72, 185), 10: F(8, 1295)}),
 '5b':   (5, {1: F(8, 63), 6: F(11, 14), 10: F(11, 126)}, {0: F(11, 196), 4: F(55, 168), 7: F(88, 147), 12: F(1, 56)}),
 '5c':   (5, {1: F(88, 367), 8: F(132, 367), 11: F(147, 367)}, {0: F(196, 1835), 3: F(77, 367), 10: F(1232, 1835), 15: F(22, 1835)}),
 '5d':   (5, {2: F(27540, 53209), 4: F(21546, 45023), 15: F(2261, 585299)}, {0: F(646, 12279), 3: F(11305, 12279), 9: F(323, 12279), 21: F(5, 12279)}),
 # controls (not from the note): same mean 9/2 as '4s'; the first is deterministic-like and has the SMALLER wait
 'ctl':  (1, {4: F(1, 2), 5: F(1, 2)}, {0: F(1, 64), 4: F(27, 32), 8: F(9, 64)}),
}
PAIRS = {k: (mk(a), mk(b)) for k, (n, a, b) in RAW.items()}
if __name__ == '__main__':
    for k, (n, a, b) in RAW.items():
        assert sum(a.values()) == 1 and sum(b.values()) == 1, k
        ma = [sum(p * s ** r for s, p in a.items()) for r in range(1, n + 2)]
        mb = [sum(p * s ** r for s, p in b.items()) for r in range(1, n + 2)]
        assert ma[:n] == mb[:n], k
        print(k, 'n =', n, 'common moments', [str(x) for x in ma[:n]], '| next moment differs:', str(ma[n]), str(mb[n]))
