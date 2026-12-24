"""Searching a line: a published test says 'do not turn early', but turning early is faster.
Run: python check_6_search_on_a_line.py        Exact fractions, no packages needed."""
from fractions import Fraction as F
from itertools import permutations

right = [(F(1, 2),  F(11, 20)), (F(1), F(7, 60))]      # (distance from the start, chance that the object is there)
left  = [(F(9, 20), F(3, 10)),  (F(1), F(1, 30))]
assert sum(p for _, p in right + left) == 1

def forward_biased(side):                              # Definition 7 of the paper, total length 2
    length, share, total, found = side[-1][0], sum(p for _, p in side), F(2), F(0)
    for x, p in side:
        found += p
        if found > (x + max(share * total - length, 0)) / (x + total - length): return False
    return True
print("the published condition holds:", forward_biased(right) and forward_biased(left))
assert forward_biased(right) and forward_biased(left)

def average_time(order):                               # visit the four places in this order, always walking straight
    here, clock, seen, total = F(0), F(0), set(), F(0)
    chance = {**{x: p for x, p in right}, **{-x: p for x, p in left}}
    for goal in order:
        for x in sorted((x for x in chance if x not in seen and min(here, goal) <= x <= max(here, goal)), key=lambda x: abs(x - here)):
            seen.add(x); total += chance[x] * (clock + abs(x - here))
        clock += abs(goal - here); here = goal
    return total
places = [F(1, 2), F(1), F(-9, 20), F(-1)]
times = {o: average_time(o) for o in permutations(places)}
straight = min(average_time((F(1), F(-1))), average_time((F(-1), F(1))))
best = min(times, key=times.get)
print("best without turning early:", straight, "=", float(straight))
print("best of all              :", times[best], "=", float(times[best]), "| turning points:", *[str(x) for x in best])
assert times[best] < straight
print("THEOREM NOT RIGHT AS STATED: the condition holds, but turning early is faster.")
