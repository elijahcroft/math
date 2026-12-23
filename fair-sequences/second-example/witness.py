# Checks the timetable directly from the definition (no search). Tasks are numbered 1 to 11.
from fractions import Fraction
c = [1260, 840, 840, 420, 280, 280, 280, 252, 210, 180, 105]
w = [int(x) for x in """
    2 1 3 4 5 1 2 8 3 1 6 10 2 1 3 4 7 1 2 9 3 1 5 8 2 1 3 4 6 1 2 10 3 1 7 8 2 1 3 4 5 1 2 9 3 1 6 11
    2 1 3 4 7 1 2 8 3 1 5 10 2 1 3 4 6 1 2 9 3 1 7 8 2 1 3 4 5 1 2 10 3 1 6 8 2 1 3 4 7 1 2 9 3 1 5 11
    2 1 3 4 6 1 2 8 3 1 7 10 2 1 3 4 5 1 2 9 3 1 6 8 2 1 3 4 7 1 2 10 3 1 5 8 2 1 3 4 6 1 2 9 3 1 7 11
""".split()]
T = len(w); D = []
for i in range(1, 12):
    p = [t for t in range(T) if w[t] == i]
    D.append(max((p[(j+1) % len(p)] - p[j]) % T or T for j in range(len(p))))
print('length', T, '| turns', [w.count(i) for i in range(1, 12)], '| longest waits', D, '| value', max(a*b for a, b in zip(c, D)))
print('a value below 5040 would need a sum of 1/D of at least', float(sum(Fraction(1, 5040//x-1) for x in c)), '> 1')
