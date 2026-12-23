# Checks the timetable directly from the definition (no search). Tasks are numbered 1 to 10.
from fractions import Fraction
c = [336, 335, 252, 251, 168, 167, 144, 126, 112, 63]
w = [int(x) for x in """
    1 3 2 4 5 7 1 8 2 3 6 4 1 9 2 7 5 3 1 4 2 10 6 8
    1 3 2 4 5 7 1 9 2 3 6 4 1 7 2 8 5 3 1 4 2 9 6 7
    1 3 2 4 5 10 1 8 2 3 6 4 1 7 2 9 5 3 1 4 2 7 6 8
    1 3 2 4 5 9 1 7 2 3 6 4 1 10 2 8 5 3 1 4 2 7 6 9
""".split()]
T = len(w); D = []
for i in range(1, 11):
    p = [t for t in range(T) if w[t] == i]
    D.append(max((p[(j+1) % len(p)] - p[j]) % T or T for j in range(len(p))))
print('length', T, '| turns', [w.count(i) for i in range(1, 11)], '| longest waits', D, '| value', max(a*b for a, b in zip(c, D)))
print('waits allowed for value 2016:', [2016//x for x in c])
print('waits allowed below 2016:    ', [-(-2016//x)-1 for x in c], '| sum of 1/wait', sum(Fraction(1, -(-2016//x)-1) for x in c), '> 1')
