# Checks the two timetables directly from the definition (no search). Tasks are numbered 1 to 11.
c = [180, 120, 120, 90, 45, 45, 40, 24, 24, 12, 12]
best = [int(x) for x in """
    1 2 4 3 1 7 5 2 1 3 4 8 1 2 6 3 1 7 4 2 1 3 5 9 1 2 4 3 1 7
    6 2 1 3 4 10 1 2 5 3 1 8 4 2 1 3 6 7 1 2 4 3 1 9 5 2 1 3 4 11
    1 2 6 3 1 7 4 2 1 3 5 8 1 2 4 3 1 7 6 2 1 3 4 9 1 2 5 3 1 7
    4 2 1 3 6 10 1 2 4 3 1 8 5 2 1 3 4 7 1 2 6 3 1 9 4 2 1 3 5 11
    1 2 4 3 1 7 6 2 1 3 4 8 1 2 5 3 1 7 4 2 1 3 6 9 1 2 4 3 1 7
    5 2 1 3 4 10 1 2 6 3 1 8 4 2 1 3 5 7 1 2 4 3 1 9 6 2 1 3 4 11
    1 2 5 3 1 7 4 2 1 3 6 8 1 2 4 3 1 7 5 2 1 3 4 9 1 2 6 3 1 7
    4 2 1 3 5 10 1 2 4 3 1 8 6 2 1 3 4 7 1 2 5 3 1 9 4 2 1 3 6 11
""".split()]
ordered = [int(x) for x in """
    1 2 4 3 1 2 7 5 1 3 4 2 1 8 6 3 1 2 4 9 1 3 5 2 1 7 4 3 1 2
    6 10 1 3 4 2 1 5 8 3 1 2 4 7 1 3 6 2 1 9 4 3 1 2 5 3 1 11 4 2
    1 3 7 6 1 2 4 3 1 8 5 2 1 3 4 9 1 2 6 3 1 7 4 2 1 3 5 10 1 2
    4 3 1 6 8 2 1 3 4 7 1 2 5 3 1 9 4 2 1 3 6 11
""".split()]
def show(name, w):
    T = len(w); D = []
    for i in range(1, 12):
        p = [t for t in range(T) if w[t] == i]
        D.append(max((p[(j+1) % len(p)] - p[j]) % T or T for j in range(len(p))))
    print(name, '| length', T, '| copies', [w.count(i) for i in range(1, 12)], '| longest waits', D, '| value', max(a*b for a, b in zip(c, D)))
show('a best timetable                  ', best)
show('best one with copies in order     ', ordered)
