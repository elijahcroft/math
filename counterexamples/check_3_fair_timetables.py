"""Fair timetables: every best timetable gives a LESS important task more turns.   Run: python check_3_fair_timetables.py
Whole numbers only, no packages needed. Takes about 15 seconds and 350 MB of memory."""
from fractions import Fraction as F
import sys

weights = [336, 335, 252, 251, 168, 167, 144, 126, 112, 63]
best = 2016
wait = [best // c for c in weights]                    # longest wait allowed for each task
print("longest waits allowed:", wait)

# 1. nothing below 2016 is possible: a task with longest wait D needs at least 1/D of all turns
tighter = [(best - 1) // c for c in weights]
need = sum(F(1, d) for d in tighter)
print(f"a better value would need {float(need):.3f} of all turns, more than 1"); assert need > 1

# 2. one best timetable
table = [int(x) for x in """1 3 2 4 5 7 1 8 2 3 6 4 1 9 2 7 5 3 1 4 2 10 6 8 1 3 2 4 5 7 1 9 2 3 6 4 1 7 2 8 5 3 1 4 2 9 6 7
1 3 2 4 5 10 1 8 2 3 6 4 1 7 2 9 5 3 1 4 2 7 6 8 1 3 2 4 5 9 1 7 2 3 6 4 1 10 2 8 5 3 1 4 2 7 6 9""".split()]
for task, d in enumerate(wait, 1):
    at = [i for i, x in enumerate(table) if x == task]
    assert max((b - a) for a, b in zip(at, at[1:] + [at[0] + len(table)])) <= d
print("turns in this timetable:", {t: table.count(t) for t in range(1, 11)})

# 3. EVERY best timetable, of any length. A situation = for each task, within how many slots it must come again.
kinds = sorted(set(wait)); many = [wait.count(k) for k in kinds]
LONG = 40                                              # forced[k][x]: turns forced within 1, 2, ..., 40 slots, packed into one number,
forced = {k: [0] + [sum((1 + (L - x) // k if L >= x else 0) << 8 * L for L in range(1, LONG + 1)) for x in range(1, k + 1)] for k in kinds}
room, spill = sum((128 + L) << 8 * L for L in range(1, LONG + 1)), sum(128 << 8 * L for L in range(1, LONG + 1))
def moves(state):
    late = [i for i, group in enumerate(state) if group[0] == 1]
    if sum(group.count(1) for group in state) > 1: return
    for i in late or range(len(kinds)):
        new = tuple(bytes(x - 1 for x in (g[1:] if j == i else g)) + (bytes([kinds[j]]) if j == i else b"") for j, g in enumerate(state))
        used = sum(forced[k][x] for k, g in zip(kinds, new) for x in g)
        if (room - used) & spill == spill: yield i, new  # never more than L turns forced within L slots
start = tuple(bytes([k]) * n for k, n in zip(kinds, many))
nxt, todo = {}, [start]
while todo:
    s = todo.pop()
    if s in nxt: continue
    nxt[s] = tuple(moves(s)); todo.extend(t for _, t in nxt[s] if t not in nxt)
print("situations that can be reached:", len(nxt)); sys.stdout.flush()
prev = {s: [] for s in nxt}; out = {s: len(m) for s, m in nxt.items()}; inn = dict.fromkeys(nxt, 0)
for s, m in nxt.items():
    for _, t in m: prev[t].append(s); inn[t] += 1
alive = set(nxt); dead = [s for s in nxt if not out[s] or not inn[s]]
while dead:                                            # a repeating timetable never uses a dead end
    s = dead.pop()
    if s not in alive: continue
    alive.remove(s)
    for p in prev[s]:
        out[p] -= 1
        if p in alive and out[p] == 0: dead.append(p)
    for _, t in nxt[s]:
        inn[t] -= 1
        if t in alive and inn[t] == 0: dead.append(t)
print("situations a repeating timetable can use:", len(alive))
seen, loops = set(), []
for s in alive:                                        # each has exactly one move left, so only fixed loops remain
    path = []
    while s not in seen:
        seen.add(s); (i, t), = [(i, t) for i, t in nxt[s] if t in alive]; path.append(i); s = t
    if path: loops.append(path)
k12, k14 = kinds.index(12), kinds.index(14)
for loop in loops:
    both, seven = loop.count(k12), loop.count(k14)
    print(f"loop of {len(loop)} slots: tasks 5 and 6 together {both} turns, task 7 alone {seven} turns")
    assert 2 * seven > both                            # so task 5 or task 6 always gets fewer turns than task 7
print("CONJECTURE BROKEN: no best timetable follows the order of importance.")
