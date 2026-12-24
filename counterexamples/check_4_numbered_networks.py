"""Numbered networks: differences can need more values than sums.   Run: python check_4_numbered_networks.py
Exact, no packages needed. The hard half (4 differences are never enough) is NOT repeated here:
it is proved on paper and in Lean, see ../sums-and-differences."""
import json, os
here = os.path.dirname(os.path.abspath(__file__))
g = json.load(open(os.path.join(here, "..", "sums-and-differences", "programs", "graph86.json")))
points = [tuple(p) for p in g["vertices"]]; edges = [tuple(e) for e in g["edges"]]
number = {i: sum(x * 20 ** j for j, x in enumerate(p)) for i, p in enumerate(points)}
if not isinstance(edges[0][0], int): idx = {p: i for i, p in enumerate(points)}; edges = [(idx[tuple(a)], idx[tuple(b)]) for a, b in edges]
sums = sorted({number[a] + number[b] for a, b in edges})
most = max(sum(v in e for e in edges) for v in number)
print(len(points), "points,", len(edges), "connections")
print("all numbers different:", len(set(number.values())) == len(points), "| different sums:", sums)
print("one point has", most, "neighbours, so fewer than", most, "sums is impossible")
assert len(set(number.values())) == len(points) and len(sums) == most == 4

# The counting step of the proof, for a larger network of the same kind (4 sums, every point within 1110 steps):
u = 185
have, room = (2 * u + 1) ** 3, 10 * (2 * (2 * 3 * u) + 15) ** 2
print(f"larger network: at least {have} points, but 4 differences leave room for at most {room}")
assert have > room
print("CONJECTURE BROKEN: 4 sums are enough, 4 differences are not.")
