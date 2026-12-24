"""Superspreaders: the shape of the infectious period does matter.   Run: python check_5_superspreaders.py
Ordinary decimal arithmetic (the margin is 0.011, the rounding error far below 0.000001).
The exact version, in fractions, is ../persistence-times/path_check.py. No packages needed."""
from math import log

beta, infectivity, f, stages = 10.0, (0.2, 1.8), 0.5, 2      # half the people 1/5, half 9/5, two stages
# An explicit way for the infection to die out: length of each piece, shares infected at its start
# (group 1 stage 1, group 1 stage 2, group 2 stage 1, group 2 stage 2), rates of new infections in the two groups.
PATH = """0.434 0.225 0.225 0.225 0.225 0.444 0.419
0.183 0.217 0.236 0.188 0.271 0.421 0.332
0.106 0.206 0.247 0.142 0.3 0.384 0.239
0.0977 0.193 0.254 0.102 0.293 0.335 0.164
0.114 0.176 0.256 0.0645 0.246 0.261 0.0937
0.0819 0.151 0.247 0.0298 0.148 0.184 0.0469
0.075 0.13 0.232 0.0145 0.0818 0.13 0.0253
0.0808 0.11 0.213 0.00693 0.0413 0.0923 0.0143
0.0983 0.0903 0.19 0.00302 0.0177 0.066 0.00821
0.135 0.0698 0.161 0.00116 0.00575 0.0481 0.00491
0.187 0.0484 0.125 0.000403 0.00123 0.0345 0.00278
0.224 0.0291 0.0832 0.00015 0.000252 0.0225 0.00144
0.261 0.0159 0.049 7.33e-05 8.76e-05 0.0129 0.000709
0.324 0.00782 0.0254 3.28e-05 4.24e-05 0.00599 0.000323
0.434 0.00307 0.0107 1.32e-05 1.39e-05 0.00191 0.000123
0.641 0.000652 0.00301 4.63e-06 5.35e-06 0.00021 2.34e-05"""
rows = [[float(x) for x in line.split()] for line in PATH.splitlines()]

def price(actual, normal):                                    # cost per unit of time of forcing a rate away from normal
    return actual * log(actual / normal) - actual + normal

def cost(steps=4000):
    total = 0.0
    for n, (h, *y, new1, new2) in enumerate(rows):
        end = rows[n + 1][1:5] if n + 1 < len(rows) else [0.0] * 4
        rates = []                                            # new infections, stage 1 -> 2, recoveries, for each group
        for g, new in ((0, new1), (2, new2)):
            step = new - (end[g] - y[g]) / h
            rates.append((new, step, step - (end[g + 1] - y[g + 1]) / h))
        for i in range(steps):
            t = 1 - (1 - (i + 0.5) / steps) ** 3              # finer steps towards the end, where the path reaches 0
            dt = 3 * (1 - (i + 0.5) / steps) ** 2 / steps * h
            now = [a + (b - a) * t for a, b in zip(y, end)]
            force = beta * (infectivity[0] * (now[0] + now[1]) + infectivity[1] * (now[2] + now[3]))
            for g, (new, step, rec) in zip((0, 2), rates):
                total += dt * (price(new, force * (f - now[g] - now[g + 1])) + price(step, stages * now[g]) + price(rec, stages * now[g + 1]))
    return total

def formula():                                                # the conjectured exponent: the maximum of a concave function
    value = lambda x: sum(f * log(1 + l * x) for l in infectivity) - x / beta
    lo, hi = 0.0, 100.0
    for _ in range(200):
        u, v = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (u, hi) if value(u) < value(v) else (lo, v)
    return value(lo)

c, a = cost(), formula()
print(f"exponent according to the conjecture: {a:.6f}")
print(f"cost of one explicit way to die out : {c:.6f}   (the true exponent cannot be larger)")
assert c < a - 0.01
print("CONJECTURE BROKEN: the infection dies out sooner than the formula says.")
