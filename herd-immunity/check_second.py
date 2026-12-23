# Floating point test of the claim in second-proof.md: once rho(x) >= 1, rho stays above 1.
import math, random
random.seed(6); bad = tot = 0
for _ in range(40000):
    n = random.randint(2, 40); at = [(random.choice([0, random.expovariate(1), random.expovariate(.05)]), random.random()) for _ in range(random.randint(1, 3))]; w = sum(p for _, p in at); lam = 10**random.uniform(-3, 1)
    if max(t for t, _ in at) == 0: continue
    pi = random.uniform(.001, .999); q = pi * random.uniform(.001, .999); up = False
    for x in range(1, n + 1):
        phi = sum(p * math.exp(-x * lam * t) for t, p in at) / w; r = x * math.log(pi / q) + ((n - x) * math.log(phi / (1 - q + q * phi)) if x < n else 0)
        tot += 1; bad += up and r <= -1e-12; up = up or r >= 0
    bad += not up
print('values tested', tot, '| violations', bad)
