# Floating point test of the claim in second-proof.md: once rho(x) >= 1, rho stays above 1. Works with logarithms, so tiny values of phi do not round to 0.
import math, random
random.seed(6); bad = tot = cases = 0
for _ in range(40000):
    n = random.randint(2, 40); at = [(random.choice([0, random.expovariate(1), random.expovariate(.05)]), random.random()) for _ in range(random.randint(1, 3))]; w = sum(p for _, p in at); lam = 10**random.uniform(-3, 1)
    if max(t for t, _ in at) == 0: continue
    pi = random.uniform(.001, .999); q = pi * random.uniform(.001, .999); up = False; cases += 1
    for x in range(1, n + 1):
        e = [math.log(p / w) - x * lam * t for t, p in at]; m = max(e); lphi = m + math.log(sum(math.exp(a - m) for a in e))
        r = x * math.log(pi / q) + (n - x) * (lphi - math.log(1 - q + q * math.exp(lphi)))
        tot += 1; bad += up and r <= -1e-12; up = up or r >= 0
    bad += not up
print('cases', cases, '| values tested', tot, '| violations', bad)
