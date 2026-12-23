#!/usr/bin/env python3
"""
Standalone check of the counterexample to Zhi-Wei Sun's conjecture on
"sandwiches of the second kind" (OEIS A210479 comment; sequence A258838).

Uses only the Python standard library. Run:  python3 verify_counterexample.py

What it checks:
  1. Builds b(n) = n-th practical number q with q-1 and q+1 both prime,
     straight from the definitions, for q up to 14000.
  2. Compares the first 40 terms with the data listed in OEIS A258838.
  3. Confirms b(159) = 12540 and b(160) = 13338.
  4. Lists the twin-prime pairs between them and why each middle is not practical.
  5. Checks 13338^159 > 12540^160 in exact integer arithmetic, i.e.
     b(160)^(1/160) > b(159)^(1/159), so b(n)^(1/n) is not strictly decreasing.
  6. Confirms no other failure for n < 159 (the conjecture claims n >= 1).
"""
from math import isqrt


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def factor(n):
    f, d = [], 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            f.append((d, e))
        d += 1
    if n > 1:
        f.append((n, 1))
    return f


def practical_reason(n):
    """Return (True, '') if n is practical, else (False, reason).
    Stewart-Sierpinski criterion: n = p1^a1 ... pk^ak (p1<...<pk) is practical
    iff p1 = 2 and each p_{i+1} <= 1 + sigma(p1^a1 ... pi^ai)."""
    if n == 1:
        return True, ""
    if n % 2:
        return False, "odd"
    sigma, prefix = 1, 1
    for p, a in factor(n):
        if p > sigma + 1:
            return False, f"prime {p} > sigma({prefix}) + 1 = {sigma + 1}"
        sigma *= (p ** (a + 1) - 1) // (p - 1)
        prefix *= p ** a
    return True, ""


def fmt(f):
    return " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in f)


b = [q for q in range(2, 14000, 2)
     if is_prime(q - 1) and is_prime(q + 1) and practical_reason(q)[0]]

oeis_first40 = [4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240,
                270, 312, 348, 420, 432, 462, 522, 570, 600, 660, 810, 828, 858,
                882, 1020, 1032, 1050, 1092, 1152, 1230, 1290, 1302, 1320, 1428, 1452]
assert b[:40] == oeis_first40, "mismatch with OEIS A258838"
print("First 40 terms match OEIS A258838.")

n = 159
bn, bn1 = b[n - 1], b[n]
assert (bn, bn1) == (12540, 13338)
print(f"b({n}) = {bn} = {fmt(factor(bn))}   twins {bn-1}, {bn+1}")
print(f"b({n+1}) = {bn1} = {fmt(factor(bn1))}   twins {bn1-1}, {bn1+1}")

print("\nTwin-prime pairs strictly between, with non-practical middles:")
for q in range(bn + 2, bn1, 2):
    if is_prime(q - 1) and is_prime(q + 1):
        ok, why = practical_reason(q)
        assert not ok
        print(f"  {q-1}, {q+1}: middle {q} = {fmt(factor(q))}  -> not practical ({why})")

lhs, rhs = bn1 ** n, bn ** (n + 1)
print(f"\n{bn1}^{n} > {bn}^{n+1} : {lhs > rhs}")
print(f"  (digits: {len(str(lhs))} vs {len(str(rhs))}; ratio ~ {lhs / rhs:.6f})")
assert lhs > rhs
print(f"So b({n+1})^(1/{n+1}) > b({n})^(1/{n}): the sequence b(n)^(1/n) increases at n = {n}.")

earlier = [k for k in range(1, n) if b[k] ** k >= b[k - 1] ** (k + 1)]
print(f"\nOther failures for 1 <= n < {n}: {earlier if earlier else 'none'}")
