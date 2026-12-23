# Working notes: keep or exchange in Lean (23 December 2026)

- No integral is available (the measure theory part of Mathlib is not compiled here). So `mean f` = limit of (f(1/N) + ... + f(N/N))/N, the
  average of f over a uniform number. It exists for monotone f (Mean.lean), hence for all functions used.
- Definitions from the rules: below t x = mean over the first number u of (keep if t <= u: is u <= x; else second number v: is v <= x).
  winChance t i s = mean over u of (s <= u: chance that all others are below u; else mean over v of the same).
- Simpler than the paper's (1)-(4), and without a_i >= 1/2 (no convexity, no Jensen): for 0 <= b < a <= 1, d = a - b and all x in [0,1]
    F_b(a) * (F_b(x) - F_a(x)) <= d * F_b(x).
  (x <= b: left side <= 0. b <= x <= a: both sides linear in x, true at b, equality up to the factor 1-a at a. x >= a: left d(1-x)F_b(a) falls, right grows.)
  Multiply by P and integrate: F_b(a) (F_b(a)P(a) - ab P(b)) < d F_b(a) P(a), so ab (P(a) - P(b)) < 0, impossible.
Status log:
- Mean, Game, Unique, Symmetric, Main, Examples, Integral compile, no sorry. The inequality `key` needs neither a <= 1 nor x <= 1.
- Symmetric case: explicit primitives of F_a^N on [0,a] and [a,1], checked with N p^(N-1)(q-p) <= q^N - p^N <= N q^(N-1)(q-p) (no derivatives).
- Full check from the copy in clean/ (identical sources): all good, see check_output.txt. Finished.
