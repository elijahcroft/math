# A counterexample to Sun's conjecture on sandwiches of the second kind

Elijah Croft, December 22, 2026. Found with computational help from Claude (Anthropic). Not peer reviewed.

## Summary

Zhi-Wei Sun conjectured (OEIS A210479, comment added February 22, 2013) that if
{b(n)-1, b(n), b(n)+1} is the n-th "sandwich of the second kind", then
b(n)^(1/n) (n = 1, 2, 3, ...) is strictly decreasing to the limit 1.

**This is false at n = 159:**

    b(159) = 12540,  b(160) = 13338,  and  13338^159 > 12540^160,

so b(160)^(1/160) > b(159)^(1/159).

## Definitions

- A positive integer m is **practical** if every k with 1 <= k <= m is a sum of distinct
  divisors of m (OEIS A005153). Criterion (Stewart, Sierpinski): writing
  m = p1^a1 · · · pk^ak with p1 < ... < pk, m is practical iff p1 = 2 and every
  p_{i+1} <= 1 + sigma(p1^a1 · · · pi^ai).
- A **sandwich of the second kind** is a triple {q-1, q, q+1} with q practical and
  q-1, q+1 twin primes. b(n) is the n-th such q (OEIS A258838):
  4, 6, 12, 18, 30, 42, 60, 72, 108, 150, ...

## The counterexample

| | value | factorization | twin primes |
|---|---|---|---|
| b(159) | 12540 | 2² · 3 · 5 · 11 · 19 | 12539, 12541 |
| b(160) | 13338 | 2 · 3³ · 13 · 19 | 13337, 13339 |

Both are practical. For 12540: 2 ≤ 1+1, 3 ≤ σ(4)+1 = 8, 5 ≤ σ(12)+1 = 29, 11 ≤ σ(60)+1 = 169,
19 ≤ σ(660)+1 = 2017. For 13338: 3 ≤ σ(2)+1 = 4, 13 ≤ σ(54)+1 = 121, 19 ≤ σ(702)+1 = 1681.

There is no sandwich in between. The six twin-prime pairs strictly between them all
have non-practical middles:

| twin primes | middle | why not practical |
|---|---|---|
| 12611, 12613 | 12612 = 2² · 3 · 1051 | 1051 > σ(12)+1 = 29 |
| 12821, 12823 | 12822 = 2 · 3 · 2137 | 2137 > σ(6)+1 = 13 |
| 12917, 12919 | 12918 = 2 · 3 · 2153 | 2153 > σ(6)+1 = 13 |
| 13001, 13003 | 13002 = 2 · 3 · 11 · 197 | 197 > σ(66)+1 = 145 |
| 13007, 13009 | 13008 = 2⁴ · 3 · 271 | 271 > σ(48)+1 = 125 |
| 13217, 13219 | 13218 = 2 · 3 · 2203 | 2203 > σ(6)+1 = 13 |

**The inequality.** b(160)^(1/160) > b(159)^(1/159) is equivalent to
13338^159 > 12540^160. Both sides have 656 digits; exact integer arithmetic gives
13338^159 / 12540^160 ≈ 1.4515. Numerically:

    12540^(1/159) ≈ 1.0611467694
    13338^(1/160) ≈ 1.0611623112

So the conjecture fails. Equivalently, in log form:
159 · ln(13338/12540) ≈ 9.81 exceeds ln(12540) ≈ 9.44.

## How widespread it is

All sandwiches up to 3 × 10⁹ were computed (sandwich_search.c, segmented sieve with
the practical-number criterion):

- **Second kind:** 2,748,737 terms. n = 159 is the **only** failure in this range.
- **First kind** (primes p with p ± 1 practical, A210479; Sun's companion claim that
  a(n)^(1/n) decreases for n ≥ 9): 1,694,457 terms, **no** failure. The closest call is
  n = 11 (127 → 197), about 0.3% from failing.

So n = 159 is the only exception up to 3 × 10⁹. The corrected statement ("strictly
decreasing for n ≥ 160") survives everything checked, but it is not proved. A rough random
model (gaps exponential with density C/log³x) predicts about 0.6 failures for
10 ≤ n ≤ 2.7 × 10⁶ and about 0.2 more beyond 3 × 10⁹, so a further exception is unlikely
but not ruled out.

The counts and the single failure were reproduced by a second, separately written program.

## Novelty check

Searched with no prior report found (December 22, 2026):

- OEIS A210479 and A258838: live pages and **complete edit histories** (35 and 15
  revisions). The conjecture text has been unchanged since February 22, 2013; no
  comment or pending edit mentions an exception.
- Sun's papers and talk slides (arXiv:1211.1588 and others).
- Google DeepMind's formal-conjectures repository, F8Labs sun_conjectures,
  open-math-agents, solved-conjectures, isitsolved.com.
- Web searches for the specific values 12540 and 13338.

A likely reason it went unnoticed: the conjecture was posted in 2013, but the
10,000-term list of second-kind sandwiches (A258838) was only created in June 2015.


## Sources

- OEIS A210479: https://oeis.org/A210479 (history: https://oeis.org/history?seq=A210479)
- OEIS A258838: https://oeis.org/A258838
- OEIS A005153 (practical numbers): https://oeis.org/A005153
- Z.-W. Sun, Conjectures on representations involving primes, arXiv:1211.1588
- Z.-W. Sun, Conjectures involving arithmetical sequences, arXiv:1208.2683

## Check it yourself

`python verify_counterexample.py` (Python 3, nothing else needed). The long search: `gcc -O3 -o sand sandwich_search.c -lm`, then `./sand 3000000000`;
its saved output is `search_output_3e9.txt`.

"No prior report found" describes a search, not a proof that nobody noticed it first.
