# Which service times make the longest waits? A 2011 conjecture is false

**Conjecture.** V. Gupta, PhD thesis CMU-CS-11-114 (2011), Conjecture 3.1; also Gupta and Osogami, tech report CMU-CS-11-109, Conjecture 1 (journal version: Queueing Systems 68 (2011)
339-352, wording there not checked). Customers arrive at random (Poisson) at a first-come-first-served line with k >= 2 servers. Only the first n moments of the service time are known.
Then the average time in the system is largest or smallest for the "principal representations", special distributions with very few values. For n even, the largest is claimed for D\*: the value 0 and n/2 others.

**It is false.** For 2 servers and 4 moments:

| | service times | chances |
|---|---|---|
| D\* | 0, 3, 5 | 1/20, 1/2, 9/20 |
| G | 1, 4, 6 | 3/20, 3/4, 1/10 |

Both have the moments 15/4, 63/4, 279/4, 1287/4. For every arrival rate up to 1/3000, customers wait longer on average with G than with D\*, by about 0.2%. This is proved below.

**It also fails in ordinary, busy systems.** With 2 servers, the service times 3, 5, 9 (chances 24/64, 36/64, 4/64) give a longer average wait than the claimed worst case 0, 4, 8 (chances 1/64, 54/64, 9/64) when the servers are busy 50%, 60%, 70%, 80% or 90% of the time. This is a computer-assisted proof in exact arithmetic, checked by two separate
programs. Further certificates, again checked by two separate programs, cover every load from 40.5% to 98.6%, and one of the two programs reaches 39.8% to 99.9%. See [ordinary-loads](ordinary-loads).

All gaps found for 4 moments are below 0.5%, so D\* remains a good approximation.

## Theorem A (any number of servers)
Let S be the service time, bounded, with mean m. Let g(x) = E(S-x)^+ and J_i = integral of g(x)^i over x >= 0, and let L be the arrival rate with Lm < 1. If the denominator is positive, the average wait W satisfies

integral of P(Poisson(L g(x)) >= k) dx  <=  W  <=  (L^k J_k / k!) / (1 - Lm - sum for i = 1..k-1 of L^(i+1) J_i / i!).

**Proof.** Let V1 >= ... >= Vk be the remaining work at the k servers in steady state, and V0 = infinity. An arrival sees this steady state, waits Vk, and replaces Vk by Z = Vk + S. So W = E(Vk).
The new j-th largest value is max(Vj, min(Z, V(j-1))).

The balance equations below use that these averages are finite, which holds since S is bounded and Lm < 1.

1. *Tails.* Let a_j(x) = P(Vj > x), a_0 = 1. In steady state the average decrease and increase of (Vj - x)^+ balance: a_j(x) = L * integral over u >= x of P(Vj <= u < min(Z, V(j-1))) du. If Z > u, then S > u or
   u lies in an interval of length Vk. So a_j(x) <= L * (integral over u >= x of P(S>u) a_(j-1)(u) du) + LW. By induction a_j(x) <= (Lg(x))^j/j! + LW * (sum for i = 0..j-1 of (Lg(x))^i/i!).
2. *Upper bound.* The same balance for Vk^2/2 gives W = L * E[(min(Z, V(k-1))^2 - Vk^2)/2]. For all values with V(k-1) >= Vk, (min(Vk+S, V(k-1))^2 - Vk^2)/2 <= min(S, V(k-1))^2/2 + S\*Vk. (If V(k-1) >= Vk+S, both
   sides are S^2/2 + S\*Vk. Otherwise the left side is (V(k-1)^2-Vk^2)/2, which is at most (S^2+2S\*Vk)/2 if V(k-1) >= S, and at most V(k-1)^2/2 if not.) The arriving customer's own S is independent of the V's, so
   W <= LmW + L * integral of u P(S>u) a_(k-1)(u) du. Insert step 1 and use: the integral of u P(S>u) g(u)^i du is J_(i+1)/(i+1).
3. *Lower bound.* If at least k past customers have service time minus time since arrival above x, none of them can be gone after a further time x. So all servers are busy then, and Vk > x. The number of such customers is
   Poisson with mean L g(x). QED

**The example.** With k = 2, P(Poisson(y) >= 2) >= y^2/2 - y^3/3. For G: J_2 = 753/40 and J_3 = 332577/6400 < 52. For D\*: J_2 = 1503/80. At L = 1/3000 the wait is at least (L^2/2) * 18.813 for G and at most
(L^2/2) * 18.812 for D\*. Smaller L makes the comparison easier. QED

**Consequence.** If two bounded service times share their first n >= 2 moments and J_k is larger for one, that one has the longer average wait at all low enough arrival rates.

## How far it fails at low load
Here "true" and "false" refer to the leading term, J_k.

| moments n | result |
|---|---|
| 2, 3 | true (proved in the thesis) |
| 4 | false for 2 servers, **true for 3 or more** ([proof](four-moments.md)) |
| 5 | false for 2 to 5 servers, **true for 6 or more** ([proof](five-moments.md)) |
| 6 or more | **false for every number of servers** ([proof](six-moments.md)) |

The last row comes from placing three of the values very close together. For 2 servers and odd n >= 5 the claimed smallest case is never the smallest at low load.

## Status
- **Checked:** exact fractions (`python check_all.py`), including n = 6 with 2 to 12 servers. `check_first_proof.py` belongs to a different, earlier proof. `simulate.js` (Node) simulates another pair at busy loads.
- **Two AI agents** disproved it separately with different proofs. The proofs were then followed step by step by a second AI model. One of the two agents refereed the other's
  statements without seeing the proofs: it proved the lower bound and the last statement on odd n again, and asked for more detail in the upper bound, now given in step 2. Not peer reviewed.
- **Newness:** no earlier proof or disproof found by 23 December 2026. Checked: the thesis, the tech report, and the papers listed as citing the journal version (21 on Semantic Scholar, 16 on OpenAlex), mostly by title.
  The journal version itself has not been read. The thesis names exceptions of its own (Sections 3.3.4 and 3.7): fractional moments, and comparisons between different sets of moments. Our examples are not of this kind: they use the first 4 or 5 whole-number moments and compare two laws with the same moments. For a single server, a related two-moment conjecture was disproved by van Leeuwaarden (arXiv:2612.14595, 9 December 2026).
