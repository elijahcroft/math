# Which service times make the longest waits? A 2011 conjecture is false

**Conjecture.** V. Gupta, PhD thesis CMU-CS-11-114 (2011), Conjecture 3.1; also Gupta and Osogami, tech report CMU-CS-11-109, Conjecture 1 (journal version: Queueing Systems 68 (2011)
339-352, wording there not checked). Customers arrive at random (Poisson) at a first-come-first-served line with k >= 2 servers. Only the first n moments of the service time are known, n even.
Then the longest average time in the system comes from the "lower principal representation" D*: the distribution with those moments made of the value 0 and n/2 other values.

**It is false for 2 servers and 4 moments, when arrivals are very rare.** Example:

| | service times | chances |
|---|---|---|
| D* | 0, 3, 5 | 1/20, 1/2, 9/20 |
| G | 1, 4, 6 | 3/20, 3/4, 1/10 |

Both have the moments 15/4, 63/4, 279/4, 1287/4. At arrival rate 10^-6 the average wait is at least 9.412 x 10^-12 for G and at most 9.399 x 10^-12 for D*.

**How much it matters.** The difference is about 0.2% of a very short wait. In simulations at 10% to 70% of capacity the conjectured order did hold for this pair, so this refutes the conjecture as
stated, for all loads, but not its use at everyday loads.

## Theorem
Let the service time X lie in [0, B], let arrivals have rate L with LB <= 1/1000, and let g(x) = E(X-x)^+ and J = integral over x >= 0 of g(x)^2. For two servers the average wait W satisfies

(1 - 4LB) L^2 J/2 <= W <= L^2 J/2 + 7 L^3 B^4.

J is 1503/80 for D* and 753/40 for G, and the two bounds separate for every L up to 3/736144 (about 4 x 10^-6).

## Proof
Write t = LB.
1. **Compare with one server.** Give one server the same customers. Its unfinished work is never less than that of two servers. So whenever the single server is idle, the two-server system is empty.
2. **Cycles.** Let N be the number of customers in a busy period of the single server. Each cycle starts with an empty system, so W = E(sum of waits in a cycle)/E(N) (standard regenerative theorem).
3. **Long cycles are rare.** N >= i needs i-1 arrivals within time (i-1)B, so P(N >= i) <= ((i-1)t)^(i-1)/(i-1)!. Hence 1 <= E(N) <= 1/(1 - et).
4. **The third customer.** The first two in a cycle never wait. With gaps a and b between the first three arrivals, the third waits Z = min(X1 - a - b, X2 - b)^+. Integrating over a, then b, gives
   e^(-t) L^2 J/2 <= E(Z) <= L^2 J/2.
5. **Later customers.** While customer i waits, both servers work on earlier customers of the cycle, so the wait is at most (i-1)B/2. With step 3 their total is at most
   (B/2)(13.5t^3 + 42.7t^4 + 747t^5) <= 7Bt^3.
6. **Together.** Upper bound: steps 4 and 5 with E(N) >= 1. Lower bound: E(Z)/E(N) >= (1 - et)(1 - t) L^2 J/2 >= (1 - 4t) L^2 J/2. QED

## Status
- **Checked:** the moments, J and both bounds in exact fractions (`python check.py`; it also has a second example, with values 0, 1, 3). The proof was read step by step by a second AI model.
  Not peer reviewed.
- **Newness:** no earlier proof or disproof found by 23 December 2026. Checked: the thesis, the tech report, and the papers listed as citing the journal version (21 on Semantic Scholar, 16 on OpenAlex), mostly by title.
  The journal version itself has not been read. For a single server, a related two-moment conjecture was disproved by van Leeuwaarden (arXiv:2612.14595, 9 December 2026).
- **Known before:** the thesis proves the light-traffic case for n = 2 and 3.
