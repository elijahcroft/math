# Burden et al.: balls from urns with partial replacement

**Source.** J. Burden, C. Chakraborty, Q. Fang, L. Lin, N. Malibari, S. Matoush, I. Milbank, Z. Parekh, M. Prado, R. Ren, Q. Rong, M. Sanchez Garza, E. Sun, E. Trevino, D. Yamada, PUMP J. Undergrad. Res. 7 (2024) 285-298; https://campus.lakeforest.edu/trevino/SelectingBallsFromUrns.pdf . r, w = probability that a drawn red / white ball is kept out; E_{r,w}(n,R,W) = expected number of white balls in n draws.

**Conjecture 5.1 (p. 13).** For 2 <= n <= min{R,W} and all r, w: E_{0,1} <= E_{r,w} <= E_{1,0}. They can prove it only from (28): E_{r,w}(n-1,R,W-1) < E_{r,w}(n-1,R,W).

**Proof.** Give every ball its own rate-1 Poisson clock and uniform marks; a ball rings until the first ring whose mark is below its r or w. The next ring is always from a uniformly chosen ball still in the urn, so the rings are the draws. Among the first n draws at least k are white exactly when the k-th white ring comes before the (n-k+1)-th red ring. With the same clocks and marks, a smaller w only adds white rings, and a larger r only deletes red rings. So the number of white draws is stochastically decreasing in w and increasing in r. The extremes are (0,1) and (1,0). QED. The same picture gives (28): one more white ball only adds white rings, and changes the count with positive probability.

**Conjecture 4.1 (p. 10).** c(n,n,n) = 2E_{0,1}(n,n,n)/n decreases, with limit 2-2e^{-W(1)} = 0.865713.
*Limit, proved.* Let tau_n be the time of the n-th ring. The red rings form a Poisson process of rate n, so n - E(whites) = n E tau_n and c = 2(1 - E tau_n). By the law of large numbers rings(t)/n -> 1-e^{-t}+t, so tau_n -> tau with tau = e^{-tau}, i.e. tau = W(1). tau_n is at most the n-th point of a rate-n Poisson process, so it is uniformly integrable and E tau_n -> W(1) = e^{-W(1)}.
*Monotonicity: not proved.* Formula E tau_n = sum_{k=1}^n C(n,k)(-1)^{k-1} k^{k-1}/(n+k)^k; strictly increasing for n <= 160 (exact).

**Checks.** `urn1.py`, exact Fractions: 5.1, (28) and monotonicity in r and w for n, R, W <= 7 and 36 pairs (r,w), 3,276 cases, no violation; the formula equals the recursion for n <= 14. A second reader's own program (`keep-or-exchange/check.py`, second half) confirms 5.1 in 5,040 exact cases and the decrease up to n = 60.
**Newness.** Three web searches: no proof found.

Written by one Claude Opus 5.6, read by a second one, who found no error.
