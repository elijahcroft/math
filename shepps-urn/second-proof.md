# Second, independent proof

Written by a Claude Fable on 23 December 2026 without seeing [proof.md](proof.md). Sections 1 and 2 prove the same two statements by other means (another explicit function below the loss, and explicit error bounds); the first half of Section 1 has been read by a second model, the rest has not. Section 3 contains certified numbers only. Program names refer to the folder `second-programs`.

Notation used throughout: `alpha = 0.8399236756923727...` (root of `h(a)(1-a^2) = a`), `kappa = 1-alpha^2 = 0.29452822`,
`h(z) = int_0^infty e^{lambda z - lambda^2/2} d lambda = sqrt(2 pi) e^{z^2/2} Phi(z)`, `G(z) = kappa h(z) - z`,
`w0 = kappa h(0) = kappa sqrt(pi/2) = 0.36913638`.

---

## 1. Question 1: the continuous problem

### 1.1 Setting

`X` is a Brownian bridge from `u` at time 0 to 0 at time 1; the player must stop when `X` reaches the floor `u - x`.
Write `b = x - u` (so the floor is the level `-b`; only `b > 0` matters, since a gain needs `X < 0`).
`g(u,x) = sup E[X_tau] - u` over stopping times `tau <= tau_floor`, and `x(u) = inf{x : g(u,x) > 0}` for `0 <= u < alpha`.
`g(u,x)` is nondecreasing in `x` (more stopping times are allowed).

**Time change (Doob; the paper's (3.18)).** `X_t = (1-t) B_{t/(1-t)}` with `B` a standard Brownian motion started at
`u`. With `s = t/(1-t) in [0, infinity]`: reward `R(s,B) = B/(1+s)` (and `R = 0 = X_1` at `s = infinity`), the floor
`X = -b` is the line `B = -b(1+s)`, and the curve `X = c sqrt(1-t)` is `B = c sqrt(1+s)`. Stopping times correspond
one to one. Below `rho = sqrt(1+s)` and `z = B/rho`.

**Facts about h and G** (all elementary).
- (F1) `h^{(n)}(z) = int_0^infty lambda^n e^{lambda z - lambda^2/2} d lambda > 0` for all n; `h' = z h + 1`;
  `h'' = (1+z^2) h + z`.
- (F2) `h(alpha) = alpha/kappa`, hence `G(alpha) = 0`, `G'(alpha) = kappa(alpha h(alpha) + 1) - 1 = 0`,
  `G''(alpha) = 2 alpha`. `G'' = kappa h'' > 0`, so `G` is convex with minimum 0 at `alpha`: `G >= 0` on the line.
  `G'''> 0`, `G'''' > 0`, `G'''(alpha) = 3.41094...`, `G''(0) = w0`.
- (F3) For `0 < eps < alpha`: `eps (2 alpha - G'''(alpha) eps) <= |G'(alpha - eps)| <= 2 alpha eps` and
  `G(alpha-eps) <= alpha eps^2` (integrate `G'' <= 2 alpha` and `G'' >= 2alpha - G'''(alpha)(alpha - v)` on `[alpha-eps, alpha]`).
- (F4) `M(s,B) := (1+s)^{-1/2} h(B/sqrt(1+s)) = int_0^infty e^{lambda B - lambda^2 (1+s)/2} d lambda`, so `M(s,B_s)` is a
  positive martingale (mixture of exponential martingales, Fubini), with `E M(sigma, B_sigma) = h(u)` for bounded
  stopping times `sigma`. For `B <= 0`: `M(s,B) <= h(0)`.
- (F5) `phi(s,B) := kappa M(s,B) - B/(1+s) = G(z)/rho >= 0`. Hence for every bounded stopping time `sigma`
  `E R(sigma, B_sigma) - u = G(u) - E phi(sigma, B_sigma)`.       (1)

(1) is the whole mechanism: the unrestricted gain from `u` is `G(u) ~ alpha eps^2` (`eps = alpha - u`), and a rule
loses `phi` where it stops; `phi = 0` only on the curve `z = alpha`, and `phi >= b` on the floor.

### 1.2 Theorem 1

Let `E(b) := (2 b^2/alpha) e^{-2b^2 - 2 alpha b}` (decreasing for `b >= 5/4`; `E(5/4) = 0.0200219`).

**Theorem 1.**
(L) If `b >= 5/4` and `0 < eps <= E(b)`, then `g(alpha - eps, alpha - eps + b) = 0`.
(U) If `b > 0`, `0 <= u < alpha` and

    |G'(u)| > (b + w0)(4b + u) e^{-2b^2 - 2bu} / (1 - e^{-4b^2})            (*)

then `g(u, u+b) > 0`. In particular (*) holds whenever `b >= 5/4` and `(1 + 2/b) E(b) <= eps = alpha-u <= 0.1`.
(Consequences) For `0 < eps <= E(5/4)` let `b1 = b1(eps) >= 5/4` be the solution of `E(b1) = eps`, i.e.

    2 b1^2 + 2 alpha b1 - 2 ln b1 = ln( 2 / (alpha eps) ).

Then `alpha - eps + b1 <= x(alpha - eps) <= alpha - eps + b1 + 1/(2 b1^2)`. Hence `x(u) -> infinity` as
`u -> alpha-` (the conjecture in Remark 2 after Proposition 3 is false), and

    x(alpha - eps) = sqrt( (1/2) ln(1/eps) ) + alpha/2 + O( ln ln(1/eps) / sqrt(ln(1/eps)) ).

In words: with the floor at distance b below 0, the critical starting point is `alpha - eps*(b)` with
`eps*(b) = (2b^2/alpha) e^{-2b^2-2 alpha b} (1 + theta 2/b)`, `0 <= theta <= 1`. The paper's upper bound has `sqrt(ln(1/eps))`
in place of `sqrt((1/2) ln(1/eps))`.

### 1.3 Proof of (L): no gain

Fix `b >= 5/4`, `0 < eps <= E(b)`, `u = alpha - eps`. Put

    E0 := |G'(u)| / (4b cosh(2b eps)),   a3 := 2 E0 sinh(2b eps) - G(u),   a1 := E0 e^{2b^2 + 2b alpha},  a2 := E0 e^{2b^2 - 2b alpha},
    Phi(s,B) := a1 e^{-2bB - 2b^2(1+s)} - a2 e^{2bB - 2b^2(1+s)} - a3.

Step 1. `Phi(s,B_s)` is a martingale (two exponential martingales with parameter `-+2b`, and a constant), and
`Phi(0,z) = 2 E0 sinh(2b(alpha - z)) - a3`, so `Phi(0,u) = G(u)` and `d/dz Phi(0,z)|_{z=u} = -4b E0 cosh(2b eps) = G'(u)`.

Step 2 (sizes). By (F3) `E0 <= alpha eps/(2b) <= b e^{-2b^2-2b alpha}`, i.e. **`a1 <= b`**. Also **`a3 >= 0`**:
`G(u) = int_u^alpha (w-u) G''(w) dw <= alpha eps^2` and `|G'(u)| >= eps G''(u) >= eps(2 alpha - 3.42 eps)`, so
`G(u)/(eps |G'(u)|) <= alpha/(2alpha - 3.42*0.0201) < 0.53`, while `tanh(x)/x >= 1 - x^2/3 > 0.99` for `x = 2b eps <= 0.06`;
thus `a3 = |G'(u)| tanh(2b eps)/(2b) - G(u) > 0`.

Step 3 (claim). **`Phi <= phi` on the closed domain `{s >= 0, B >= -b(1+s)}`.** Multiply by `rho`: with
`T1 = rho e^{-2b z rho - 2b^2 rho^2}`, `T2 = rho e^{2b z rho - 2b^2 rho^2}`, the claim is
`Rr(rho,z) := a1 T1 - a2 T2 - a3 rho <= G(z)` for `rho >= 1`, `z >= -b rho`.

- (3a) `d/d rho ln T1 = 1/rho - 2bz - 4b^2 rho <= 1/rho - 2 b^2 rho <= 0` when `z >= -b rho`, `rho >= 1`, `2b^2 >= 1`.
  So for fixed z, `T1` is nonincreasing in `rho` on the admissible interval `rho >= max(1, -z/b)`.
- (3b) `z <= -b`: the smallest admissible `rho` is `-z/b`, where `T1 = |z|/b`. So `Rr <= a1 |z|/b <= |z| < G(z)`.
- (3c) `-b < z < 0`: `Rr <= a1 T1(1,z) <= b e^{-2bt}` with `t = z + b in (0,b)`. The function `b - t - b e^{-2bt}` is
  concave in t with values `0` at `t=0` and `-b e^{-2b^2}` at `t=b`, so it is `>= -b e^{-2b^2}`. And
  `kappa h(z) >= kappa h(-b) >= kappa b/(1+b^2)` (Mills ratio bound `h(-b) >= b/(1+b^2)`), which is `>= b e^{-2b^2}`
  because `(1+b^2) e^{-2b^2} <= 0.113 < kappa` for `b >= 5/4`. So `b e^{-2bt} <= b - t + kappa h(z) = G(z)`.
- (3d) `0 <= z <= 2`: `d/d rho ln T2 = 1/rho + 2bz - 4b^2 rho <= 1 + 4b - 4b^2 < 0` for `b >= 5/4`, so
  `r := T2(rho,z)/T2(1,z) <= 1`; and `T1(rho,z)/T1(1,z) = r e^{-4bz(rho-1)} <= r`. Hence
  `Rr(rho,z) <= r (a1 T1(1,z) - a2 T2(1,z)) - a3 <= max(Rr(1,z), -a3) <= max(Rr(1,z), 0)`.
  It remains to see `f(z) := G(z) - Rr(1,z) >= 0` on `[0, infinity)`: `f(u) = f'(u) = 0` (Step 1) and
  `f''(z) = G''(z) - 8 b^2 E0 sinh(2b(alpha - z))`. For `z >= alpha` this is `>= G'' > 0`. For `0 <= z < alpha`:
  `G''(z) >= G''(0) = w0 = 0.3691` and `8 b^2 E0 sinh(2b alpha) <= 4 b^2 E0 e^{2b alpha} <= 4 b^3 e^{-2b^2} <= 0.3434`
  (decreasing in b, value at 5/4). So f is convex with a double zero at u: `f >= 0`.
- (3e) `z > 2`: `Rr <= a1 T1(1,z) <= b e^{-2b^2 - 4b} < 0.01`, while `G(z) >= alpha (z-alpha)^2 > 1.1` (`G'' >= 2 alpha` beyond `alpha`).

Step 4. Let `sigma` be any stopping time not exceeding the hitting time of the floor, and `n` an integer. By (1),
Step 3 and Step 1,
`E R(sigma ^ n) - u = G(u) - E phi(sigma ^ n, B) <= G(u) - E Phi(sigma ^ n, B) = G(u) - Phi(0,u) = 0`.
`R(sigma ^ n) -> R(sigma)` almost surely (also on `{sigma = infinity}`, where `B_n/(1+n) -> 0`), dominated by
`sup_s |B_s|/(1+s)`, which is integrable. So `E R(sigma) <= u` for every admissible rule: `g(u, u+b) = 0`. ∎

(Why this Phi: it is the harmonic function "b times the probability of reaching the floor before the level alpha",
scaled so that it touches the convex loss `phi` from below exactly at the starting point. A minorant with one
exponential only gives the constant 1 instead of 2 in `E(b)`.)

### 1.4 Proof of (U): a rule with positive gain

Let `0 <= u < z1 < alpha`, `d = z1 - u`, and `sigma` = first time `B_s >= z1 sqrt(1+s)` or `B_s <= -b(1+s)`
(possibly infinite).

Step 1. As in Step 4 above, `E R(sigma) - u = G(u) - lim_n E phi(sigma ^ n, B)`. On `{sigma > n}` we have
`-b(1+n) < B_n < z1 sqrt(1+n)`, so `phi(n,B_n) <= kappa h(z1)/sqrt(1+n) + |B_n|/(1+n)`, whose expectation tends to 0.
On the curve `phi = G(z1)/rho <= G(z1)`. On the floor `phi = kappa M + b <= w0 + b` by (F4). Therefore

    gain(sigma) >= G(u) - G(z1) - (b + w0) P(floor before curve).

Step 2. Since `sqrt(1+s) <= 1 + s/2`, {floor before curve} is contained in {floor before the line `B = z1(1+s/2)`}.
With `theta = 2b + z1` and `c = e^{-2b z1 - 2b^2 - theta z1}` let `F(s,B) = e^{-2bB - 2b^2(1+s)} - c e^{theta B - theta^2 s/2}`.
`F(s,B_s)` is a martingale; `F = 0` on the line (direct substitution, using `theta^2 - z1 theta = 4b^2 + 2b z1`);
on the floor `F >= 1 - c e^{-theta b} >= 1 - e^{-4b^2}`; between the two lines `|F| <= 2`, and `F(n,B_n) -> 0` on the
event that neither line is ever hit (there `B_n = o(n)`). Optional stopping gives
`P(floor first) <= F(0,u)/(1-e^{-4b^2})`, and `F(0,u) = e^{-2b^2-2bu}(1 - e^{-(4b+z1)d}) <= (4b+z1) d e^{-2b^2-2bu}`.

Step 3. `G(u) - G(z1) = int_u^{z1} |G'| >= d |G'(z1)|` (`|G'|` is decreasing on `[0,alpha]`). So

    gain(sigma) >= d [ |G'(z1)| - (b+w0)(4b+z1) e^{-2b^2-2bu}/(1-e^{-4b^2}) ],

and as `z1 -> u` the bracket tends to the difference of the two sides of (*), which is positive. ∎

"In particular": by (F3), `u <= alpha` and `e^{-2bu} = e^{-2b alpha} e^{2b eps}`, (*) follows from
`eps(2 alpha - G'''(alpha) eps) > K e^{2b eps}`, `K = (b+w0)(4b+alpha) e^{-2b^2-2b alpha}/(1-e^{-4b^2})`. The logarithm of
(left side / right side) is concave in eps, so it suffices to check the two ends of `[(1+2/b)E(b), 0.1]`.
At `eps = 0.1`: left `= 0.1339`, right `<= 0.0653` (value at `b = 5/4`; decreasing in b). At `eps1 = (1+2/b)E(b)`:
left `= (4b^2+8b)(1 - 2.031 eps1) e^{-2b^2-2b alpha}`, right `= (4b^2 + 2.3165 b + 0.31) e^{2b eps1} e^{-2b^2-2b alpha}/(1-e^{-4b^2})`;
for `5/4 <= b <= 2`: `eps1 <= 0.0521`, `2b eps1 <= 0.131`, and `0.894(4b^2+8b) > 1.143 (4b^2+2.3165b+0.31)` on `[0.08, 4.4]`;
for `b >= 2`: `b^2 (2.031 eps1 + 2.2 b eps1 + 2e^{-4b^2}) < 0.006`, so left - right `>= (5.68 b - 0.31 - 0.08) e^{...} > 0`.
(Also checked numerically on a grid, `check2.py`: 108400 cases, no failure; in double precision that check is only
meaningful for `b <= 3`, where `eps` is above rounding level.)

### 1.5 Proof of the consequences

`g` is nondecreasing in x. By (L), `g(u, u + b1) = 0`, so `x(u) >= u + b1`. `(1+2/b)E(b)` is decreasing, so with `b2`
defined by `(1+2/b2)E(b2) = eps`, (U) gives `g(u,u+b) > 0` for all `b >= b2`: `x(u) <= u + b2`. Since
`-(ln E)' = 4b + 2alpha - 2/b >= 4b` for `b >= 5/4`: `4 b1 (b2 - b1) <= ln E(b1) - ln E(b2) = ln(1+2/b2) <= 2/b1`, i.e.
`b2 - b1 <= 1/(2 b1^2)`. Finally `(b1 + alpha/2)^2 = (1/2) ln(2/(alpha eps)) + alpha^2/4 + ln b1` gives
`b1 = sqrt((1/2)ln(1/eps)) - alpha/2 + O(ln ln(1/eps)/sqrt(ln(1/eps)))`, and `x = alpha - eps + b1 + O(1/b1^2)`. ∎

Free boundaries: the proof uses no existence or regularity of a free boundary and no boundary-point lemma. (L) is a
verification by an explicit harmonic minorant of the loss function, (U) an explicit stopping rule.

### 1.6 Numerical tests (separate programs)

- `check1.py`: `alpha`, `G(alpha) = G'(alpha) = 0`, `G''(alpha) = 2 alpha`; the inequality `Rr(rho,z) <= G(z)` of Step 3 on
  a grid of `(rho, z)` (`rho` up to 6, `z` from the floor to 8) for `b = 1.25, 1.3, 1.5, 2, 2.5, 3` and
  `eps = E(b), E(b)/2, E(b)/100`: minimum of `G - Rr` is `>= 0` up to rounding (`-1e-16` at worst), `a1/b <= 1`, `a3 > 0`.
- `solver.py`: an explicit finite-difference solver of the obstacle problem in the variables `r = -ln(1-t)`,
  `z = X/sqrt(1-t)` (it does not use Phi or the rule of (U); only the unrestricted value as terminal condition at a late
  time). Critical `eps*` at time 0 (two read-outs: square-root fit / last grid node with gain):

  | b | grid dz | eps* (solver) | E(b) (L) | threshold of (*) (U) | (1+2/b)E(b) |
  |---|---|---|---|---|---|
  | 1.25 | 0.001 | 0.0259 / 0.0268 | 0.02002 | 0.03399 | 0.0521 |
  | 1.25 | 0.002 | 0.0260 / 0.0284 | | | |
  | 1.5 | 0.001 | 0.0055 / 0.0066 | 0.004790 | 0.006991 | 0.0112 |
  | 1.0 | 0.002 | 0.0949 / 0.0981 | (0.0601; outside b >= 5/4) | 0.156 | |

  The solver's values lie between the two proved bounds. This is numerical support only.
- Heuristic constant: balancing `alpha eta^2` (cost of stopping at distance eta below the curve) against
  `4 b^2 (eps - eta) e^{-2b^2-2 alpha b}` (floor loss) gives `eps* ~ (2b^2/alpha) e^{-2b^2-2 alpha b}`, the constant proved.

---

## 2. Question 3: `k_2(p) = m`

`V(m,p)` = value of the unrestricted urn, `G(m,p,k)` = best expected gain when play must stop at fortune 0.

**Lemma 2.** `V(m-1,p) >= V(m,p)` for `m >= 1`. (Quoted in the paper from Boyce and Shepp; here is a proof.)
*Proof.* Take the urn with `m-1` minus and `p` plus balls and one extra "phantom" token. Insert the phantom at a
uniformly random position `Upos in {1..m+p}` (independent of the uniformly random order of the real balls) and read
it as a minus ball: the result is a uniformly random order of an `(m,p)` urn. Let `tau` be an optimal rule for the
`(m,p)` urn applied to this virtual sequence. The player of the real urn, who draws `Upos` himself, stops after
`tau - 1{Upos <= tau}` real draws (a randomized stopping rule: whether to continue after j real draws is decided by
the first j real balls and `Upos`). His fortune change is the virtual one plus `1{Upos <= tau} >= 0`. A randomized rule
is an average of ordinary rules, so `V(m-1,p) >= V(m,p) + P(Upos <= tau) >= V(m,p)`. ∎

**Theorem 3.** If `V(m,p) > 0` and `1 <= k <= m`, then `G(m,p,k) < V(m,p)`; more precisely
`V(m,p) - G(m,p,k) >= V(m,p) * prod_{i=0}^{k-1} (m-i)/(m+p-i) > 0`.
Together with the paper's Theorem 5 (`G(m,p,k) = V(m,p)` for `k >= m+1`) this gives `k_2 = m` for every urn in C.
*Proof.* Let `sigma` be an optimal rule of the restricted game (a finite problem), so `sigma <=` the first time the
fortune is 0. Let `D_j` = {the first j draws are minus}, `P(D_j) = prod_{i<j} (m-i)/(m+p-i) > 0` for `j <= m`. On
`D_k` the fortune is 0 after k draws, so `sigma <= k` there; let `J <= k` be the number of draws `sigma` makes along
the all-minus sequence. `{sigma = J}` depends on the first J draws only and contains that sequence, so `sigma = J` on
`D_J`, and on `D_J` the urn then holds `(m-J, p)`. Define an unrestricted rule `sigma'`: equal to `sigma` off `D_J`;
on `D_J` continue after time J with an optimal rule for the `(m-J,p)` urn. Then
`V(m,p) >= E[gain of sigma'] = G(m,p,k) + P(D_J) V(m-J,p) >= G(m,p,k) + P(D_k) V(m,p)`,
by Lemma 2 (applied J times) and `P(D_J) >= P(D_k)`. ∎

Check: `exact.py small 22` — exact integers, all `p <= 22`, all `1 <= m <= beta(p)`, all `1 <= k <= m+2`: 3813 cases,
`G < V` exactly for `k <= m`, `G = V` for `k > m`, no exception (the supplied `urn.js` reports the same in floats for `p <= 14`).

---

## 3. Question 2: the urn. OPEN, with certified numbers and a numerical law

`k(m,p)` = smallest k with `G(m,p,k) > 0`. It is nondecreasing in m (the paper's Theorem 4), so the maximum over
`(m,p) in C` is at `m = beta(p)`.

### 3.1 What was computed, and how the rounding was controlled

- `urn2.js` (doubles): every value is carried as a pair `lo <= true <= up`; each floating step is widened by
  `8.6 u (|t1|+|t2|+|t3|)` (u = 2^-53). `G > 0` is accepted only if `lo > 0`, `G = 0` only if `up` is exactly 0. The
  unrestricted values are computed in a band `-12 sqrt(n) - 10 <= m'-p' <= 1.25 sqrt(n) + 8` for all rows `n = m'+p'`,
  with rigorous bounds `[max(0,p'-m'), p']` below the band and a check that the upper bound is exactly 0 at the top
  of the band (so the cut is exact there, by monotonicity in m). The restricted game needs only the states between the
  floor and that top, so one evaluation costs about `N * k` operations.
- `urn_dd.js`: the same in double-double arithmetic (widening `2^-96`), for cases the doubles cannot decide.
- `exact.py`, `exact_compare.py` (written separately, Python integers): `C(m+p,m) V` is an integer satisfying
  `U = max(f C, U(m-1,p,f-1) + U(m,p-1,f+1))`. Confirms `beta(p)` and `k(beta(p),p)` **exactly** for every `p <= 120`
  and for `p = 317, 413, 522, 826` (no mismatch).

Results.
- Every `p` from 2 to 10000 (`out_*.csv`): `beta(p)` certified for all p; `k` certified for all p (one tie at p = 2,
  settled exactly). The supplied record list is confirmed, and it continues:

  | p | m = beta(p) | V(m,p) | k | k/sqrt(2p) | status |
  |---|---|---|---|---|---|
  | 522 | 549 | 2.886e-5 | 98 | 3.0330 | exact |
  | 826 | 860 | 2.108e-6 | 134 | **3.2969** | exact; the record for all p <= 10000 |
  | 11457 | 11584 | 1.273e-6 | 501 | 3.3097 | certified (intervals) |
  | 15345 | 15492 | 3.068e-7 | 602 | 3.4364 | certified |
  | 19329 | 19494 | 3.859e-8 | 710 | 3.6111 | certified |
  | 34348 | 34568 | 1.30e-8 | 970 | 3.7009 | certified |
  | 209855 | 210399 | 3.3e-9 | 2463 | **3.8018** | certified in double-double: G(2462) = 0, G(2463) = 3.29e-11 (doubles alone could not decide; `dd_209855.txt`) |

  Beyond 10000 only the p with a new minimum of `V(beta(p),p)` (and a few round p) were evaluated, so these are values
  of `k/sqrt(2p)`, not proved to be the records among all p. Note that 3.297 at p = 826 already exceeds the "c <= 3 for
  p from 2 to 1000" reported in the paper (if their c is `k/sqrt(2p)`).
- Typical size, all p in dyadic blocks (min / median / max of `k(beta(p),p)/sqrt(2p)`):
  `[16,32)`: 1.667 / 2.006 / 2.449; `[64,128)`: 1.895 / 2.062 / 2.714; `[256,512)`: 2.003 / 2.180 / 2.923;
  `[1024,2048)`: 2.125 / 2.287 / 3.135; `[4096,8192)`: 2.240 / 2.384 / 3.249. Round values: p = 10^4: 2.383;
  3*10^4: 2.470; 10^5: 2.580; 3*10^5: 2.657. Minimum and median both rise by about 0.05 per doubling of p.

### 3.2 The numerical law (not proved)

Let `N = m+p`, `b = (k(m,p) - (m-p))/sqrt(N)`, `V = V(beta(p),p)`. For all `50 <= p <= 10000`:

    2 b^2 + 2 alpha b - 2 ln b = ln(1/V) + c,     c in [0.87, 2.04], mean 1.52, sd 0.14;

for the urns with small V (`V < 1e-4`, 98 urns) the mean of `c` is 0.95, and for the large records it drifts down
slowly: 0.90, 0.88, 0.84, 0.87, 0.79 at p = 11457, 15345, 19329, 34348, 209855. So `c` is not exactly constant;
the data fix the law only up to this bounded, slowly varying term. This is the continuous formula of Theorem 1 with the loss `alpha eps^2 sqrt(N)` replaced by the
actual unrestricted value V: the forced stop costs about `4 c' b^2 e^{-2b^2 - 2 alpha b}` (b sqrt(N) per visit to the
floor, times the chance of about `4 b c'/sqrt(N) * e^{-2b^2-2 alpha b}` of getting there from one lattice step below the
boundary), and a gain is possible exactly when V exceeds this.

Consequences, if the law holds: `k(beta(p),p)/sqrt(2p) -> infinity` along every sequence with `V(beta(p),p) -> 0`.
Since `V(beta(p),p)` is of order `p^{-1/2}` for typical p (it is `~ alpha sqrt(N) eps^2` with `eps ~ 1/sqrt(N)`), the
typical value is `~ (1/2) sqrt(ln p)`; the observed rise of 0.05 per doubling equals the predicted
`ln 2 * (1/2)/(4b + 2 alpha - 2/b) = 0.051` at `b = 1.6`. So the answer to Question 2 is almost certainly: **not
bounded; order sqrt(ln p) for all p, not only infinitely many**, with constant about 1/2 typically (and larger on the
sparse p where `beta(p)` is barely inside C).

### 3.3 Why this is not a proof

Two things are missing. (a) A discrete version of the minorant of Section 1.3: it needs lower bounds for the
unrestricted value `V(m',p')` at lattice distance j below the boundary (convexity in m near `beta(p)` would do), and
`V` is not explicit. (b) A proof that `inf_p V(beta(p),p) = 0`; this needs `beta(p)` to within O(1), while the known
result is `beta(p) - p ~ alpha sqrt(2p)` only. A limit argument from Theorem 1 does not work directly, because a
positive discrete gain may vanish in the scaling limit. I did not prove any bound for Question 2 beyond the paper's.

---
