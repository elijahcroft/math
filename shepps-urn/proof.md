# Full proofs

Written by a Claude Opus 5.6 on 23 December 2026. Theorems 1, 2 and 7 have been read line by line by a second Claude Opus 5.6 without finding an error. Theorems 4 to 6 (the urn itself) were refereed by a Claude Fable that had worked on the question separately: no error, two places in Theorem 5 too brief (its repairs are at the end of this file). Everything about the urn rests on Shepp's limit (β(p)-p)/√(2p) → α, which is cited. Program names refer to the folder `programs`.

Used without proof (cited): Shepp's limit (1.2), (beta(p)-p)/sqrt(2p) -> alpha (Shepp 1969, as quoted in the source), and standard facts on Brownian motion and optional stopping. No regularity of any free boundary is used, and no Hopf lemma.

---

## 1. Continuous problem

### 1.1 Notation
alpha = 0.83992..., F(z) = (1-alpha^2) ∫_0^∞ e^{λz-λ²/2} dλ, q(z) = F(z) - z.

- (F1) F' = zF + (1-alpha^2), F'' = F + zF', and F, F', F'', F''' > 0 (differentiate under the integral).
- (F2) By definition of alpha, F(alpha) = alpha; so F'(alpha) = 1 and q''(alpha) = F''(alpha) = 2 alpha. As q is convex, q >= 0 on R, q = 0 only at alpha, q is decreasing on (-∞, alpha].
- (F3) On [0,∞): q'' = F'' >= F''(0) = (1-alpha^2) sqrt(π/2) =: c0 = 0.3691...
- (F4) 0 < F(-b) <= (1-alpha^2)/b for b > 0.

The bridge from u to 0 is X_t = (1-t) W_s, s = t/(1-t), W Brownian motion with W_0 = u. In the clock s: payoff Y_s = W_s/(1+s) (and 0 at s = ∞), floor X = -b is W = -b(1+s), where b = x-u. So g(u,u+b) = sup E[Y_τ] - u over stopping times τ <= τ_floor. g is nondecreasing in x (larger class of stopping times), and x(u) = sup{x : g(u,x) = 0}.

U(s,W) = (1+s)^{-1/2} F(W/sqrt(1+s)) = (1-alpha^2) ∫_0^∞ e^{μW-μ²(1+s)/2} dμ is a positive martingale, and U - Y = Q(s,W) := (1+s)^{-1/2} q(W/sqrt(1+s)) >= 0 everywhere, U(0,u) = F(u) = u + q(u).

### Theorem 1 (stopping is optimal)
Let 0 < u < alpha, b >= 3/2 and

 (S)  ( |q'(u)|/(2b) + q(u) ) e^{2b(b+u)} <= 2b.

Then g(u,u+b) = 0, that is x(u) >= u+b.

**Proof.** Put A1 = ½(|q'(u)|/(2b)+q(u)), A2 = ½(|q'(u)|/(2b)-q(u)) and

 ψ(s,W) = e^{-2b²s} f(W), f(W) = A1 e^{2b(u-W)} - A2 e^{-2b(u-W)}.

ψ is a martingale (two exponential martingales); ψ(0,u) = q(u), f'(u) = q'(u). (S) says A1 e^{2b(b+u)} <= b.

*Step 1: A2 > 0.* By convexity q(u) <= |q'(u)|(alpha-u), and |q'(u)| >= c0(alpha-u) by (F3). (S) gives |q'(u)| <= 4b² e^{-2b²}. So 2b(alpha-u) <= 8b³e^{-2b²}/c0, which decreases for b >= 0.87 and is < 0.82 at b = 3/2. Hence 2b q(u) < |q'(u)|. So f is strictly decreasing with one zero W0 > u, and f <= 0 beyond W0.

*Step 2: f <= q on [0,∞).* On [0,W0], 0 <= f(W) <= A1 e^{2bu} <= b e^{-2b²}, so f'' = 4b² f <= 4b³e^{-2b²} <= 0.151 < c0 <= q''. As f and q are tangent at u, f <= q on [0,W0]. On [W0,∞), f <= 0 <= q. Also W0 <= alpha, since otherwise f(alpha) > 0 = q(alpha).

*Step 3: ψ <= Q for W >= 0.* Clear if f(W) <= 0. Otherwise 0 <= W/sqrt(1+s) <= W < W0 <= alpha, and q is decreasing there, so Q >= (1+s)^{-1/2} q(W) >= e^{-s/2} q(W) >= e^{-2b²s} f(W) = ψ.

*Step 4: ψ <= Q for W = -y(1+s), 0 < y <= b.* Here ψ <= A1 e^{-2b²s+2bu+2by(1+s)} <= b e^{-2b(b-y)(1+s)}.
 If y >= b/2: Q >= y, and y -> b e^{-2b(b-y)} - y is convex, 0 at y = b, and b(e^{-b²}-½) < 0 at y = b/2. So ψ <= y <= Q.
 If y < b/2: Q >= (1+s)^{-1/2} q(0) = (1+s)^{-1/2} c0, ψ <= b e^{-b²(1+s)}, and sqrt(1+s) b e^{-b²(1+s)} <= b e^{-b²} <= 0.159 < c0.

*Step 5.* So Z = U - ψ is a martingale with Z >= Y >= -b up to τ_floor. For τ <= τ_floor, Fatou gives E[liminf_n Z_{τ∧n}] <= Z_0 = F(u) - q(u) = u. The liminf is >= Y_τ (on τ = ∞ because Y_n -> 0). So E[Y_τ] <= u. ∎

### Theorem 2 (playing is better)
Let 0 < u < alpha, b > 0 and

 (P)  |q'(u)| ( e^{2b(b+u)} - e^{-(2b+u)(b+u)} ) > (b+F(-b)) (4b+u).

Then g(u,u+b) > 0, that is x(u) <= u+b.

**Proof.** Let c = u+θ < alpha, and stop at the first time W = c sqrt(1+s) or W = -b(1+s) (finite a.s.). Before stopping U <= F(c), so E U(τ) = F(u) and

 gain = q(u) - E Q(τ) >= q(u) - q(c) - (b+F(-b)) π, π = P(floor first),

because Q = (1+τ)^{-1/2} q(c) <= q(c) on the curve and Q = b+(1+τ)^{-1/2}F(-b sqrt(1+τ)) <= b+F(-b) on the floor.

Let E1 = e^{-2b(W-u)-2b²s}, E2 = e^{μ(W-u)-μ²s/2}, μ = 2b+c, κ = e^{-(4b+c)θ}, M = E1 - κE2, a martingale. On the line W = c+cs/2 both terms have the same exponent, so M = 0 there and M > 0 below it. The curve c sqrt(1+s) lies below that line, so M >= 0 up to τ. On the floor E1 = e^{2b(b+u)} and E2 <= e^{-(2b+c)(b+u)}. M is bounded up to τ, so

 π ( e^{2b(b+u)} - e^{-(2b+c)(b+u)} ) <= M(0) = 1-κ <= (4b+c)θ.

By convexity q(u)-q(c) >= |q'(c)|θ. Divide the gain by θ and let θ -> 0: it is positive for small θ under (P). ∎

### Theorem 3 (exact rate)
As u -> alpha-, with b = x(u)-u and L = ln(1/(alpha-u)):

 **alpha - u = (2/alpha)(x(u)-u)² e^{-2x(u)(x(u)-u)} (1+O(1/x(u)))**,

 **x(u) = alpha/2 + sqrt( ½L + ½ln(L/alpha) + alpha²/4 ) + O(1/L)**.

In particular x(u) -> ∞ and x(u) ~ sqrt(½ ln(1/(alpha-u))). The conjecture in Remark 2 after Proposition 3 is false.

**Proof.** Let eps = alpha-u. By (F2) |q'(u)| = 2alpha·eps(1+O(eps)), q(u) = O(eps²). Let Ψ(b) = ln(2alpha·eps) + 2b(b+u) - ln(4b²); Ψ is increasing for b >= 3/2 (Ψ' = 4b+2u-2/b). With (F4), for some constant K: (S) holds if Ψ(b) <= -K(1/b+b·eps), and (P) holds if Ψ(b) >= K/b. For fixed b, Ψ(b) -> -∞ as eps -> 0, so x(u) -> ∞ by Theorem 1. By continuity of Ψ, at b = x(u)-u we get -K(1/b+b·eps) <= Ψ(b) <= K/b, and b·eps is exponentially small. This is the first formula. Then 2x(x-u) = 2(x-u/2)² - u²/2 = L + ln(2b²/alpha) + O(1/b), and b² = (L/2)(1+O(L^{-1/2})), so (x-u/2)² = ½L+½ln(L/alpha)+alpha²/4+O(L^{-1/2}). ∎

Remark. The paper's bound (3.39) gives an upper bound of order sqrt(ln(1/(alpha-u))); the true size is smaller by the factor 1/sqrt 2.

**Numerical test (not part of the proof).** cont.py solves the free boundary problem by an implicit scheme with obstacle. Value of alpha-u at which the boundary sits, for given b = B:

| b | proved: stop if alpha-u <= | solver | proved: play if alpha-u >= |
|---|---|---|---|
| 1.5 | 4.863e-3 | 5.88e-3 | 6.178e-3 |
| 1.6 | 2.491e-3 | 2.97e-3 | 3.092e-3 |
| 1.8 | 5.733e-4 | 6.74e-4 | 6.889e-4 |
| 2.0 | 1.110e-4 | 1.294e-4 | 1.304e-4 |

At b = 2.2 and 2.5 the solver agrees only up to its grid cell (3e-6). final_checks.py checked ψ <= Q on a grid for five pairs (u,b).

---

## 2. The urn: notation and lemmas

State (M,P), n = M+P balls left, S = M-P. Start (m,p), N = m+p, d = m-p. The fortune is S+b with **b = k-d**, so the floor is S = -b. Gain = S_now - d (drawing -1 lowers S and the fortune by 1). V = unrestricted gain, G = gain with the floor.

 V(M,P) = max(0, [-S + P·V(M,P-1) + M·V(M-1,P)]/n).  (R)

β(p) = max{m : V(m,p) > 0}, v(p) = V(β(p),p), k*(p) = k(β(p),p). C, c, C1, ... are absolute constants. "p large" means p >= an absolute p0.

**(L0)** fortune + V is a supermartingale, so for every stopping time τ: E[gain_τ] <= V(m,p) - E[V(state_τ)], with equality if all states before τ are in C (V > 0).

**(L1)** (a) V(M+1,P) <= V(M,P); (b) V(M,P) <= V(M,P+1) <= V(M,P)+1; (c) V(M,P) <= V(M+1,P+1); (d) V(M,P) <= V(M+1,P-1)+2; (e) G is nondecreasing in k and nonincreasing in m.
*Proof by simulation.* (a) In (M,P) insert a phantom -1 at a random place and play the optimal rule of (M+1,P) on the resulting sequence: the real gain is at least the simulated one. The real fortune is always at least the simulated one, so this also works with a floor, which gives (e) for m; more fortune allows more rules, which gives (e) for k. (b) In (M,P+1) mark a random +1 and ignore it; for the second inequality insert a phantom +1 in (M,P). (c) In (M+1,P+1) mark a random +1 and a random -1. Telling the player the marks does not change the value, since they are independent of the colour sequence. Ignore the marked balls and play the rule of (M,P); the marked balls add 0 on average by symmetry. (d) In (M+1,P-1) treat a random -1 as +1. ∎

**(L2)** Let τ be optimal in (M+1,P+1) (stop as soon as V = 0). Then
 0 <= D(M,P) := V(M+1,P+1)-V(M,P) <= [ (M-P)E τ + (n+2)V(M+1,P+1) ] / (2(M+1)(P+1)).
*Proof.* In (M,P) insert phantoms +1 and -1 at uniform random places and in random order; play τ on the simulated sequence, which is a uniform (M+1,P+1) sequence. If p' plus and m' minus balls have been drawn in the simulation at τ, the phantoms contributed on average p'/(P+1) - m'/(M+1) = [(p'+m')(M-P)+(p'-m')(n+2)]/(2(M+1)(P+1)). ∎

**(L3)** If M-P = e, 0 <= e <= A sqrt n, i ∈ {1,2}, σ_i = first time the gain is +i (n if never), then E σ_i <= C(A) sqrt n.
*Proof.* P(never) = 1-C(n,M+i)/C(n,M) <= (ie+i²)/M (reflection), contributing <= 2(ie+i²). On hitting, P(σ_i = t) = (i/t)P(gain_t = i) (hitting time theorem for exchangeable ±1 sequences), so the contribution is <= iΣ_t P(gain_t = i). For t < n, P(gain_t = i) = C(t,a)C(n-t,P-a)/C(n,P) <= C sqrt(n/(t(n-t))), as C(n,P) >= c 2^n/sqrt n; the sum is <= C sqrt n. For t = n the gain is -e < i. ∎

**(L4)** sqrt P/5 <= V(P,P) <= sqrt P for P >= 1; V(M,P) <= sqrt P for M >= P; V <= b+1+sqrt p at a floor state S = -b with P <= p.
*Proof.* V(P,P) <= E[max gain] = ½(4^P/C(2P,P)-1) <= sqrt P. Lower bound: stop at gain j: j·C(2P,P+j)/C(2P,P) >= j(1-j²/(P+1)); take j = ⌈sqrt P/2⌉ for P >= 16 (>= 0.21 sqrt P) and j = 1 for P < 16. The last claim: use (L1d) ⌈b/2⌉ times. ∎

**(L5)** If V(M+1,P) = 0 then V(M,P) <= (M+1-P)/(M+1). (From (R).)

**First entries.** p_e := min{P >= 1 : V(P+e,P) > 0}. By (L1c) V(P+e,P) > 0 iff P >= p_e, so β(p) = p+d for p_d <= p < p_{d+1}. By (1.2) p_e ~ e²/(2alpha²).

**(L6) Increments, upper bound.** Let e >= 1 be large, P comparable to e², P <= p_{e+2}+1, V(P+e,P) <= C/sqrt P. Then V(P+e,P)-V(P-1+e,P-1) <= C3/P.
*Proof.* After gain +2 the state has S = e+2 and at most P-2 plus balls, so V = 0 there; hence τ <= σ_2 and (L2), (L3) apply. ∎
It applies (i) on diagonal e for P <= p_{e+1} (for P < p_{e+1} use (L5); for P = p_{e+1} use (L2) with the V term moved to the left), and (ii) on diagonal d-1 for P <= p < p_{d+1}, because V(P+d-1,P) <= V(m-1,p) = (d+Nv)/m and v <= (d+1)/(m+1), m = β(p).

**(L7) Gaps.** p_{e+1}-p_e >= c e for e large.
*Proof.* With P = p_{e+1}, V(P+e+1,P) > 0 and V(P+e+1,P-1) = 0, so (R) gives V(P+e,P) > (e+1)/(P+e+1). This is reached from 0 in p_{e+1}-p_e+1 steps of size <= C3/p_e. ∎

**(L8) Rows.** Let B(M,P) = V(M-1,P)-V(M,P), A(M,P) = V(M,P)-V(M,P-1). For (M,P) ∈ C: M·B = S + P·A, and A(M,P) >= B(M+1,P) by (L1c), so B(M,P) >= S/M + (P/M)B(M+1,P). Consequently for every η > 0 there is κ_η > 0 such that for P large, (M*,P) ∈ C, S* = M*-P ∈ [½sqrt P, 2sqrt P], 1 <= l <= κ_η sqrt P:
 V(M*-l,P)-V(M*+1-l,P) >= (1-η)( l S*/M* + b_0 ), b_0 = V(M*,P)-V(M*+1,P) >= 0.

**(L9) Ruin martingale.** H(M,P) = C(n,P-b)/C(n,P) = Π_{l=1}^b (P-b+l)/(M+l) (0 if P < b) is a martingale, equal to 1 on the floor. H(M,P-1) = (1-b/P)H(M,P); H(M-1,P) = (1+b/M)H(M,P); H(M-1,P-1) = (1-b(S+b)/(PM))H(M,P). Write H_b = H(m,p) = C(N,m-k)/C(N,m), the probability that the floor is ever hit. For d = O(sqrt N), b <= N^{2/3}: ln H_b = -2b(b+d)/N + O(1).

All of these were tested in exact rational arithmetic on small urns (lemmas.py, incr.py), without a failure.

---

## 3. The urn: two-sided criterion

### Theorem 4 (playing is better; every m = β(p), every b >= 1, no asymptotics)
If v = V(m,p) > H_b (d+2b+1)(b+1+sqrt p) / ( (m+b+1)(1-e^{-2b²/N}) ), then G(m,p,d+b) > 0.

**Proof.** Play until the state leaves C or the floor is hit. By (L0), (L4) the gain is >= v - π(b+1+sqrt p), π = P(floor before leaving C). States with S = d+1 reached later are outside C (V <= V(m,p-1) = 0). So π <= P(S hits -b before d+1). With e = d+1, f(M,P) = [C(n,P-b)-C(n,P+b+e)]/C(n,P) is a martingale, 0 at S = e, >= 0 for S <= e. On the floor f = 1-Π_{l=1}^{b+e}(1-(2b+e)/(P+l)) >= 1-e^{-2b²/N}. And f(m,p) = H_b(1-(p-b)/(m+b+1)) = H_b(d+2b+1)/(m+b+1). Optional stopping bounds π. ∎

### Theorem 5 (stopping is optimal)
There are absolute β0, p0 such that for p >= p0, m = β(p), β0 sqrt N <= b <= p/2: if v <= b²(m+b)H_b/(Np), then G(m,p,d+b) = 0.

**Proof.** Let ψ = a(H-H*), H* = H(m-1,p-1), a = Nvp/(b(m+b)H_b) <= b. ψ is a martingale and by (L9) ψ(m-1,p) = a(b/p)H(m-1,p) = Nv/m.

*Claim: ψ <= V at every state with M <= m-1, P <= p, S >= -b.*
Given the claim, (L0) from (m-1,p) with fortune k-1 gives G(m-1,p,k-1) <= V(m-1,p)-ψ(m-1,p) = (d+Nv)/m - Nv/m = d/m. (V(m-1,p) = (d+Nv)/m by (R), since V(m,p-1) = 0.) Then in the recursion for G(m,p,k): -d + p·0 + m·(d/m) = 0, so G(m,p,k) = 0.

*Proof of the claim.* Note ψ <= bH.

**Step 1, S = -y, 0 <= y <= b.** If P < b then H = 0. Otherwise each factor of H is <= 1-(b-y)/(M+b) and M+b <= n, so H <= e^{-b(b-y)/n}.
 y >= b/2: y -> b e^{-b(b-y)/n} - y is convex, 0 at b, negative at b/2 (b²/n > 2 ln 2). So ψ <= y <= V.
 y < b/2: V(M,P) >= V(P,P) >= sqrt P/5 >= 0.14 sqrt n, and ψ <= b e^{-b²/(2n)} <= 0.09 sqrt n if b >= 2.6 sqrt n.

**Step 2, S >= d.** (M,P) is reached from (m-1,p-1) by removing pluses, then pairs; each lowers H (L9). So H <= H*, ψ <= 0.

**Step 3, S = d-j, 1 <= j <= d-1, i = p-P >= 0.** Put λ = b/p <= ½, J = ib/m, E0 = d/m (so E0 sqrt p -> alpha sqrt 2). Going from (m-1,p) by j-1 minuses and i pairs, H/H(m-1,p) <= e^{λ(j-1-J)}, hence
 ψ <= (Nv/m)(e^{λ(j-1-J)}-1+λ)/λ.  (3)
Fix η = κ = 1/20. For λ(j-1) <= κ, (3) gives ψ <= 2v(1+κ)j. Also v <= (d+1)/(m+1) <= (1+η)E0 by (L5).
*Far bound:* if j > κp/b, use ψ <= bH <= b e^{-b²/N}. Below, V >= c E0 (κp/b)² >= c' p^{3/2}/b² in this range, and b³e^{-b²/N} <= c' p^{3/2} for β0 large. So only j <= κp/b remains, once the quadratic lower bounds for V are shown (V grows with j, so they may be used at a smaller j).

 *Case A: i <= c1 sqrt p.* By (L6)(ii), V_1 := V(P+d-1,P) >= V(m-1,p)-2c1C3/sqrt p >= (1-η)E0+(N/m)v if c1 <= η/(2C3). So b_0 = V_1-V(P+d,P) >= V_1-v >= (1-η)E0+(p/m)v. (L8) with M* = P+d-1 gives for j-1 <= κ_η sqrt P
 V(M,P) >= (1-η)³ [ E0 j(j+1)/2 + (j+1)v ] >= v (1-η)³/(1+η) · (j+1)(j+2)/2 >= 3jv(1-η)³/(1+η),
 since (j+1)(j+2)/2 - 3j = (j-1)(j-2)/2 >= 0. As 2(1+κ)(1+η) = 2.205 < 3(1-η)³ = 2.572, ψ <= V. (κp/b <= κ_η sqrt P for β0 large.)

 *Case B: i > c1 sqrt p.* Then J >= 0.9 c1 β0 =: J0, large. If j <= J-λ then λ(j-1-J) <= -λ-λ² <= ln(1-λ), so ψ <= 0. Otherwise j > J-½, so i = Jm/b <= 1.5 jm/b; as j <= d this gives P >= (1-C/β0)p. Let g = c4 sqrt p bound the gaps p_{e+1}-p_e for d/2 <= e < d from below (L7), and j0 = ⌈i/g⌉ <= 1+Cj/(c4β0) <= j/4 for β0 large. Then p_{d-j0} <= p_d-j0 g <= P, so (P+d-j0,P) ∈ C, and (L8) from there gives, for l = j-j0 >= 3j/4, l <= κ_η sqrt P: V(M,P) >= 0.3 l²E0 >= 0.16 j²E0. Since ψ <= 2.3 jE0, ψ <= V when j >= 15, which holds if J0 >= 16.

The order of choice is η, κ, κ_η, C3, c1, c4, then β0, then p0. ∎

### Corollary (one formula for the critical fortune)
Let y = (k*(p)-d)/sqrt N, u = d/sqrt N, Λ = ln(1/v(p)). For p large with Λ <= N^{1/4}: 2y(y+u) = Λ+2 ln y+O(1), hence
 **k*(p)/sqrt(2p) = sqrt(Λ/2) + alpha/2 + o(1).**
*Proof.* For b >= sqrt N Theorem 4 says v > C b²H_b/N implies G > 0; Theorem 5 says v <= b²H_b/N implies G = 0. By (L9) -ln(b²H_b/N) = 2y(y+u)-2 ln y+O(1), increasing in y for y >= 1, and one unit of b changes it by o(1). Then 2(y+u/2)² = Λ+O(ln Λ), u -> alpha, N/(2p) = 1+O(p^{-1/2}). ∎

### Theorem 6 (size of v, and Question 2)
**(i)** For p = p_d+i, 1 <= i < p_{d+1}-p_d, d large: c i/p <= v(p) <= C i/p. For i = 0: 0 < v(p) <= C/p.

**(ii)** Since k(m,p) is nondecreasing in m, max over (m,p) ∈ C of k(m,p) is k*(p). For p -> ∞:
 - every p: k*(p)/sqrt(2p) >= ½ sqrt(ln p) + alpha/2 + o(1). **So the maximum is unbounded, along all p.**
 - p = p_d+i, i >= 1: k*(p)/sqrt(2p) = sqrt(½ ln(p/i)) + alpha/2 + o(1), uniformly in i.
 - Hence outside E = {p_d} the ratio k*(p)/sqrt(2p ln p) has liminf 1/2 (at p = p_{d+1}-1) and limsup 1/sqrt 2 (at p = p_d+1). E has only ~ alpha sqrt(2X) elements up to X.
 - p = p_d: k*(p)/sqrt(2p) >= sqrt(½ ln p)+alpha/2-o(1). For these p, k*(p) = O(sqrt(p ln p)) holds if and only if v(p) >= p^{-O(1)}.

**Proof of (i).** Upper bound: v is a sum of i+1 increments, each <= C3/p_d (L6)(i). The lower bound follows from

 **(L10)** D(P0+d,P0) = V(P0+1+d,P0+1)-V(P0+d,P0) >= c5/P0 for p_d <= P0 < p_{d+1}, d large.

*Proof of (L10).* For (M,P) ∈ C, M >= P >= 1, insert (R) for V(M,P) in (R) for V(M+1,P+1):
 D(M,P) >= [(P+1)D(M,P-1)+(M+1)D(M-1,P)]/(n+2) + r, r = S(1-A(M,P))/(M(n+2)),
 where 0 <= A <= 1 (L1b), so r >= 0. Moreover A(M-1,P) <= A(M,P)+S/M+D(M-1,P-1) for S >= 0, and D <= C/sqrt P for 0 <= S <= 2 sqrt P by (L2), (L4). As A = 0 at the first M outside C, A <= ½ within ε sqrt P units below the boundary (small ε). There, for S >= d/2, r >= cP0^{-3/2}.
 Iterate this along the chain that goes up (S+1) with probability (P+1)/(n+2) and down with (M+1)/(n+2), whose mean step in S is -S/(n+2). The first step is down with probability >= ½, to S = d-1; restart the clock there. Let g = c4 sqrt(P0) be the gap bound (L7), δ_t = d-S_t-t/g (so δ_0 = 1), T = first t with δ_t <= 0 or δ_t >= ε sqrt(P0) or t = t0 := ⌊εc4P0⌋. For t < T put j = d-S_t: then j > t/g, so P >= P0-t > p_d-jg >= p_{d-j}, and the state is in C. Also j <= 2ε sqrt(P0), so r >= cP0^{-3/2}. Hence D(P0+d,P0) >= cP0^{-3/2} E T, and it remains to show E T >= c sqrt(P0).
 The mean step of δ is >= -1/g, so E δ_T >= 1-E T/g. If E T >= g/2 we are done. Otherwise E δ_T >= ½, and as δ_T <= ε sqrt(P0)+1, P(δ_T >= ε sqrt(P0) or T = t0) >= 1/(4ε sqrt(P0)). Now E δ_T² <= 1+5E T (squared steps <= 4, and 2δ × mean step <= 1), so ε²P0·P(δ_T >= ε sqrt(P0)) <= 1+5E T; also t0·P(T = t0) <= E T. Adding, c P0/(4ε sqrt(P0)) <= C(1+E T), so E T >= c sqrt(P0). ∎

**Proof of (ii).** By (i), Λ = ln(p/i)+O(1) for i >= 1, and i <= C sqrt p because p_{d+1}-p_d <= C3' sqrt p by (i) and (L5). So Λ >= ½ ln p-O(1) always, with equality up to O(1) at i = p_{d+1}-p_d-1 (L7). For i = 0, Λ >= ln p-O(1). Insert this in the Corollary; for i = 0 only Theorem 5 is needed, at the b with b²H_b/N ≈ C/p. The equivalence for p = p_d follows from Theorems 4 and 5. ∎

### Consequence for Theorem 1 of the source
The source gives c(p) = sqrt(c1+½ ln p), c1 = 1.4758 (formula reconstructed from the garbled text; it reproduces their value 2.22 at p = 1000), and claims G(m,p,k) > 0 for k >= c(p) sqrt(2p), (m,p) ∈ C, p large. Since c(p) = sqrt(½ ln p)+o(1), Theorem 6 shows that this **fails for infinitely many p** (p = p_d and p_d+1): the true value is larger by alpha/2+o(1) = 0.42. The gap in their proof: the limit formula is used at m = p+alpha sqrt(2p), at distance ~1/sqrt p from the edge, below the resolution of the scaling limit. One caveat: their theorem also assumes m < p+alpha sqrt(2p). I checked this for m = β(p), all p <= 200000, but did not prove it for all p.

---

## 4. Question 3

### Theorem 7
Let (m,p) ∈ C and 0 <= k <= m. Then V(m,p)-G(m,p,k) >= [C(m,k)/C(m+p,k)]·V(m,p) > 0. For k >= m+1, G(m,p,k) = V(m,p). So k_2 = m for every (m,p) ∈ C.

**Proof.** Let τ be any stopping time that stops at fortune 0 at the latest. By (L0) E[gain_τ] <= V(m,p)-E[V(state_τ)]. Let A be the event that the first k balls are all -1; P(A) = C(m,k)/C(m+p,k) > 0 as k <= m. On A, τ <= k and the state at τ is (m-i,p) with 0 <= i <= k, where V(m-i,p) >= V(m,p) by (L1a). So E[V(state_τ)] >= P(A)V(m,p). For k >= m+1 the fortune cannot reach 0. ∎

Exact check: all p <= 12, all m <= β(p), all k <= m+2 (952 cases, no failure).

---

## 5. Computations (not proofs)

- **table.js**: k*(p) for all p <= 20000 (double precision). It finds one more record below 1000 than a first quick scan: **p = 826, m = 860, k = 134, k/sqrt(2p) = 3.2969**. The paper's sentence "c <= 3 for p from 2 to 1,000" is therefore not right (3.0330 at p = 522, 3.2969 at p = 826).
- Later records:

| p | β(p)-p | v | k* | k*/sqrt(2p) | paper's c(p) |
|---|---|---|---|---|---|
| 522 | 27 | 2.886e-5 | 98 | 3.0330 | 2.146 |
| 826 | 34 | 2.108e-6 | 134 | 3.2969 | 2.199 |
| 11457 | 127 | 1.273e-6 | 501 | 3.3097 | 2.480 |
| 15345 | 147 | 3.068e-7 | 602 | 3.4364 | 2.509 |
| 19329 | 165 | 3.859e-8 | 710 | 3.6111 | 2.532 |
| 34348 | 220 | 1.301e-8 | 970 | 3.7009 | 2.588 |

  p = 47, 522, 826: confirmed in exact integers (exact.py). p = 826, 11457, 15345, 19329, 34348: confirmed by a separate program with directed rounding (dirround.py). 34348 is the largest value among the p tested, not a proved record, since k* was not computed for all p between 20000 and 34348.
- check_disc.py, final_checks.py: the criteria of Theorems 4 and 5 are never violated for p <= 20000, although Theorem 5 is proved only for large p and b. psi.py: ψ <= V at all states for 8 values of p between 88 and 3000.
- incr.py: for 30 < p <= 20000, 0.37 <= v p/i (i >= 1) and v p/(i+1) <= 0.71.
- Smallest v(p)p^{3/2} for p <= 200000: 0.050 (p = 826), 0.083 (p = 34348), 0.104 (p = 19329); double precision.

**Guess (not proved).** At p = p_d, v(p)·p behaves like a random number in (0,C), so its smallest values up to X are about X^{-1/2}. Then v >= p^{-3/2-o(1)}, the order sqrt(ln p) holds for all p, and limsup k*(p)/sqrt(2p ln p) = sqrt 3/2.

## 6. Not covered
- An upper bound for k*(p) at p = p_d (needs a lower bound for v(p_d), an arithmetic question).
- Explicit values of β0, p0 in Theorem 5.
- Proof of β(p) < p+alpha sqrt(2p) for all p.
- The O(1/x) term in Theorem 3.
- The journal version of the paper was not read, so the wording there may differ.

## Referee's remarks on Theorem 5
1. *Far bound in Case B.* The quadratic lower bound for V is reused "at a smaller j", where the condition j > J - 1/2 may fail. Repair: j0 depends on i only, so take l' = min(j - j0, κ_η √P) and use that V does not fall when M gets smaller.
2. *b close to p/2.* There κp/b < 1; read the far bound with max(1, κp/b)². The inequality needed is then trivial.
3. The lower bound for k*(p) for every large p does not use the open point about v(p_d): it needs only v ≤ (d+1)/(m+1) from (L5), Theorem 5 and (L9).
4. The statement that Theorem 1 of the source fails for infinitely many p depends on its extra hypothesis m < p + α√(2p) at those p. This is checked for m = β(p) and all p ≤ 300,000, not proved.
