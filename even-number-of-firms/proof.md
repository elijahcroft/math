# Full proofs

Written by a Claude Fable agent on 23 December 2026. File names t1.py to t13.py refer to the folder `programs`. Section 8 was written before Sections 12 to 14, which prove one half of its conjecture.

## 1. Model and notation

n firms at x_1 <= ... <= x_n in [0,1]; clients uniform on [0,1]; a client at z using firm i pays |z - x_i| + g L_i, g > 0, L_i = share of firm i. Write

    phi_i(b) = |b - x_i| - |b - x_{i+1}|     (i = 1..n-1),

a nondecreasing function of b, equal to -(x_{i+1}-x_i) for b <= x_i, to 2b - x_i - x_{i+1} on [x_i, x_{i+1}], and to +(x_{i+1}-x_i) for b >= x_{i+1}.

**System (S).** L_i > 0, b_i = L_1+...+L_i, b_0 = 0, b_n = 1, and g (L_{i+1} - L_i) = phi_i(b_i) for i = 1..n-1.

"Regime" of index i: -1 if b_i <= x_i, 0 if x_i <= b_i <= x_{i+1}, +1 if b_i >= x_{i+1} (they overlap at ties). c_i = 2 in regime 0 and c_i = 0 otherwise (the slope of phi_i).

A firm is *single* if no other firm is at its place; a *pair* is two firms at one place. The *cell* of firm k is [b_{k-1}, b_k].

**Candidate** (n = 2m): r = g/(1+g), l_i = l_1 r^(i-1) for i <= m with l_1 + ... + l_m = 1/2, X_i = l_1 + ... + l_i, x_i = X_i for i <= m and x_{n+1-i} = 1 - X_i. So X_m = 1/2 (the middle pair), X_{i+1} - X_i = l_{i+1} = g (l_i - l_{i+1}), and (S) holds with b_i = x_i for i <= m, b_i = x_{i+1} for i >= m.

## 2. The client equilibrium

**Lemma 1.** For all places x and all g > 0: (a) (S) has exactly one solution; (b) the assignment "clients in [b_{i-1}, b_i] use firm i" is a client equilibrium; (c) every client equilibrium (any measurable assignment in which almost every client uses a cheapest firm) has the same shares L. (d) L is continuous in x, and firms at the same place have equal shares.

*Proof.* (a) Uniqueness: if (L,b), (L',b') both solve (S), put beta_i = b_i - b'_i, so beta_0 = beta_n = 0 and g(beta_{i+1} - 2 beta_i + beta_{i-1}) = phi_i(b_i) - phi_i(b'_i), which has the sign of beta_i or is 0. At a positive maximum of beta the left side is <= 0 and the right side >= 0, so both are 0 and both neighbours also attain the maximum; walking to the end gives beta_0 > 0, impossible. So beta <= 0, and by symmetry beta = 0. Existence: F(b_1..b_{n-1}) = (g/2) sum (b_i - b_{i-1})^2 + sum Psi_i(b_i) with Psi_i' = phi_i is strictly convex and coercive, and its stationarity equations are the equations of (S). Positivity: let L_min <= 0 be the least L and [k,l] a maximal run of indices where it is attained (not everything, as the sum is 1). If l < n then L_{l+1} > L_l, so phi_l(b_l) > 0, so b_l > x_l (and x_l < x_{l+1}); if k > 1 likewise b_{k-1} < x_k. As b_l - b_{k-1} = (l-k+1) L_min <= 0 we get x_l < b_l <= b_{k-1} < x_k <= x_l if 1 < k, l < n; if k = 1, 0 >= b_l > x_l >= 0; if l = n, 1 <= b_{k-1} < x_k <= 1. Contradiction each time.
(b) For z <= b_i: cost_{i+1}(z) - cost_i(z) = phi_i(b_i) - phi_i(z) >= 0, and for z >= b_i it is <= 0. For z in [b_{i-1}, b_i] and j > i, z <= b_i <= ... <= b_{j-1} gives cost_i(z) <= cost_{i+1}(z) <= ... <= cost_j(z); the same to the left.
(c) Let L, L' be the shares of two client equilibria, delta = max_i (L_i - L'_i) > 0, S the set where the maximum is attained. Passing from L to L', the prices g L_i of firms in S fall by g delta and all other prices fall by strictly less; so every client who weakly prefers S under L strictly prefers S under L'. Hence the total share of S under L' is at least that under L, contradicting L_i > L'_i on S.
(d) Uniqueness plus compactness gives continuity; phi_i = 0 if x_i = x_{i+1}. QED

So the game is: firm k chooses its place, payoff L_k(x) from (S). Tested: core.py `solve` against (S) and against the definition (check2.py, 3000 random exact instances; a separately written float Newton solver agrees).

## 3. Tools

**Lemma 2 (pieces and slopes).** Fix the places of all firms but one (the mover, at y). Then [0,1] is a finite union of closed intervals ("pieces"); on each the rank j of the mover and one regime vector are valid, and b, L are affine in y. On a piece, beta_i = d b_i / dy solves

    M beta = s,   M = g T + diag(c),   T = tridiagonal(-1, 2, -1) of size n-1,
    s = sigma_{j-1} e_{j-1} + sigma_j e_j   (terms with index 0 or n dropped),
    sigma_{j-1} = +1 if the regime at j-1 is 0 or -1 (b_{j-1} <= y), -1 if it is +1 (b_{j-1} >= y);
    sigma_j     = +1 if the regime at j is 0 or +1 (b_j >= y),     -1 if it is -1 (b_j <= y).

With G = M^(-1) and G_00 = G_nn = 0, the slope dL_j/dy = beta_j - beta_{j-1} is

    (+,+) "inside":         D_j(c) := G_jj - G_{j-1,j-1};
    (-,+) "left of its cell":  +(e_j - e_{j-1})' G (e_j - e_{j-1}) > 0;
    (+,-) "right of its cell": -(e_j - e_{j-1})' G (e_j - e_{j-1}) < 0;
    (-,-) cannot occur (it would give b_{j-1} >= y >= b_j, but L_j > 0).

*Proof.* For a fixed rank and regime vector, (S) is a linear system g(b_{i+1} - 2b_i + b_{i-1}) - c_i b_i = (affine in the places), with matrix -M, and M is positive definite; its solution is affine in y, and the regime inequalities cut out a closed interval of y. By Lemma 1 every y lies in some piece and there are finitely many. Differentiating the equations in y gives the rest (the y-derivative of phi_{j-1} is -sigma_{j-1} and that of phi_j is -sigma_j, by the three formulas for phi). QED
(Tested: t4.py, 1411 exact one-sided slopes against this formula.)

**Lemma 3 (the matrix G).** Let c in [0,2]^(n-1), M = gT + diag(c), G = M^(-1).
(a) G_ij > 0 and G_ij <= G_jj (column j solves M u = e_j; maximum principle). Also G <= (gT)^(-1) entrywise and (T^(-1))_ij = min(i,j)(n - max(i,j))/n <= n/4, so every |beta_i| in Lemma 2 is <= n/(2g).
(b) Put A_0 = 0, A_s = 1/(2 + c_s/g - A_{s-1}) and B_n = 0, B_s = 1/(2 + c_s/g - B_{s+1}). All lie in [0,1), and G_kk = 1/( g (2 + c_k/g - A_{k-1} - B_{k+1}) ). (For i < k the column u of G satisfies u_i = A_i u_{i+1}, for i > k u_i = B_i u_{i-1}; then use row k.)
(c) **Criterion.** For 2 <= k <= n-1:

    D_k(c) > 0  <=>  A_{k-2} + c_k/g  <  B_{k+1} + c_{k-1}/g      (same with = and with >).

  D_1 = G_11 > 0 and D_n = -G_{n-1,n-1} < 0 always.
  *Proof of (c).* P = 2 + c_{k-1}/g - A_{k-2} and Q = 2 + c_k/g - B_{k+1} are > 1, A_{k-1} = 1/P, B_k = 1/Q, 1/(g G_kk) = Q - 1/P, 1/(g G_{k-1,k-1}) = P - 1/Q. So D_k > 0 iff Q + 1/Q < P + 1/P iff Q < P.
(d) A_s decreases when any c grows. If all c = 0, A_s = s/(s+1). If all c = 2, A_s = R_s where R_0 = 0, R_s = 1/(2 + 2/g - R_{s-1}) ( = sinh(s t)/sinh((s+1)t), 2 cosh t = 2 + 2/g). R_s is strictly increasing in s (R_{s+1} - R_s = R_{s+1} R_s (R_s - R_{s-1})), and 0 < s/(s+1) - R_s <= 2s/g for s >= 1 (eps_s = s/(s+1) - R_s satisfies eps_s = (2/g + eps_{s-1}) (s/(s+1)) R_s). The same for B, counted from the right end: a right chain with t sites has R_t <= B <= t/(t+1).
(Tested: t4.py, 11808 random (c,g,k): sign of D_k against the criterion, exact; positivity and G_ij <= G_jj.)

**Lemma 4 (certificate).** Fix places x and a rank j. Let b~_0 <= 0, b~_n >= 1, L~_i = b~_i - b~_{i-1}, with g(L~_{i+1} - L~_i) >= phi_i(b~_i) for i < j and g(L~_{i+1} - L~_i) <= phi_i(b~_i) for i >= j. Then the true share satisfies L_j <= L~_j.
*Proof.* Suppose L_j > L~_j. If b_j >= b~_j, then inductively for i >= j: L_{i+1} = L_i + phi_i(b_i)/g >= L~_i + phi_i(b~_i)/g >= L~_{i+1} and b_{i+1} >= b~_{i+1}, strictly at the first step; so b_n > b~_n >= 1 (if j = n, then b_n = 1 = b~_n and b_{n-1} < b~_{n-1}, which is the next case). If b_j < b~_j, then b_{j-1} < b~_{j-1} and inductively for i < j: L_i = L_{i+1} - phi_i(b_i)/g >= L~_{i+1} - phi_i(b~_i)/g >= L~_i, b_{i-1} < b~_{i-1}; so b_0 < 0. Contradiction. QED (Tested: t10.py, 7132 random instances.)

## 4. What every equilibrium looks like (any g)

**Proposition 5.** In an equilibrium, for every g > 0:
(a) a single firm lies in its closed cell: b_{k-1} <= x_k <= b_k;
(b) no three firms share a place, and a pair (k,k+1) at a has b_k = a;
(c) if a single firm k has x_k < b_k, then for places just right of x_k the mover is "inside" (sigma = (+,+)) and the regime vector c+ of that piece has D_k(c+) <= 0; in that piece all beta_i > 0. Mirror: if x_k > b_{k-1}, then D_k(c-) >= 0 on the piece just left;
(d) for a pair (k,k+1) at a = b_k: when firm k+1 moves right the piece has regime 0 at index k (c+_k = 2), sigma = (+,+), all beta_i > 0, and D_{k+1}(c+) <= 0 is needed; when firm k moves left the piece has c-_k = 2, sigma = (+,+), and D_k(c-) >= 0 is needed.

*Proof.* (a) If x_k > b_k, then just left of x_k still b_{k-1} < b_k < y, so sigma = (+,-), the slope is negative, and moving left gains. Mirror for x_k < b_{k-1}.
(b) Let firms k..k+t-1 (t >= 2) sit at a. If b_{k+t-2} > a (so a < 1), move the last one right to y: by continuity b_{k+t-2} > y, so regime +1 at that index, sigma = (-,+), slope > 0: gain. If b_k < a, the first one gains by moving left. For t >= 3, b_k < b_{k+t-2}, so one of the two happens. For t = 2 both are excluded only if b_k = a.
(c) Just right of x_k, b_k > y by continuity, so sigma_k = +. If b_{k-1} < x_k then sigma_{k-1} = + by continuity. If b_{k-1} = x_k and the piece had regime +1 at k-1, then sigma = (-,+) and beta_{k-1} = -G_{k-1,k-1} + G_{k-1,k} <= 0 (Lemma 3a), so b_{k-1}(y) <= x_k < y, contradicting regime +1. So sigma = (+,+), the slope is D_k(c+), and beta = G(e_{k-1} + e_k) > 0.
(d) Firm k+1 at y = a + t. b_{k+1} > y by continuity, so sigma_{k+1} = +. If the piece had regime +1 at k, then sigma_k = -, beta_k = -G_kk + G_{k,k+1} <= 0, so b_k(y) <= a < y: contradiction. If it had regime -1 at k, then sigma_k = +, beta = G(e_k + e_{k+1}) > 0, so b_k(y) > a: contradiction. So regime 0. The other half is the mirror image. QED
(Tested: t5.py, 4000 random exact configurations: 3487 outside-cell cases, 2845 pair cases, 447 groups of three or more; the predicted move always gains.)

**Lemma 6 (steps of the induction).** Suppose firms 1..k-1 are single with x_i = b_i (nothing is assumed if k = 1).
(S) If firm k is single, x_k < b_k and 2k <= n, firm k gains by moving right.
(P) If (k,k+1) is a pair at b_k and 2k <= n-2, firm k+1 gains by moving right.

*Proof.* (S) By Prop. 5(c) the mover is inside and all beta_i > 0. For i <= k-1, b_i = x_i moves to the right of x_i and stays left of the next firm: regime 0, c+_i = 2. If k = 1, D_1 > 0. If k >= 2: A_{k-2} = R_{k-2}, c+_{k-1} = 2, c+_k <= 2, and B_{k+1} >= R_{n-1-k} > R_{k-2} because n-1-k > k-2. So A_{k-2} + c_k/g < B_{k+1} + c_{k-1}/g, D_k(c+) > 0: gain.
(P) By Prop. 5(d), c+_k = 2, all beta_i > 0, so c+_i = 2 for i <= k-1 as before. For rank K = k+1: A_{K-2} = R_{k-1}, c_{K-1} = 2, c_K <= 2, B_{K+1} >= R_{n-2-k} > R_{k-1} because n-2-k > k-1. So D_{k+1}(c+) > 0: gain. QED
(Tested: t6.py, 246 + 197 random exact instances built to satisfy the hypotheses, g from 1/80 to 400.)

## 5. Uniqueness for even n, non-existence for odd n (every g)

Applying Lemma 6 for k = 1, 2, ...: as long as 2k <= n-2, firm k is not in a pair with k-1 (that one is single), not in a pair with k+1 (P), so it is single, and x_k = b_k by Prop. 5(a) and (S). By the reflection x -> 1-x the same holds from the right, with "x_k = b_{k-1}".

**Theorem A (n = 2m even, every g > 0).** Every equilibrium is the candidate.
*Proof.* n = 2 : by Prop. 5 and (S) the two firms cannot both be single (firm 1 single gives x_1 = b_1, firm 2 single gives x_2 = b_1), so they form a pair at b_1, and L_1 = L_2 gives 1/2. Let m >= 2. Firms 1..m-1 are single with x_k = b_k; firms m+2..n are single with x_k = b_{k-1}. Firm m is single or paired with m+1 (not with m-1). If it is single, (S) (2m <= n) gives x_m = b_m; then firm m+1 is single (it cannot pair with m+2 by the mirror of (P)), so x_{m+1} = b_m = x_m: not single. Hence (m,m+1) is a pair, at b_m by Prop. 5(b). Now for i < m: phi_i(b_i) = -(x_{i+1} - x_i) = -L_{i+1}, so L_{i+1} = r L_i; the same on the right; L_m = L_{m+1} makes the two halves mirror images. This is the candidate. QED

**Theorem B (n = 2q-1 odd, n >= 3, every g > 0).** There is no equilibrium.
*Proof.* Firms 1..q-2 are single with x_k = b_k, firms q+2..n single with x_k = b_{k-1}. Firm q-1 is single (then x_{q-1} = b_{q-1} by (S), as 2(q-1) <= n) or paired with q; firm q+1 is single (then x_{q+1} = b_q) or paired with q. Three cases (both pairs at once would be three firms at one place):

(a) *All single.* Then firm q lies strictly inside its cell [x_{q-1}, x_{q+1}]. Move it right: inside, all beta_i > 0. For i <= q-1, b_i = x_i moves right: regime 0, c+_i = 2. For i >= q, b_i = x_{i+1} moves right past x_{i+1}: regime +1, c+_i = 0. Criterion: A_{q-2} + c_q/g = R_{q-2} + 0 < (q-2)/(q-1) + 2/g = B_{q+1} + c_{q-1}/g (the right chain has n-1-q = q-2 free sites). So D_q(c+) > 0: firm q gains.

(b) *Pair (q,q+1)*, at b_q; firm q-1 is single with x_{q-1} = b_{q-1}. Move firm q left. By Prop. 5(d) (mirror) the mover is inside, c-_q = 2, and all b_i decrease. For i <= q-1, b_i = x_i falls below x_i: regime -1, c-_i = 0. For i >= q+1, b_i = x_{i+1} falls below x_{i+1}: regime 0, c-_i = 2. Criterion: A_{q-2} + c_q/g = (q-2)/(q-1) + 2/g > R_{q-2} + 0 = B_{q+1} + c_{q-1}/g. So D_q(c-) < 0: moving left raises the share of firm q.

(c) *Pair (q-1,q)*: mirror image of (b). QED
(Tested: t5.py builds families (a) and (b) exactly for n = 3,5,7,9 and g from 1/50 to 5000, 96 instances; the predicted move gains every time. t9.py: 400 random configurations, n = 3..6: all have a profitable move; best-reply dynamics reach the candidate for (n,g) = (4,12), (6,40) and do not settle for (3,5), (4,3), (5,40), (6,20).)

## 6. Even n and small g: the candidate fails (so no equilibrium)

**Theorem C.** Let n = 2m >= 4. In the candidate, the slope of the share of firm m when it moves left is D_m(c-) with c-_i = 0 (i <= m-1), c-_i = 2 (i >= m), and

    D_m(c-) < 0   <=>   (m-2)/(m-1) + 2/g > R_{m-1}(g).

Let g_loc(n) be the root of (m-2)/(m-1) + 2/g = R_{m-1}(g) (left side decreasing, right side increasing in g). For g < g_loc(n) firm m gains by moving a little to the left, so by Theorem A there is **no equilibrium at all**. Since R_{m-1} < (m-1)/m, this covers every g <= 2m(m-1) = n(n-2)/2. For n = 4: g_loc = 2 + 2 sqrt 2 = 4.83.
*Proof.* As in case (b) above: Prop. 5(d) gives regime 0 at the pair index and all b_i decreasing; b_i = x_i (i < m) goes to regime -1, b_i = x_{i+1} (i > m) to regime 0. Then A_{m-2} = (m-2)/(m-1), c_m = 2, B_{m+1} = R_{m-1} (m-1 sites), c_{m-1} = 0, and Lemma 3(c). QED
(Tested: t8.py, n = 4..18: the exact slope changes sign between 0.999 g_loc and 1.001 g_loc.)

## 7. Even n and large g: the candidate is an equilibrium

**Theorem D.** For every even n and every g >= 6 n^4 the candidate is an equilibrium. (n = 2: for every g.)

By symmetry take the mover k <= m, at y; "gain" = (new share) - l_k.

**Step 1 (n = 2).** x = (y, 1/2), y < 1/2. If b_1 >= 1/2 then g(L_2 - L_1) <= 0 but phi_1(b_1) = 1/2 - y > 0. So L_1 = b_1 < 1/2.

**Step 2 (to the right, inside the own slot; any g).** Let k < m and X_k <= y <= X_{k+1}. Take as certificate the old cells b~_i = (old b_i), rank j = k. For i < k-1 and i > k the relations are the old equalities. At i = k-1: phi(X_{k-1}; X_{k-1}, y) = -(y - X_{k-1}) <= -(X_k - X_{k-1}) = g(l_k - l_{k-1}). At i = k: phi(X_k; y, X_{k+1}) = -(X_{k+1} - y) >= -(X_{k+1} - X_k) = g(l_{k+1} - l_k). Lemma 4: new share <= l_k. For k = m, moving right of 1/2 is the mirror image of moving left (the two middle firms are interchangeable).

**Step 3 (to the left, inside the own slot; g > n^2(n-2)/4).** Let X_{k-1} <= y < X_k (X_0 = 0); the mover keeps rank k. (i) h(y) = y - b_k(y) has slope 1 - beta_k >= 1 - n/(2g) > 0 and h(X_k) = 0, so b_k(y) > y: the case (+,-) does not occur. (ii) On (-,+) pieces the slope is > 0. (iii) On (+,+) pieces the slope is D_k(c) for some c in {0,2}^(n-1), and D_k(c) > 0 for all c: k = 1 is clear; for k >= 2, A_{k-2} <= (k-2)/(k-1), c_k/g <= 2/g, B_{k+1} >= R_{n-1-k} >= R_{k-1} >= (k-1)/k - 2(k-1)/g, and (k-2)/(k-1) + 2/g < (k-1)/k - 2(k-1)/g iff g > 2k^2(k-1), true as k <= m. So the share is strictly increasing on [X_{k-1}, X_k]: no gain.

**Step 4 (first-order game).** For any places z (sorted) put e_i = g(L_i - L_{i+1}) = -phi_i(b_i) and e0_i = -phi_i(i/n). From sum L = 1,

    g L_j - g/n = sum_i c_i^(j) e_i,   c_i^(j) = 1 - i/n (i >= j),  -i/n (i < j),

and define d_j(z) = sum_i c_i^(j) e0_i. Since |L_{i+1} - L_i| <= (z_{i+1} - z_i)/g, all shares lie within 1/g of 1/n, so |b_i - i/n| <= min(i, n-i)/g, |e_i - e0_i| <= 2 min(i,n-i)/g, and

    | g (L_j - 1/n) - d_j(z) | <= (2/g) sum_i min(i,n-i) = n^2/(2g).                (E1)

d_j, as a function of the place of the firm it follows and of the others, is continuous (two firms that meet have equal d) and piecewise linear with every partial slope at most 2 in absolute value. The candidate places differ from the limit places (i/n for i <= m, (i-1)/n for i > m) by at most min(i,n-i)/g each, in total at most m(m+1)/g. Hence, with Gamma(y) := the gain of the mover in the first-order game played on the limit places,

    | g * gain(y) - Gamma(y) | <= 2 * n^2/(2g) + 2 * 2m(m+1)/g <= 3 n^2 / g.              (E2)

(Tested: t9.py, n = 4..10, three values of g, all k, 6n+1 places: (E2) holds, worst ratio 0.03.)

**Step 5 (formulas for Gamma).** Units 1/n: the other firms sit at 1,...,n-1 with m doubled and k removed; d_k(old) = ((m+1)/2 - k)/n. Writing E_i = n e0_i = |i - z_{i+1}| - |i - z_i| and comparing with the old values (1 for i < m, 0 for i = m, -1 for i > m) one finds, with Y = n y:

* Y in [j-1, j], 1 <= j <= k, s = Y - (j-1) (changes: E_{j-1}: s-1; E_j: s-2 if j < k, -(1-s) if j = k; E_i: -2 for j < i < k; E_k: -1 if j < k):
  n Gamma = -(1-s)(1 - (2j-1)/n) - (k-j)(1 - (k+j)/n).
* Y in [k, m] (k < m) (changes E_{k-1}: +1, E_{i-1}: s-1, E_i: -s, or +s, -s in the first cell): n Gamma = -(Y - k)(1 - 1/n).
* Y in [m, m+1] (k < m), s = Y - m: n Gamma = -s/n - (m-k)(1 - 1/n).
* Y in [i, i+1], m+1 <= i <= n-1 (k < m), s = Y - i: n Gamma = -s(2i+1-n)/n + i(n-i)/n - 3n/4 + k(1 - 1/n) + 1/2 <= -1.
* k = m and Y > m: Gamma(y) = Gamma(1-y).

Consequently Gamma(y) <= -1/n^2 whenever y is not in the open interval ((k-1)/n, (k+1)/n), and Gamma(y) = -(1-s)(1 - (2k-1)/n)/n for y = (k-1+s)/n.
(These are finite sums; checked exactly by t7.py against a direct evaluation for all even n <= 30, all k, 4n+1 places each: 10040 cases.)

**Step 6 (outside the own slot).** Let g >= 6n^4. X_i >= i/n for i <= m (the l_i decrease), and X_i <= i/n + i/g. If y > X_{k+1} then y > (k+1)/n and Gamma <= -1/n^2. If y < X_{k-1}: either y <= (k-1)/n and Gamma <= -1/n^2, or y = (k-1+s)/n with s <= n(k-1)/g <= 1/2 and Gamma <= -(1/2)(1/n)(1/n). By (E2), g * gain <= -1/(2n^2) + 3n^2/g < 0.

Steps 2, 3, 6 cover all y. QED

## 8. The exact threshold (derived, then checked by exact computation; not proved)

The move that decides is: firm m hops just to the left of firm m-1. Assume at the best such place the regimes are: firms 1..m-2 in regime -1 (their shares all drop by the same tau), the mover at the right end of its cell (y = b_{m-1}), firm m-1 next, and regime 0 from there on. With eta = X_{m-1} - y, the left part gives new share = l_{m-1} - eta (g-m+2)/(g(m-1)); on the right, the shortfalls R_i = (old b_i) - b_i satisfy R_{i+1} - (2 + 2/g) R_i + R_{i-1} = 0, R_n = 0, so R_i = C sinh((n-i)t). Eliminating gives:

    gain <= 0   <=>   (m-1)(g+1) [ g (1 - R_{m-1}(g)) + 2 ]  <=  g (g - 2m + 3).            (*)

**Conjecture.** For even n >= 4 the candidate is an equilibrium exactly when g >= g*(n), the root of (*) with equality.
* n = 4: g^2 - 8g - 4 = 0, g*(4) = 4 + 2 sqrt 5 = 8.4721.
* n = 6: g^4 - 27 g^3 - 84 g^2 - 68 g - 16 = 0, g*(6) = 29.8873.
* g*(8) = 67.7642, g*(10) = 126.0738, g*(12) = 208.8048, g*(14) = 319.9508, g*(16) = 463.5080, g*(18) = 643.4737; g*(n) = n^3/12 + O(n^2). Also g_loc(n) = 4.83, 18.04, 43.66, 85.67, ... < g*(n).

Computed (exact fractions, best replies by walking all breakpoints, t8.py): for n = 4, 6, ..., 18 the largest gain over all firms and all places is exactly 0 at g = g* + 10^-6, 1.01 g*, 1.5 g*, 4 g*, 30 g*, 6n^4, 10^9, and positive at g* - 10^-6 (firm m to just left of firm m-1), 0.9 g*, (g*+g_loc)/2, 1.01 g_loc. An earlier bisection on the largest gain (t2.py, n = 4..12), which does not use (*), gives the same numbers. A grid check that uses only the solver (t11.py, n <= 12) agrees.

So for n <= 18 the picture is: no equilibrium for g < g*(n) (proved for g < g_loc(n); sample points in between), exactly one for g >= g*(n) (uniqueness proved; existence proved for g >= 6n^4, sample points in between).

## 9 to 11. Notation for the exact limit

n = 2m, l_i and X_i as in the stable placement, R_0 = 0, R_s = 1/(2 + 2/g - R_{s-1}), and

    omega(g) = g (1 - R_{m-1}(g)) + 2 = g (1/R_m(g) - 1),
    H(g) = g (g - 2m + 3) - (m-1)(g+1) omega(g).

Inequality (*) of Section 8 is H(g) >= 0.

## 12. Below g*(n) the hop gains

**Lemma 7.** (a) omega is concave on g > 0, with omega(g) -> 2 as g -> 0. (b) H(g)/(g+1) is convex, tends to -2(m-1) < 0 as g -> 0 and to +infinity as g -> infinity; so H has exactly one positive root g*(n), H < 0 on (0, g*(n)) and H > 0 beyond. (c) H(g_loc(n)) < 0, so g_loc(n) < g*(n).

*Proof.* (a) Let N = gT + 2I of size m (T tridiagonal (-1,2,-1)). By Lemma 3(b) with all c = 2, (N^(-1))_mm = 1/(g(2 + 2/g - R_{m-1})) = R_m/g. So omega(g) = 1/(N^(-1))_mm - g = min{ x'(gT + 2I)x : x_m = 1 } - g, a minimum of functions that are affine in g: concave. As g -> 0, R_m -> 0 like g/2, so g/R_m - g -> 2.
(b) H/(g+1) = g - (2m-2) + (2m-2)/(g+1) - (m-1) omega(g): convex plus convex. At g -> 0 it tends to 0 - (m-1)*2. For large g, omega(g) <= g/m + 2 + 2(m-1) (Lemma 3(d): 1 - R_{m-1} <= 1/m + 2(m-1)/g), so H/(g+1) >= g(1 - (m-1)/m) - const -> infinity. A convex function that starts negative and tends to +infinity has one root and changes sign once.
(c) At g = g_loc, R_{m-1} = (m-2)/(m-1) + 2/g, hence omega = g/(m-1) and H = g(g-2m+3) - (g+1)g = -2(m-1)g < 0. QED
(Tested: t12.py, m = 2..15: second differences of H/(g+1) on 146 sample points, one sign change, H(g_loc) < 0.)

**Theorem E.** Let n = 2m >= 4 and g > m-2. Move firm m to y = X_{m-1} - eta, where with kappa = (g-m+2)/(g(m-1)) > 0, Omega = (1+1/g) omega + 1, Den = kappa (g + omega) + Omega:

    eta = l_m (2 + omega/g)/Den,     new share of the mover = l_m + Delta,     Delta = l_m (Omega/g - kappa)/Den.

Delta > 0 exactly when (m-1)(g+1) omega > g(g-2m+3), i.e. when H(g) < 0. Consequently, for every g < g*(n) the candidate is not an equilibrium, and by Theorem A **there is no equilibrium at all for g < g*(n)**. (For g <= m-2 use Theorem C: m-2 < n(n-2)/2.)

*Proof.* We write down the client equilibrium after the move and check (S); by Lemma 1(a) (whose uniqueness proof does not use positivity) it is the solution.
Places in order: X_1, ..., X_{m-2}, y, X_{m-1}, 1/2, 1 - X_{m-1}, ..., 1 - X_1. Put tau = eta (1 + 1/g)/(m-1), W_m = l_m (kappa + 2 + 1/g)/Den, and W_i = W_m s_{n-i}/s_m for m <= i <= n, where s_0 = 0, s_1 = 1, s_{t+1} = (2 + 2/g) s_t - s_{t-1} (so s_t > 0 increases and s_t/s_{t+1} = R_t, W_n = 0, W_{m+1} = R_{m-1} W_m). Shares:

    firms 1..m-2:  l_i - tau;    mover: lambda = l_m + Delta;    firm m-1: lambda - eta/g;
    old firm i >= m+1:  l_{n+1-i} + W_{i-1} - W_i.

Boundaries: b_i = X_i - i tau (i <= m-2); b_{m-1} = y; b_i = (old b_i) - W_i for i >= m (old b_m = 1/2, old b_i = place of firm i+1).
The three numbers eta, Delta, W_m were obtained by solving the linear equations
(E1) Delta = l_m/g - eta kappa, (E2) W_m = -Delta + eta(1 + 1/g), (E3) W_m omega = l_m + g Delta - eta;
indeed (E1) gives Delta, then eta = (l_m/g - Delta)/kappa = l_m(2 + omega/g)/Den, then the numerator of -Delta + eta(1+1/g) is kappa + 2 + 1/g, and (E3) holds by substitution.
Check of (S):
* b_{m-1} = y: X_{m-2} - (m-2)tau + lambda = X_{m-1} - eta is, with lambda from the next line, (m-1)tau = eta(1+1/g). b_m = y + lambda - eta/g = 1/2 - W_m is (E2). b_n = 1 as W_n = 0.
* i <= m-3: b_i <= X_i (tau >= 0), phi_i is the old value and share differences are the old ones.
* i = m-2: b <= X_{m-2}, phi = -(y - X_{m-2}) = -(l_{m-1} - eta); the equation g(lambda - l_{m-2} + tau) = -(l_{m-1} - eta) reads lambda = l_{m-1} - tau + eta/g, which with tau as above is (E1).
* i = m-1: b = y, phi = -eta: the share of firm m-1 is lambda - eta/g.
* i = m (between X_{m-1} and 1/2), regime 0: phi = l_m - 2W_m; the equation g(l_m + W_m - W_{m+1} - lambda + eta/g) = l_m - 2W_m is (E3), because W_m - W_{m+1} = (1 - R_{m-1}) W_m.
* i >= m+1, regime 0: phi = (old value) - 2W_i, and the equation becomes g(W_{i+1} - 2W_i + W_{i-1}) = 2W_i, which is the recursion of s.
Regimes are as claimed provided: tau >= 0 and 0 <= eta <= l_{m-1} (the mover is between firms m-2 and m-1, boundaries left of the firms on the left), and 0 <= W_i <= (gap between the two firms at index i) for i >= m. Now eta > 0 and W_m > 0 since kappa, omega, Den > 0. eta <= l_{m-1} = l_m(1+1/g): because (1+1/g) Den >= Omega >= omega + 1 + omega/g >= 2 + omega/g (omega >= 2). W_m <= l_m: because Den >= kappa + Omega (as g + omega >= 1) and Omega >= 2 + 1/g. For i > m: 0 <= W_i <= W_m <= l_m <= l_{n+1-i} = gap at index i. For m = 2 there are no firms on the left and the same formulas hold (kappa = 1).
Finally Delta > 0 iff Omega/g > kappa iff (g+1) omega + g > g(g-m+2)/(m-1) iff H(g) < 0. QED
(Tested: t12.py, n = 4..20, 144 pairs (n,g) with g from m-2+1/7 to 10^6: the explicit shares equal the exact solver's output, and sign(Delta) = -sign(H).)

**Corollary.** For even n >= 4: no equilibrium for g < g*(n); exactly one (the candidate) for g >= 6n^4. g*(4) = 4 + 2 sqrt 5; g*(n) = n^3/12 + O(n^2).

## 13. Above g*(n): the part that is proved

**Proposition 8.** Let n = 2m >= 4 and g > g_loc(n).
(a) Firm k <= m cannot gain by any place inside its own slot [X_{k-1}, X_{k+1}] (for k = m: [X_{m-1}, 1 - X_{m-1}]).
(b) Over all places y in the slot [X_{m-2}, X_{m-1}] (X_0 = 0), the largest share of firm m is l_m + Delta of Theorem E, attained at y* = X_{m-1} - eta. So firm m gains somewhere in that slot if and only if H(g) < 0, i.e. g < g*(n).

*Proof.* For g > g_loc(n): g > n/2, and D_k(c) > 0 for every c in {0,2}^(n-1) and every k <= m. Indeed by Lemma 3(c),(d) the worst case is A_{k-2} = (k-2)/(k-1), c_k = 2, c_{k-1} = 0, B_{k+1} = R_{n-1-k}; (k-2)/(k-1) increases with k and R_{n-1-k} decreases with k, so k = m is the worst, and there the condition (m-2)/(m-1) + 2/g < R_{m-1}(g) is g > g_loc(n).
(a) Steps 2 and 3 of Section 7 used only these two facts.
(b) To the right of y*: take the exact solution at y* (Theorem E) as certificate in Lemma 4 for the mover at y in [y*, X_{m-1}], rank m-1. Only two relations change: at index m-2, phi = -(y - X_{m-2}) <= -(y* - X_{m-2}) (the ">=" side); at index m-1, phi(y*; y, X_{m-1}) = -(X_{m-1} - y) >= -eta (the "<=" side). So the share is <= l_m + Delta. To the left of y*: h(y) = y - b_{m-1}(y) has slope >= 1 - n/(2g) > 0 and h(y*) = 0, so the mover is never to the right of its cell; hence on every piece the slope is positive (Lemma 2, with D_{m-1}(c) > 0), and the share increases up to y*. QED
(Tested: t12.py, n = 4..12, six values of g on both sides of g*(n): the maximum over 301 places of the slot never exceeds l_m + Delta and the share at y* equals it.)

So the only thing missing for "equilibrium iff g >= g*(n)" is:

**Open step.** For g*(n) <= g < 6n^4, firm k <= m does not gain in any slot other than its own, except that for (k, slot) = (m, m-1) this is Proposition 8(b).

## 14. What is missing, and what was computed

*Why it stalls.* For a target slot j the natural proof is the one of Proposition 8(b): the share is largest where the mover sits at the right end of its cell (j <= m), the firms on its left are all in regime -1, and the share there is (y - sum_{i<j} (y - X_i)/g)/j; a gain is possible iff that best place lies to the right of y_c = X_j - j(X_k - X_j)/(g-j+1). Deciding this needs the exact solution of the chain to the right of the mover: firms j..k-1 (each pushed one slot to the right, regime 0 with a forcing term), then firms k+1..m, then the right half. For (k,j) = (m,m-1) that chain is one firm plus a homogeneous recursion, which is why (*) is explicit. For general (k,j) the chain has two or three blocks with different recursions, and I did not find a closed form or a comparison that shows (m,m-1) is the binding case. To first order the margins are (k-j)(n-k-j)/(n^2 g) against second-order terms of size about n/g^2, so (m,m-1) is binding at leading order, but a proof must control the second-order terms exactly, not in absolute value.
*Why no C n^3 from the method of Section 7.* There the exact gain is compared with the first-order gain using |error| <= 3n^2/g against a margin 1/(2n^2). The margin 1/n^2 is real (it is attained near (m,m-1)), and the second-order terms really are of size n^2/g in absolute value before cancellation; n^3 only comes out after the cancellation that the exact chain solution gives. So any bound better than n^4 needs the same missing step.

*Computed (exact arithmetic).* t13.py: for n = 4, 6, 8, 10, 12 and 31 values of g spread geometrically between g*(n) and 6n^4, no firm has a profitable move from the candidate (best replies by walking all breakpoints). t8.py: the same for n <= 18 at g* + 10^-6, 1.01 g*, 1.5 g*, 4 g*, 30 g*, 6n^4, 10^9. No violation was ever found for g >= g*(n).

**Conjecture (unchanged).** For even n >= 4 an equilibrium exists if and only if g >= g*(n). "Only if" is now Theorem E; "if" is proved for g >= 6n^4 and for the two families of moves in Proposition 8.

New files: t12.py (Lemma 7, Theorem E, Proposition 8), t13.py and t13.txt (denser sample of g).
