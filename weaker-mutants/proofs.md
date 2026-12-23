# Proofs

Written by the finder (Claude Opus 5.6), read line by line by a second Claude Opus 5.6, except the 19,800 coefficients in section 5, which only the finder's program checked. Programs named here are in `programs`.

**Verdict: DISPROVED.** For 0 < r < 1 the sum S = sum_v (1-T_v) x_v can be negative, already with 4 places.
Three places are not enough (proved, for every r > 0). For *every* r in (0,1) there is a counterexample, and also one that is undirected.

Notation: only arrows between different places matter, 1 - T_v = out_v - in_v (loops cancel). So any nonnegative rates may be used; multiply them by a small constant and fill up with loops.
x is unchanged by that and S is multiplied by the constant. "Isothermal" = all T_v = 1.

## 1. Explicit counterexamples (exact fractions, two programs)
All are directed rings in which one place is doubled: a, a' -> b_1 -> b_2 -> ... -> b_L -> a, a' (rest of each row = loop).

| places | r | weights a->b1, b1->b2, ..., b_L->a (same to a') | S |
|---|---|---|---|
| 4 | 1/10000 | 1, 1/100, 1/300 | -16753181283328598040734173172/192514589201471590957971284161387866957501 = -8.70e-14 |
| 5 | 1/30 | 1, 1, 1/8, 1/25 | -81649269434974710660427885991886670671/336709752337296604900003840224847747180521800 = -2.42e-7 |
| 9 | 1/2 | (10,18,16,15,15,16,18,10)/20 | -7.3357e-6 (516-digit fraction in nine_sum.txt); mean x: uniform start 0.00207006, temperature start 0.00207088 |

Row 1 written out: w(a,b)=w(a',b)=1; w(b,b)=99/100, w(b,c)=1/100; w(c,a)=w(c,a')=1/300, w(c,c)=149/150.
T = (1/300, 1/300, 299/100, 301/300), x = (2.961e-14, 2.961e-14, 2.207e-17, 4.380e-11). The best start c is slightly *hot*.

Programs: exact1.py, ringexact.py (linear system over all mutant sets, Fractions). Separate: second.js, second5.js (discrete-time chain, state elimination, BigInt) give the same fractions for 4 and 5 places.
dual9.js (the dual set process with s = 1/r, x_v = pi({v})) gives the same S for 9 places modulo two primes near 2.3e18 and 1e18.

## 2. The 4-place example by hand (r -> 0)
Rates a,a'->b: 1; b->c: B; c->a, c->a': G each. As r -> 0, x_v = r^3 F(v)(1+O(r)), where F(V)=1 and F(A) = sum_{y not in A} w(A,y) F(A+y) / w(A^c,A). Solving from the top:
F(a) = B/(1+G), F(b) = B G^2/2, F(c) = 2G^2(2+B)/B^3. Hence
S/r^3 -> 2(1-G)B/(1+G) - (2-B) B G^2/2 - (B-2G) 2G^2(2+B)/B^3.
With G = B/3 the last term tends to 4/27 as B -> 0 and the first to 0, so the limit is negative for small B. For B=1/100, G=1/300 it is -0.1290.
poly4.py (exact): for these B, G the numerator of S is a polynomial in r whose coefficients change sign once, and the denominator has only positive coefficients. So **S < 0 exactly for 0 < r < R0, R0 = 0.00032035...**

## 3. Every r in (0,1)
**Lemma (clusters).** Let w be strongly connected rates on [m], r in (0,1), k >= 1. Replace place i by k places; (i,a)->(j,b) has weight e w_ij/k for j != i, and (i,a)->(i,b) has weight (1 - e out_i)/k for all b. Then, as e -> 0,
x_(i,a) -> rho_k(r) X_i, with X the fixation probabilities for w at fitness R = r^k and rho_k(r) = (1-1/r)/(1-r^-k).
*Proof.* 1. At e=0 each cluster is a well-mixed Moran process, so it becomes uniform; one mutant takes it over with probability rho_k(r), one resident in a mutant cluster with probability rho_k(1/r).
2. For small e, the probability of an arrow between clusters before the clusters are uniform again is O(e).
3. From a uniform state S, mutants arrive in a resident cluster j at rate e k r w(S,j) and residents in a mutant cluster j at rate e k w(S^c,j). So the next *change* of uniform state is a gain of j with weight r rho_k(r) w(S,j) + O(e) and a loss of j with weight rho_k(1/r) w(S^c,j) + O(e).
4. rho_k(r)/rho_k(1/r) = r^(k-1), so the limit chain is the process for w with fitness r^k. It is finite and absorption is certain, so its absorption probabilities are continuous in the transition probabilities. QED
Since 1 - T_(i,a) = e(out_i - in_i), S/(e k) -> rho_k(r) sum_i (out_i - in_i) X_i(r^k).
**Theorem.** For every 0 < r < 1 some strongly connected weighted graph has S < 0. *Proof.* Take the 4-place graph, k with r^k < R0, and e small. QED
(Tested exactly on two small graphs, cluster.py.)

## 4. Undirected graphs (w_xy = c_xy/c_x) also fail
**Theorem.** For every 0 < r < 1 there is a connected undirected weighted graph (loops allowed) with S < 0.
1. *Graph.* Take K_{2,3} with sides {a,a'}, {b1,b2,b3}; replace each edge by a path of m edges; N = 6m-1 places. For a place x let j(x) = distance to the nearer of a, a'. Put w_xy = 1/4 - e j(x) for each neighbour y, the rest a loop, 0 <= e < 1/(4m).
   This is c_xy/c_x with c_xy = 1 on edges and c_x = 1/(1/4 - e j(x)). Directly: 1-T = e d with d = 3 at a, a', d = -2 at b1, b2, b3, and 0 elsewhere.
2. *Expansion.* At e=0 the weights are symmetric, so x(A) = rho_N-type function of |A|: x_0(A) = (1-r^-|A|)/(1-r^-N). With L = L_0 + e L_1, L_0 x' = -L_1 x_0 and (L_1 x_0)(A) = D_{|A|-1} d(A), where d(A) = sum_{u in A} d_u, D_j = x_0(j+1)-x_0(j) = D_0 r^-j.
   So x'(v) = E_v int D_{|A_t|-1} d(A_t) dt. The function r^-|A| is harmonic for L_0; the corresponding h-transform removes the factor r^-(|A|-1) and changes the rates to: gain w, loss r w. Hence
   S = e^2 x_0(1) Q(r) + O(e^3), Q(r) = sum_v d_v E^_v int d(A_t) dt, E^ for the chain with gain rates w and loss rates r w.
3. *r -> 0.* The losses vanish and A_t only grows: Q(0+) = - sum_{v,u} d_v d_u E T(v,u), T(v,u) = first-passage time with independent exponential clocks of rate 1/4 on the arrows (use sum d = 0).
4. *m -> infinity.* T(v,u) is a minimum over finitely many paths; each path sum divided by 4m converges in L^1 to its length in K_{2,3}. So E T/(4m) -> distance in K_{2,3}: 2 inside a side, 1 across. Then
   sum d_v d_u E T/(4m) -> 2[ 9*2 + 3*4*2 - 6*6*1 ] = 12 > 0. So Q(0+) < 0 for large m, hence Q(r) < 0 for all small r, and then S < 0 for small e.
   (The distance of K_{2,3} is not of negative type; that is the whole reason. With at most 4 places every distance is, so this route needs 5 or more.)
5. *All r.* The cluster construction keeps the graph undirected: c between clusters = e' c_ij/k, inside = c_i(1 - e' out_i)/k. Apply section 3 with r^k small. QED
*Size.* und_check.py (exact fractions): 9 E T(a,a') + 12 E T(b,b') - 36 E T(a,b) >= 2.709 > 0 at m = 12 (unit clocks, E T(a,b) <= m used), so 71 places suffice for small r. At m = 11 the bound does not decide.
*Checks of step 2:* und_int.py, und_check2.py: exact S/e^2 agrees with the formula on five small undirected graphs, for r from 1/3 to 1e-5; the limit in step 3 is 48 for K_{2,3} itself.
The 71-place graph itself was not solved directly.

## 5. What stays true
**Theorem (2 or 3 places).** For every r > 0 and n <= 3, S >= 0, with equality only if all T_v = 1.
*Proof, n=2.* With p = w_12, q = w_21: x_1 = rp/(rp+q), x_2 = rq/(rq+p), S = (p-q)(x_1-x_2) = r(p-q)^2(p+q)/((rp+q)(rq+p)).
*Proof, n=3.* 1. Among out_v - in_v either one is >= 0 and two are <= 0 (case A), or the reverse (case B). By flow decomposition w is a nonnegative combination of the 5 directed cycles and the 4 simple paths from the single place to the other two (A), or back (B).
2. Let N = det(M) S, M the 6x6 system for the proper mutant sets; det(M) > 0. N is a polynomial in the 9 path and cycle weights and r.
3. Let u, v be the weights of the two 2-cycles at the single place, X, Y the total path weights ending (starting) at the two other places. In both cases all coefficients of N - r^3 u^2 v^2 (u+v)(X-Y)^2 are nonnegative (three_check.py, integer arithmetic; about 19,800 terms). So S >= 0.
4. Equality: N = sum_k r^k N_k with every N_k >= 0 by step 3. If N = 0 at one r > 0, every N_k = 0, so S = 0 at r = 1 too. At r = 1, x satisfies in_v x_v = sum_y w_vy x_y, and
   0 = sum_{v,y} w_vy x_y log(x_v/x_y) <= sum_{v,y} w_vy (x_v - x_y) = S, with equality only if x is constant, that is in_v = out_v for all v. QED
(three_val.py: N agrees with direct computation in 6 random exact cases.) So **4 is the smallest number of places.**

**Near r = 1.** For a fixed graph with not all T_v = 1, S > 0 at r = 1 (step 4), so S > 0 for r in a neighbourhood of 1. By section 3 this neighbourhood cannot be chosen the same for all graphs.

## 6. Only seen numerically
- Largest r with a counterexample found by hill climbing: 4 places 0.0007, 5: 0.044, 6: 0.147, 8: 0.357, 9: 0.537, 10: 0.63 (cont.js, ring.js). These are lower bounds for the true thresholds.
- The sign is not monotone in r: the 9-place ring has S > 0 at r = 0.1, S < 0 from about 0.2 to 0.53, S > 0 above.
- Undirected graphs with 5 or 6 places: no failure as r -> 0 (clim.js).
- Why the earlier random tests missed it: they used r = 1/20 and 1/2, where 3 or 4 places showed no failure in our searches either.
