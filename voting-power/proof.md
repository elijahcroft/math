# Proof: the Shapley-Shubik index differs from the weights by order sqrt(D/min(q,1-q))

By an AI agent (Claude Opus). Sections 0 to 5 (Theorems 1 and 2) were followed line by line by a second model, Section 6 (Theorems 3 and 4) not yet. The programs named in Section 7 are in [numerics](numerics); `cond.py`, `t1.py` and `t2.py` are not included.

Weights w_1,...,w_n > 0, sum 1, D = max w_i, quota q in (0,1), a set wins iff its weight is >= q.
SSI_i = probability that i is pivotal in a random order, E = sum_i |SSI_i - w_i|, p = min(q,1-q).
C, c are positive absolute constants which may change from line to line (not computed).

**Theorem 1 (upper bound).** E <= C sqrt(D/p) for all n, w, q.
**Theorem 2 (sharpness, for every quota).** For every q in (0,1) and 0 < D <= p there are weights with largest weight at most D
and E >= c sqrt(D/p). For q = 1/2 one can have E/sqrt(D) -> sqrt(8/pi) = 1.5957... as D -> 0.
**Theorem 3 (order D, lattice condition).** Let w_i = a_i/W with positive integers a_i, L = max a_i, W = sum a_i (so D = L/W).
If sum_i sin^2(theta a_i/2) >= (64/p) log W for all theta in [1/(40L), pi], then E <= C D/p.
Corollary: this holds if for every prime r <= L at least C L^2 log(W)/p voters have a_i not divisible by r.
**Theorem 4 (order D, bounded integer weights).** If the weights are integers <= L up to a common factor and q in [delta,1-delta], then
E <= C(L,delta) D. No other condition is needed.

## 0. Set-up

*Reductions.* If D > p, then E <= 2 <= 2 sqrt(D/p); so let D <= p. If q > 1/2, reverse the order: i is pivotal for q iff the weight P'
before i in the reversed order satisfies P' <= 1-q < P'+w_i. Subset sums are finitely many, so this is the game with quota 1-q+eps, eps>0
small, "wins iff >=". So let q <= 1/2, p = q, D <= q.

*Clock.* U_1..U_n independent uniform on [0,1], S(t) = sum_i w_i 1(U_i<=t), S^(i) the same sum without i. The order of the U_i is a
random order, so SSI_i = int_0^1 I_i(t) dt, I_i(t) = P(S^(i)(t) < q <= S^(i)(t)+w_i).

*Functionals.* a0 = q/4, b0 = 7q/4 (so 1-b0 >= 1/8). eta: Lipschitz on [0,1], zero outside (a0,b0); ||eta||_* = ||eta||_oo + q||eta'||_oo.
Since 0<=t<=1 and q<=1: ||t^j eta||_* <= (j+1)||eta||_*. For bounded K:
  V_i^eta[K](x) = int eta(t) E[ K(x-S^(i)(t)) - K(x-w_i-S^(i)(t)) ] dt,    W_eta[K](x) = int eta(t) E K(x-S(t)) dt.
beta: trapezoid, 1 on [q/2,3q/2], 0 outside (a0,b0); ||beta||_* <= 5.

(0.1) sum_i |SSI_i - V_i^beta[1_{>0}](q)| <= 2 exp(-cq/D). Indeed I_i>=0 and sum_i I_i(t) = -d/dt P(S(t)<q), so the sum is at most
P(S(q/2)>=q) + P(S(3q/2)<q); Chernoff for independent summands in [0,D].

(0.2) *Sum rule.* d/dt E K(x-S(t)) = -sum_i E[K(x-S^(i)(t)) - K(x-w_i-S^(i)(t))], hence sum_i V_i^eta[K](x) = int eta'(t) E K(x-S(t)) dt.

(0.3) *Martingale form.* With h_i(t) = (1/t)( 1(U_i>t)/(1-t) - 1 ): V_i^eta[K](x) = E int eta(t) K(x-S(t)) h_i(t) dt.
(h_i = 1/(1-t) if U_i>t, and -1/t if U_i<=t.) t h_i(t) is a mean-zero martingale with variance t/(1-t).

*Kernels.* Fix an even real Schwartz function phi with Fourier transform supported in [-1,1] and equal to 1 on [-1/2,1/2].
phi_l(y) = phi(y/l)/l, K_l(y) = int_{-oo}^y phi_l, K_0 = 1_{>0}. For 0<=l'<=l: |K_l'(y)-K_l(y)| <= C(1+|y|/l)^{-2}.
Bernstein: a bounded F with spectrum in [-O,O] has ||F'||_oo <= O ||F||_oo. Fix Lambda = 20.

*Levels.* w_(1) >= w_(2) >= ... ; rho_0 = D, N_0 = 1/D; N_k = 2^k ceil(1/D), rho_k = w_(N_k) for 1<=k<=k*, k* the last k with N_k<=n.
lam_k = Lambda rho_k, lam_{k*+1} = 0. Psi_k = K_{lam_{k+1}} - K_{lam_k}. So 1_{>0} = K_{lam_0} + sum_{k=0}^{k*} Psi_k.
H_k = the voters of rank <= N_{k+1} (all voters if k=k*), so |H_k| <= 4N_k; l_k = the rest, with weights <= rho_{k+1} = lam_{k+1}/Lambda.

## 1. Occupation times

**Lemma 1.** Let I be a half-open interval of length rho_k and T_I = |{t<=b0 : S(t) in I}|. Then (E T_I^2)^{1/2} <= C/N_k.
*Proof, k>=1.* At least N_k voters have weight >= rho_k; an arrival of one of them moves S out of I for good. Let T be the time S enters I,
m the number of these voters with U_i>T. Given the past at T the remaining U_i are uniform on (T,1), so P(T_I>u|past) <= (1-u)^m <= e^{-um} and
E[T_I^2|past] <= min(1,2/m^2). If T<b0 then m >= m_0 := #{those voters with U_i>b0} ~ Bin(N_k,1-b0), and P(m_0<N_k/16) <= e^{-N_k/64}.
*k=0.* Let m = 1-S(T) be the remaining weight. P(T_I>u|past) <= P(S(T+u)-S(T)<D|past) <= e prod_j (1-u(1-e^{-w_j/D})) <= e exp(-(1-1/e)um/D), so
E[T_I^2|past] <= min(1,C D^2/m^2); and m >= sum w_i 1(U_i>b0), which is < 1/16 with probability <= e^{-1/(64D)}. QED

Cutting the line into intervals of length rho_k: if |Psi(y)| <= (1+|y|/lam_k)^{-2} then || int_{a0}^{b0} |Psi(x-S(t))|dt ||_{L2} <= C/N_k for every x. (1.1)

## 2. Heavy voters of level k

**Lemma 2.** For all x and ||eta||_*<=1: sum_{i in H_k} |V_i^eta[Psi_k](x)| <= C (q N_k)^{-1/2}.
*Proof.* With signs s_i, the sum is E int eta Psi_k(x-S(t)) M(t) dt, M = sum_{H_k} s_i h_i. By Doob,
|| sup_{t<=b0} |tM(t)| ||_2 <= 2 (|H_k| b0/(1-b0))^{1/2} <= C (q N_k)^{1/2}; as t>=q/4, || sup_{[a0,b0]}|M| ||_2 <= C (N_k/q)^{1/2}.
Cauchy-Schwarz and (1.1): the sum is <= C (N_k/q)^{1/2} / N_k. QED

## 3. Light voters: a maximum principle

Let z_i be the shift (z_i f)(y) = f(y-w_i).

**Lemma 3.** Let f be bounded with spectrum in [-O,O], l a set of voters with w_i <= 1/(Lambda O), a = w(l). Suppose that
|sum_{i in l} V_i^eta[f](x)| <= Y for all x and all ||eta||_*<=1. Then sum_{i in l}|V_i^eta[f](x)| <= (5/3) Y for all these x, eta.
*Proof.* Conditioning on U_i: E g(x-S(t)) = E[(1-t(1-z_i))g](x-S^(i)(t)). On functions with spectrum in [-O,O], ||(1-z_i)g||_oo <= w_i O||g||_oo <= ||g||_oo/Lambda.
So g = sum_j t^j (1-z_i)^{j+1} f converges, (1-t(1-z_i))g = (1-z_i)f, and
  V_i^eta[f] = sum_{j>=0} (1-z_i)^{j+1} W_{t^j eta}[f].                                                       (3.1)
Let X = sup over ||eta||_*<=1 of ||W_eta[f]'||_oo (finite). The term j=0 is w_i W_eta[f]'(x) + error <= (w_i^2/2) O X <= w_i X/(2 Lambda); the terms j>=1 are at most
w_i Lambda^{-j}(j+1)X. In total |V_i^eta[f](x) - w_i W_eta[f]'(x)| <= w_i X/4 (Lambda=20: 0.025+0.109). Summing over l:
a|W_eta[f]'(x)| <= Y + aX/4; take the supremum: aX <= (4/3)Y. Hence sum_l |V_i| <= aX + aX/4 <= (5/3)Y. QED

**Level k.** Apply it to f=Psi_k, O=1/lam_{k+1}, l=l_k (k<k*). By (0.2), (1.1), Lemma 2:
|sum_{l_k}V_i| <= |int eta' E Psi_k| + sum_{H_k}|V_i| <= C/(q N_k) + C(qN_k)^{-1/2} <= C(qN_k)^{-1/2}, because qN_k >= q/D >= 1. So
  sum_{all i} |V_i^beta[Psi_k](x)| <= C (qN_k)^{-1/2}  for all x and all k.                                          (3.2)

## 4. The smooth part gives the weights

**Lemma 4.** sum_i |V_i^beta[K_{lam_0}](q) - w_i| <= C D/q.
*Proof.* All w_i <= D = lam_0/Lambda. Let X_1 = sup_{||eta||_*<=1} ||W_eta[phi_{lam_0}]'||_oo. By (0.2) and (1.1) with k=0,
|sum_i V_i^eta[phi_{lam_0}](x)| <= (1/q)(C/D)(CD) = C/q, so as in Lemma 3 (l = everybody, a=1) X_1 <= C/q. Since K_{lam_0}'=phi_{lam_0}, (3.1) gives
V_i^beta[K_{lam_0}](q) = w_i A + O(w_i^2/q), A = W_beta[phi_{lam_0}](q). By (0.2) the sum over i is int beta'(t) E K_{lam_0}(q-S(t))dt = 1+O(D/q): beta' has integral 1 on
[q/4,q/2], where S(t)<=3q/4 up to probability e^{-cq/D} and then K = 1+O((D/q)^2); integral -1 on [3q/2,7q/4], where S(t)>=5q/4 likewise and K = O((D/q)^2).
As sum w_i^2 <= D: A = 1+O(D/q). QED

**Proof of Theorem 1.** (0.1), Lemma 4, (3.2): E <= 2e^{-cq/D} + CD/q + sum_{k>=0} C(qN_k)^{-1/2} <= C sqrt(D/q), since N_k >= 2^k/D. QED

## 5. Lower bound (Theorem 2)

By duality q<=1/2. k = ceil(1/D) heavy voters of weight d, j = ceil(kq); r = ceil(1/q) voters of weight e = d(j-kq)/(qr) <= d (none if j=kq);
m equal light voters of total weight s. Scale so that kd+re+s=1; then d<1/k<=D. Because jd = q(kd+re), q = jd+qs.
Light voters bring in s t by time t as m -> oo (law of large numbers). If exactly j heavy and none of the r voters have arrived by time q, then for small eps nothing but light
voters arrives in [q-eps,q+eps] and S crosses q there, through a light voter. So
liminf P(pivot is light) >= P(Bin(k,q)=j)(1-q)^r >= (c/sqrt(kq))(1/8) >= c' sqrt(D/q). (kq>=1; Stirling; (1-q)^{1/q}>=1/4 for q<=1/2; k<=2/D.)
Take s <= (c'/2) sqrt(D/q), s <= D, m large: E >= 2(P(pivot is light)-s) >= c'' sqrt(D/q). For q=1/2, k even, s->0: E -> 2P(Bin(k,1/2)=k/2) ~ sqrt(8/(pi k)), D -> 1/k. QED

## 6. Order D (Theorems 3 and 4)

Integer units: S integer valued, weights a_i<=L, lam_0 = Lambda L, integer quota Q, x = Q-1/2 (same game), q := x/W, <= 1/2 by duality (x -> W-x). Lemma 4 holds unchanged. It remains to bound
sum_i|V_i^beta[Psi](x)|, Psi = 1_{>0}-K_{lam_0}, needed only at half-integers y, where (Dirichlet kernel)
  Psi(y) = (1/2pi) int_{-pi}^{pi} G e^{i th y} dth,  G = 1/(2i sin(th/2)) - chi/(i th),  chi(th) = phi^(lam_0 th).
Write G = G_1+G_2, G_1 = chi (1/(2i sin(th/2)) - 1/(i th)), G_2 = (1-chi)/(2i sin(th/2)), and Psi = f_1+f_2.
*f_1.* The bracket is smooth, O(th), so |f_1(y)| <= C lam_0^{-2}(1+|y|/lam_0)^{-2}, spectrum in [-1/lam_0,1/lam_0]. By (0.2),(1.1) and Lemma 3 (l=everybody): sum_i|V_i^beta[f_1]| <= C D/q.
*f_2, absolute bound.* |1-t+t e^{-iu}|^2 = 1-4t(1-t)sin^2(u/2), and q/16 <= 2t(1-t) <= 1/2 on [a0,b0]. So with N(th)=sum_j sin^2(th a_j/2),
|V_i^beta[f_2](x)| <= C a_i sup{ e^{-qN(th)/16} : 1/(2lam_0)<=|th|<=pi }.                                                              (6.1)
**Theorem 3:** moving the quota to x/W changes it by at most 1/(2W) <= q/4 (qW >= L >= 2; L=1 is trivial, E=0), so x/W >= (3/4) quota. If N >= (64/quota)log W there, the exponential is <= W^{-3},
and the sum over i is <= C W W^{-3} <= CD. QED
*Corollary.* Put alpha=th/2pi in [1/(80 pi L),1/2], c1=1/(80 pi), ||.|| = distance to the integers. Let B={i: ||alpha a_i||<c1/L}, p_i the nearest integer to alpha a_i. Two different
fractions p_i/a_i, p_j/a_j differ by >= 1/(a_i a_j) but both lie within c1/(L a_.) of alpha, impossible. So p_i/a_i = u/d (reduced) for all i in B; d=1 is impossible (u=0 gives alpha<c1/L, u>=1 gives alpha>1/2).
So a prime r|d divides a_i for all i in B, all voters with r not dividing a_i lie outside B, and each adds sin^2(pi alpha a_i) >= 4c1^2/L^2. QED
**Theorem 4.** Constants now depend on L, delta. For reduced u/d, 2<=d<=L, let A_{u/d} = {|alpha-u/d| < 1/(80 L d)}: disjoint, and disjoint from supp chi. Take smooth bumps on the A's, equal to 1 on the half arcs.
 (i) Off all half arcs every voter has ||alpha a_i|| >= c/L, so N >= c n/L^2 >= cW/L^3 and by (6.1) the contribution is <= C W e^{-cW} <= C/W.
 (ii) On one arc: f(y) = (1/2pi) int G_2 (bump) e^{i th y}, |f(y)|<=C(1+|y|)^{-2}. Let o = voters with d not dividing a_i, v=|o|. On the arc ||alpha a_i||>=1/(2d) for i in o.
   If v > W/(2L), then N>=cW and (6.1) again gives C/W. Otherwise the voters outside o have total weight >= W/2. For i in o average first over the other voters of o at fixed t: this multiplies the transform
   of f by a product of at least v-1 factors of modulus <= e^{-c}; with two derivatives in th, the averaged function is <= C(1+v)^2 e^{-cv}(1+|y|)^{-2}, uniformly in t.
   Lemma 1 (k=0) for the walk of the voters outside o: |V_i^eta[f](x)| <= C(1+v)^2e^{-cv}/W, so sum_o <= C/W, for all x and ||eta||_*<=1.
   For d | a_i: f = e^{i th0 y}g, th0=2 pi u/d, spectrum of g in [-1/(Lambda L),1/(Lambda L)], and shifts by a_i do not change e^{i th0 y}. So Lemma 3 applies with g for f, with Y = |int eta' E f| + sum_o|V_i| <= C/W.
 There are at most L^2 arcs, so sum_i|V_i^beta[f_2]| <= C/W <= C D. QED
 *Three points that the referee asked to spell out.* (a) f is not band-limited near 0, so Lemma 3 is used in the class of functions e^{i th0 y} * (function with spectrum in [-O,O]). This class is invariant under all integer shifts,
 so W_eta[f] stays in it although the voters in o change the phase; for d | a_i the operator 1-z_i acts only on the second factor. With X defined through the derivative of e^{-i th0 x}W_eta[f](x) the proof of Lemma 3 goes through unchanged for complex f.
 (b) For d = 2 the arc lies around th = pi: integrate over [pi-r, pi+r], which is allowed because the integrand has period 2 pi at half-integers. (c) f is defined for all real y by the same integral.

## Remarks from the referee's reading
* K_l has its spectrum in [-1/l,1/l] only in the sense of distributions (it is the restriction of an entire function of exponential type 1/l that is bounded on the real line). Bernstein's inequality holds for such functions. One can also avoid the point: (1-z_i)K_l = phi_l * 1_[0,w_i].
* At the last level k = k* only Lemma 2 is used, because H_{k*} contains everybody.
* In Theorem 2, first let the number of light voters grow, then let their share shrink. "By duality" needs the same construction for the rule "> q"; it works without change.

## 7. What is numerical only
lemmas.py: identities (0.2),(0.3),(3.1) to 1e-15 on random games; N_k ||T_I||_2 <= 0.89 in 40 random set-ups (Monte Carlo). levels.py: (3.2), constant at most 3.2 in 6 games.
search.py: hill climbing, up to 4 weight classes, n<=70: largest E sqrt(p/D) found 0.98. exact2.py (exact integers): E/sqrt(D) = 1.547 for 400 heavy and 6401 light voters at q near 1/2.
exact2.py: 8L^2 voters of weight L plus some of weight 1: E/(LD) = 0.50, 0.37, 0.29, 0.31 for L=2,4,8,16. So C(L,delta) in Theorem 4 seems to grow like L.
Near-equal weights (t2.py, floats): K voters of weight a+1, K of weight a-1, a ~ sqrt(K): E/sqrt(D) goes 0.62, 0.58, 0.57, 0.56 for K=8,16,32,64. So "all weights nearly equal" does not bring back order D.
Open: the best constant (guess: E <= (1+o(1)) sqrt(2D/(pi q(1-q)))), and whether C(L,delta) can be taken linear in L.

## 8. Literature
* S. Kurz, Bounds for the diameter of the weight polytope, arXiv:1808.03165v3 (7 Dec 2026), Lemma 5.6 and Corollary 5.7, already proves that no bound c D/min(q,1-q) holds, with the same kind
  of family (2k heavy, 2k-1 light voters). It is not in v2 (2019). Its conclusion: "Determining the true order of the approximation error ... is an interesting open problem". Theorems 1 and 2 answer this.
* Gafni, Lavi, Tennenholtz, arXiv:2108.09216: worst-case ratios of power to weight (big voters' ratio at most 2); a different question.
* Neyman 1982 was not read (publisher page blocked); Kurz says its constants are hidden in technical lemmas. Zenodo not searched.
