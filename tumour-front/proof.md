# Proof: the front speed of Colson and co-authors, Conjecture 3.17

Lemma and equation numbers refer to the paper ([arXiv:2107.11106](https://arxiv.org/abs/2107.11106)). Key lemma (R5) by one Claude Opus 5.6; the complete proof written by a Claude Fable 5.2 as referee; the key lemma and its two identities followed by a third Claude.

### Setting
System (2.11): n' = p, p' = -c p - (1-n) n (1-m), m' = (kappa/c) m (1-m) n, with ' = d/dy.
For alpha > 0, (n,p,m) = (n_{alpha,c}, p_{alpha,c}, m_{alpha,c}) is the solution of Lemma 3.1 leaving (1,0,0).
T(alpha,c) as in (3.4), alpha_0(c) = inf{alpha > 0 : T(alpha,c) = +infinity} as in (3.6),
alpha_1(c) = inf{alpha > alpha_0(c) : m_infinity(alpha,c) = 1} as in (3.8).
Throughout, m_c := 1 - c^2/4, so that c = 2 sqrt(1 - m_c); for 0 < c < 2, 0 < m_c < 1.

### What is taken from the paper (exactly in the form stated there)
- (F1) Lemma 3.1: as y -> -infinity, n = 1 - e^{lam2 y}(1+o(1)), p = -lam2 e^{lam2 y}(1+o(1)), m -> 0,
  lam2 = (-c + sqrt(c^2+4))/2.
- (F2) Lemma 3.3 and the lines after (3.4): on (-infinity, T) the solution is in D_1 (0<n<1, p<0, 0<m<1); if T < infinity
  then n(T) = 0, p(T) < 0.
- (F3) Lemma 3.5: for alpha_2 > alpha_1 > 0, T(alpha_2) >= T(alpha_1) and n_{alpha_2} > n_{alpha_1}, m_{alpha_2} > m_{alpha_1}
  on (-infinity, T(alpha_1)).
- (F4) Lemma 3.6: alpha_0(c) = 0 for c >= 2; 0 < alpha_0(c) < infinity for 0 < c < 2.
- (F5) Lemma 3.8: if T = infinity the limits n_inf in [0,1), m_inf in [0,1], p_inf = 0 exist, and m_inf < 1 implies n_inf = 0.
- (F6) Lemma 3.9: alpha_1(c) < infinity.
- (F7) Lemma 3.15: for c >= 2 and every mbar in (0,1) there is a unique alpha in (alpha_0, alpha_1) whose solution tends to (0,0,mbar).
- (F8) Continuity in alpha: for fixed ybar, alpha -> (n,p,m)_{alpha,c} is continuous uniformly on (-infinity, ybar].
  The paper uses this without comment in the proofs of Lemmas 3.9 and 3.15.
- (F9) From the proof of Lemma 3.9: for m1 in [0,1) and eps > 0 the point (0,0,m1) has a neighbourhood Omega such that
  every solution entering Omega tends to some (0,0,mbar) with |mbar - m1| < eps. (The eigenvalues there are
  (-c +- sqrt(c^2 - 4(1-m1)))/2 and 0; the first two have negative real part for every c > 0, also when they are
  complex or equal, so this holds for all c > 0.)

Not used as black boxes: Lemma 3.14 (reproved in R3, because its proof in the paper is the same fact), Lemma 3.12,
and Remark 3.16 (the paper states it without proof; what is needed from it is proved in R6).

### R1. The variable q
On (-infinity, T) put q := -p/n > 0 and s := 1 - n in (0,1). Then
  n' = -q n,  s' = q n,  q' = q^2 - c q + (1-n)(1-m).        (1)
Also (ln(m/(1-m)))' = (kappa/c) n.                             (2)
By (F1), q/s -> lam2 as y -> -infinity, and lam2 < 1 because c^2 + 4 < (c+2)^2.

### R2. A trap, and what it says about alpha_0
Let 0 < c < 2 and U := {(n,p,m) in D_1 : m > m_c and -p/n < c/2}. U is open.

(a) If a solution of Lemma 3.1 with n > 0 on (-infinity, y_0] is in U at y_0, then T = infinity.
Proof. On [y_0, T), m increases, so m > m_c. If q reached c/2 at a first y_2 in (y_0, T), then by (1)
q'(y_2) = -c^2/4 + (1-n)(1-m) < -c^2/4 + (1-m_c) = 0, impossible at a first upcrossing. So q < c/2 on [y_0, T),
n'/n > -c/2, n(y) >= n(y_0) e^{-c(y-y_0)/2} > 0; by (F2), T < infinity would force n(T) = 0. Hence T = infinity.

(b) T(alpha_0(c), c) = infinity. Proof. By (F3) T = infinity for every alpha > alpha_0. If T(alpha_0) < infinity,
then by (F2) n_{alpha_0} < 0 just after T(alpha_0), and by (F8) the same holds for alpha slightly larger. Contradiction.

(c) The alpha_0 orbit is never in U; hence q(y) >= c/2 at every y with m(y) > m_c.
Proof. If it is in U at ybar, then n_{alpha_0} >= n_{alpha_0}(ybar) > 0 on (-infinity, ybar] (n decreases). By (F8),
for alpha < alpha_0 close to alpha_0 (possible since alpha_0 > 0 by (F4)), n_alpha > 0 on (-infinity, ybar] and the
point at ybar is in U. By (a), T(alpha) = infinity, against the definition of alpha_0 as an infimum.

This is the only place where the definition of alpha_0 is used, and it is used for exactly the set
{alpha > 0 : T(alpha,c) = infinity} of (3.6).

### R3. (Lemma 3.14 again) If T = infinity and m_inf < 1, then m_inf >= m_c
Then n -> 0 by (F5). If m_inf < m_c, then (1-n)(1-m) - c^2/4 >= delta > 0 for y large, and (1) gives
q' >= (q - c/2)^2 + delta, so q becomes infinite in finite time. But q is finite on all of R. Contradiction.

### R4. For 0 < c < 2 and every kappa > 0: m_inf(alpha_0(c), c) < 1
Suppose m_inf = 1. Then m > m_c for y >= some y_1, so by R2(c)
q >= c/2 there, n(y) <= n(y_1) e^{-c(y-y_1)/2}, and n is integrable at +infinity. By (2), ln(m/(1-m)) stays bounded,
so m_inf < 1. Contradiction. Consequently, by (F5) and R3, the alpha_0 orbit tends to (0,0,mu) with
mu = mu(kappa,c) := m_inf(alpha_0(c),c) in [m_c, 1).

### R5. Key lemma
Let 0 < c < 2 and kappa m_c <= (8/3)(1 - m_c), i.e. kappa m_c <= (2/3) c^2. Then there is no solution of Lemma 3.1
with T = infinity, m_inf > m_c, and q >= c/2 at every y with m(y) > m_c.

Proof. Suppose there is one. m increases strictly from 0 to m_inf > m_c; let y_1 be the point with m(y_1) = m_c.
By continuity q(y_1) >= c/2. For y <= y_1 define
  r := sqrt(1-m)/c >= 1/2,  j := kappa m/(2c^2) <= kappa m_c/(2c^2) <= 1/3,
  n_0 := (2r-1)/(2r-j) in [0,1),  G := q/c - r s,  h := n - n_0.
(2r - j >= 2/3 > 0. r > 1/2 for y < y_1.) Along the solution r' = -c j r n, j' = j (kappa/c)(1-m) n >= 0.

At y_1: r = 1/2, n_0 = 0, so h = n > 0 and G = q/c - s/2 >= 1/2 - (1-n)/2 = n/2 > 0.

Identity 1: at a point where G = 0 (q = c r s), using (1) and 1 - m = c^2 r^2,
  G' = q'/c - r' s - r s' = c r s [ r s - 1 + r + j n - r n ] = -c r s (2r - j)(n - n_0).
Identity 2: at a point where h = 0 and G >= 0 (so q >= c r s, n' <= -c r n (1 - n_0)), with
dn_0/dr = 2(1-j)/(2r-j)^2 > 0 and dn_0/dj = (2r-1)/(2r-j)^2 >= 0,
  h' = n' - (dn_0/dr) r' - (dn_0/dj) j' <= -c r n (1-n_0) + c j r n dn_0/dr = -c n r (1-j)(2r - 3j)/(2r-j)^2.

Claim: G > 0 and h > 0 on (-infinity, y_1]. If not, let y* < y_1 be the largest y < y_1 with G(y) <= 0 or h(y) <= 0.
Then G, h > 0 on (y*, y_1], G(y*) >= 0, h(y*) >= 0, and one of them is 0. At y*, m < m_c, so r > 1/2 >= (3/2) j.
- If h(y*) = 0: Identity 2 gives h'(y*) < 0 (n > 0, j < 1, 2r > 3j), so h < 0 just after y*. Contradiction.
- If h(y*) > 0 and G(y*) = 0: Identity 1 gives G'(y*) < 0 (s > 0), so G < 0 just after y*. Contradiction.

Hence q/s > c r = sqrt(1-m) for all y <= y_1. As y -> -infinity, m -> 0, so liminf q/s >= 1. But q/s -> lam2 < 1 (R1).
Contradiction.

Remarks on the edge cases.
- Corner r = 1/2, j = 1/3: occurs only at y = y_1 and only if kappa m_c = (2/3)c^2. There the bracket (2r - 3j)
  vanishes, but it is never evaluated there: at y_1 both G and h are strictly positive, so y* < y_1 and r(y*) > 1/2.
- For j > 1/3 the sign in Identity 2 fails (e.g. r = 0.501, j = 0.3433 gives a positive bound), so 8/3 is what
  this argument gives. It is not the true threshold (seen: 2.9 to 17 times kappa*, depending on mbar).

### Theorem A
Let 0 < c < 2 and kappa m_c <= (8/3)(1 - m_c). Then the solution with alpha = alpha_0(c) tends to (0,0,m_c).
Proof. By R4 it tends to (0,0,mu), mu in [m_c,1). If mu > m_c, R2(c) gives q >= c/2 wherever m > m_c, which R5 forbids.

### R6. All end states at a given speed (replaces Remark 3.16)
Let 0 < c < 2, kappa > 0, mu = mu(kappa,c) from R4. Then alpha_0 < alpha_1 < infinity, and alpha -> m_inf(alpha,c) is
continuous and strictly increasing from [alpha_0, alpha_1) onto [mu, 1). For alpha >= alpha_1, m_inf = 1.
So: for mbar in (0,1), a solution of Lemma 3.1 with alpha >= alpha_0 tending to (0,0,mbar) exists iff mbar >= mu, and
then alpha is unique and lies in [alpha_0, alpha_1); it stays in D_mbar because m increases.

Proof. (i) m_inf is nondecreasing on [alpha_0, infinity) by (F3). So {alpha > alpha_0 : m_inf = 1} is an up-set.
(ii) alpha_0 < alpha_1: by (F9) at (0,0,mu) and (F8), m_inf(alpha) < 1 for alpha slightly above alpha_0. alpha_1 < infinity is (F6).
(iii) For alpha in [alpha_0, alpha_1): m_inf < 1, so n_inf = 0 (F5), and m_inf > 0.
(iv) Strict increase on [alpha_0, alpha_1): let alpha' < alpha'' have the same limit mbar in (0,1). By (2),
ln(m/(1-m))(y) = ln(mbar/(1-mbar)) - (kappa/c) int_y^infinity n. Since n_{alpha''} > n_{alpha'} (F3), this gives
m_{alpha''}(y) < m_{alpha'}(y), against (F3). (This is the paper's argument (3.16) to (3.18); it does not use c >= 2.)
(v) Continuity on [alpha_0, alpha_1): (F9) at (0,0,m_inf(alpha')) and (F8), exactly as in the proof of Lemma 3.15.
(vi) m_inf(alpha_1) = 1: otherwise (F9), (F8) give m_inf < 1 slightly above alpha_1, against (i). Left continuity at
alpha_1: given eps, take ybar with m_{alpha_1}(ybar) > 1 - eps/2; by (F8) m_alpha(ybar) > 1 - eps near alpha_1, and m increases in y.
(vii) Intermediate value theorem.

### Theorem B (Conjecture 3.17, in a stronger form)
Fix kappa > 0 and mbar in (0,1) with kappa <= (8/3) kappa*(mbar), i.e. kappa mbar <= (8/3)(1-mbar). (The conjecture
assumes kappa <= kappa*(mbar), i.e. mbar <= m*(kappa).) Then for every c >= 2 sqrt(1-mbar) there is a unique
alpha' in [alpha_0(c), alpha_1(c)) whose solution tends to (0,0,mbar), and alpha' = alpha_0(c) if c = 2 sqrt(1-mbar).
For 0 < c < 2 sqrt(1-mbar) there is none.

Proof. c >= 2: (F7); alpha_0 = 0 itself gives m = 0, not mbar > 0. Let 2 sqrt(1-mbar) <= c < 2. Then
0 < m_c <= mbar, and since m/(1-m) is increasing, kappa m_c/(1-m_c) <= kappa mbar/(1-mbar) <= 8/3. So Theorem A
applies at this c: mu(kappa,c) = m_c <= mbar. R6 gives existence and uniqueness, and alpha' = alpha_0(c) exactly when
mbar = m_c, i.e. c = 2 sqrt(1-mbar). (Then the target is a degenerate node, both nonzero eigenvalues equal -c/2;
nothing above needs them distinct.) For c < 2 sqrt(1-mbar): mbar < m_c <= mu, so R6 (or R3) gives non-existence.

So existence is covered for every c >= 2 sqrt(1-mbar), not only for the smallest one: the argument is run at each
speed c separately, with its own m_c.

### Consequences
- c*_kappa(mbar) = 2 sqrt(1-mbar) for 0 < kappa <= (8/3) kappa*(mbar). The paper's Lemmas 3.18, 3.19 and Theorem 3.20
  therefore hold without the conjecture (their passage from the differential equations of the wave to the full model was not re-checked).
- The paper's companion hypothesis ("if kappa > kappa*(mbar) then c* lies strictly between 2 sqrt(1-mbar) and 2") is
  false for kappa* < kappa <= (8/3) kappa*.
- The paper's auxiliary guess g'' < 0 is not needed and was not examined.

### R7. The minimal speed never decreases with kappa
Precise statement. For c in (0,2) let mu(kappa,c) be as in R4. Then **mu(kappa_2,c) >= mu(kappa_1,c) for kappa_2 > kappa_1**.
By R6 the set of admissible speeds for mbar is A_kappa = [2,infinity) united with {c < 2 : mu(kappa,c) <= mbar}, so
A_{kappa_2} is contained in A_{kappa_1} and c*_kappa(mbar) := inf A_kappa is nondecreasing in kappa.

Proof. First, for a global solution tending to (0,0,m1),
m_c <= m1 < 1: q converges to a root q_- <= q_+ of X^2 - cX + (1-m1). [Write q' = f(q) + e(y), f(X) = (X-q_-)(X-q_+),
e -> 0. For a level X_0 that is not a root, q' has the sign of f(X_0) whenever q = X_0 and y is large, so q crosses
X_0 at most once more; hence lim q exists in [0,infinity]; infinity is excluded by blow-up, a non-root by q' -> f != 0.]
For an alpha_0 orbit, q >= c/2 wherever m > m_c (R2(c)), so its limit is q_+(mu) = (c + sqrt(c^2 - 4(1-mu)))/2
(equal to c/2 if mu = m_c), which increases strictly with mu.
Now let orbit i be the alpha_0 orbit for kappa_i, and suppose mu_2 < mu_1. Use n in (0,1) as the variable, P := -p = q n:
  dP/dn = c - n(1-n)(1-m)/P,  dm/dn = -(kappa/c) m (1-m) n/P,  P -> 0 as n -> 1 and as n -> 0.
Near n = 0: m_2 < m_1, and P_i/n -> q_+(mu_i) with q_+(mu_2) < q_+(mu_1), so P_2 < P_1. Let (0, n*) be the largest
interval on which m_2 < m_1 and P_2 < P_1. There, d(P_1-P_2)/dn = n(1-n)[(1-m_2)/P_2 - (1-m_1)/P_1] > 0, so P_1 - P_2
is positive and increasing; thus n* = 1 is impossible (P_1 - P_2 -> 0 at n = 1), and at n* < 1 we have P_2 < P_1 and
m_1 = m_2 =: m. But then d(m_1-m_2)/dn = (m(1-m)n/c)(kappa_2/P_2 - kappa_1/P_1) > 0 at n*, while m_1 - m_2 > 0 on
(0,n*) and = 0 at n* requires a derivative <= 0. Contradiction.

Caveat. This shows that the infimum of admissible speeds is monotone in kappa. Whether the admissible speeds for
kappa > (8/3)kappa* always form a full half-line [c*, infinity) (equivalently, mu(kappa,c) nonincreasing in c) is not
proved here, nor in the paper.
