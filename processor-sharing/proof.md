> **Not checked by a second reader yet.** Written by an AI agent (Claude Fable) on 23 December 2026. Treat it as a claim, not as a result.

# Convex ordering of the conditional sojourn time in M/G/1-PS: proofs of S1, S2 and S3

Written 23 December 2026, folder `ps_b`. All three statements are TRUE.

Notation: `<=cx` is the convex order (E f(X) <= E f(Y) for every convex f for which both sides exist;
this forces equal means). `<=st` is the usual stochastic order. Sizes have distribution B on (0, inf)
with finite mean; rho < 1.

## 0. Statements

**Theorem S1.** In the stationary M/G/1-PS queue, T(y)/y <=cx T(x)/x for all 0 < x <= y, for every
size distribution B.

**Theorem S2 (Cheung, Remark 4.16).** Let rho = rho_1 + rho_2 < 1 and rho_1 >= rho_2, with
T_i(x; N^(i)) as in Section 4.4 of the thesis (arrival rate lambda_i, sizes B, a number N^(i) of
permanent customers with law (4.5)). Then T_1(x; N^(i=1)) <=cx T_2(x; N^(i=2)) for every x > 0.
(The proof gives the same for any 0 <= rho_2 <= rho_1 <= rho < 1.)

**Theorem S3.** Lemma 4.14 of the thesis is not proved there for k > 2 (the argument is circular,
Section 7), but Lemma 4.14, Theorem 4.15, Theorem 4.17 and Theorem 4.19 are all true, including
their "if and only if" parts.

**Theorem A (the common source).** Take finitely many customer classes c = 1..C. Class c arrives at
Poisson rate s_c*lambda_c and has sizes distributed as B_c/s_c, where B_c is a mixture of Erlang
distributions with a common rate (Section 1) and s_c >= 0 is the "speed" of the class (s_c = 0 means:
the class-c customers present never leave and none arrive). The loads rho_c = lambda_c E B_c do not
depend on s; rho = sum rho_c < 1. A tagged customer of size x arrives in the stationary state pi of
Section 1 (which does not depend on s). Let T^s be its sojourn time. Then

    s <= s' coordinatewise   implies   T^{s'} <=cx T^{s}.

"Speeding up any class makes the tagged sojourn time less variable." S1 is the case of one class
(s = 1, s' = y/x); S2 is the case of three classes with speeds (1,0,0) and (1,1,0).

Structure: Sections 1-4 prove Theorem A. Section 5 passes to general B and proves S1 and S2.
Section 6-7 treat S3. Section 8 lists what is cited and what was checked by computer.

## 1. The Markov chain in the attained-service clock

**Sizes.** For class c let p^c be a probability on {1,2,...} with finite mean pbar_c, and nu_c > 0.
At speed 1 a class-c size is a sum of K independent Exp(nu_c) "stages", K ~ p^c. So
E B_c = pbar_c/nu_c and rho_c = lambda_c pbar_c / nu_c. At speed s_c the stages are Exp(s_c nu_c).

**Types and states.** An individual (a customer other than the tagged one) has a type
t = (c, a, j): class c, a >= 1 = number of stages begun (the current one included), j >= 1 = number
of stages still to be completed (the current one included); its size has a + j - 1 stages. A state y
is a finite multiset of types; m_t(y) is the multiplicity of t, n(y) the number of individuals,
M(y) = n(y) + 1 (the tagged customer included). y* is y with every type (c,a,j) replaced by (c,j,a).

**Weights and pi.** w_(c,a,j) = rho_c p^c_{a+j-1} / pbar_c. Since sum_{a,j>=1} p_{a+j-1} = pbar,
sum_t w_t = rho. Put

    pi(y) = (1 - rho) n(y)! prod_t w_t^{m_t(y)} / m_t(y)!.

So n is geometric(rho) and, given n, the types are i.i.d. with law w_t/rho. pi(y*) = pi(y).
Two consequences used below: pi(y + t)/pi(y) = (n(y)+1) w_t / (m_t(y)+1), and E_pi M^k < inf for all k.

**Generator.** Q^s = sum_c s_c Q_c, where Q_c has the transitions
- (B) birth: y -> y + (c,1,k) at rate lambda_c p^c_k M(y);
- (S) stage completion: each individual of type (c,a,j), j >= 2, becomes (c,a+1,j-1) at rate nu_c;
- (D) death: each individual of type (c,a,1) is removed at rate nu_c.

The total rate of Q_c out of y is lambda_c M(y) + nu_c n_c(y) (n_c = number of class-c individuals).
The total population grows at most like a Yule process of rate Lambda = sum_c s_c lambda_c, so the
chain is non-explosive.

**(R) Why this is the PS queue.** In real time, with the tagged customer present, class-c customers
arrive at rate s_c lambda_c, each customer present is served at rate 1/M, so each individual finishes
its current stage at rate s_c nu_c / M, and the tagged customer's attained service u grows at rate 1/M.
Changing the clock from real time t to u (dt = M du) multiplies all rates by M: this is exactly Q^s.
The tagged customer leaves when u = x, hence

    T^s = integral_0^x M(Y_u) du,        (1.1)

Y the Q^s-chain started from the state found on arrival. That state has law pi: pi is the stationary
law of the real-time queue without the tagged customer (a symmetric queue in Kelly's sense; the same
computation as in Lemma 1 with rates lambda_c p_k and nu_c/n verifies it), and Poisson arrivals see
time averages. This is the "Known" paragraph of the brief (geometric number, i.i.d. equilibrium
residuals, T(x) = integral of N+1). For speeds 0 see Section 5.2.

**Lemma 1 (stationarity and time reversal).** For every class c and all states y != y',

    pi(y) q_c(y,y') = pi(y'*) q_c(y'*, y*).        (1.2)

Consequently, for every s: pi is stationary for Q^s, and the time reversal of the stationary
Q^s-chain is the chain with rates qtilde(y,y') = q^s(y*, y'*). In words: reversed in time, the chain
has the same dynamics with the roles of a and j exchanged.

*Proof.* The map (y -> y') |-> (y'* -> y*) is a bijection of the transitions of Q_c, case by case:
- (B) y' = y + (c,1,k). Then y'* -> y* is the death of a (c,k,1)-individual, rate
  nu_c m_(c,1,k)(y'). Right side: pi(y') nu_c m_(c,1,k)(y') = pi(y)(n+1) w_(c,1,k) nu_c
  = pi(y)(n+1) lambda_c p_k, the left side (w_(c,1,k) nu_c = rho_c p_k nu_c/pbar_c = lambda_c p_k).
- (S) y' = y - (c,a,j) + (c,a+1,j-1), j >= 2, rate nu_c m_(c,a,j)(y). Then y'* -> y* is the stage
  completion (c,j-1,a+1) -> (c,j,a), rate nu_c m_(c,a+1,j-1)(y'). The two types have equal weight, so
  pi(y')/pi(y) = m_(c,a,j)(y)/m_(c,a+1,j-1)(y'): equality.
- (D) y' = y - (c,a,1), rate nu_c m_(c,a,1)(y). Then y'* -> y* is the birth of (c,1,a), rate
  lambda_c p_a M(y') = lambda_c p_a n(y). And pi(y)/pi(y') = n(y) w_(c,a,1)/m_(c,a,1)(y) with
  w_(c,a,1) nu_c = lambda_c p_a: equality.
Summing (1.2) over y, and using that the total rate out of y'* equals the total rate out of y',
gives sum_y pi(y) q^s(y,y') = pi(y') q^s(y'), i.e. pi Q^s = 0; the chain is non-explosive, so pi is
stationary. The reversed chain has rates pi(y') q^s(y',y)/pi(y) = pi(y*) q^s(y*,y'*)/pi(y) = q^s(y*,y'*). QED

**Lemma 2 (branching).** Run the Q^s-chain from a fixed state y. Then

    I_h(y) := integral_0^h M(Y_u) du = I^0_h + sum_{i in y} xi_i,

where I^0_h, xi_i (i in y) are independent and nonnegative, the law of xi_i depends only on h, s and
on (c_i, j_i), not on a_i. Write xi^h_{c,j} for a variable with that law and xi^h_{c,0} := 0. Then
(i) xi^h_{c,j} <=st xi^h_{c,j+1} for all j >= 0; (ii) E xi^h_{c,j} <= h e^{Lambda h}.

*Proof.* Build the chain from independent clocks: the tagged customer and every individual present
carry, for every class c' and k, a Poisson clock of rate s_c' lambda_c' p^c'_k (birth of a
(c',1,k)-individual) and, for individuals, a stage clock of rate s_c nu_c. The transition rates are
those of Q^s, and a non-explosive chain is determined by its rates. Call the "family" of a root the
root and all its descendants. Families of different roots use disjoint clocks, so they are
independent; I^0 is the time integral of the size of the tagged customer's family (which never
dies), xi_i that of the family of i. The clocks of i do not depend on a_i. (i): realise an individual
with j+1 stages as one with j stages (same clocks) that then lives one more stage; this adds its own
presence and possibly more descendants, so the integral can only grow. (ii): a family's size is
dominated by a Yule process of rate Lambda started at 1. QED

By Lemma 1 the same holds for the reversed chain with a and j exchanged:
Itilde_h(y) := integral of M over [0,h] for the reversed chain from y, has the law of I_h(y*), so
Itilde_h(y) = Itilde^0_h + sum_i xitilde_i with xitilde_i distributed as xi^h_{c_i, a_i}.

**Lemma 3 (size biasing).** For every type t and every Phi >= 0 on states,

    sum_y pi(y) m_t(y) Phi(y - t) = w_t sum_z pi(z) M(z) Phi(z).

*Proof.* Put z = y - t; pi(z + t) m_t(z + t) = pi(z)(n(z)+1) w_t. QED

## 2. An interpolation identity (Lemma 4)

Fix speeds s, s' in [0,inf)^C (no order assumed here), x > 0 and a Lipschitz f with constant L.
F(s) := E f(T^s) = E_pi^s f(integral_0^x M(Y_u)du).

**Lemma 4.**

    F(s') - F(s) = sum_b (s'_b - s_b) integral_0^x D_b(u) du,
    D_b(u) := sum_y pi(y) sum_{y'} q_b(y,y') [ E f(Itilde^{s'}_u(y) + I^s_{x-u}(y')) - E f(Itilde^{s'}_u(y) + I^s_{x-u}(y)) ],

where Itilde^{s'}_u(y) (reversed s'-chain from y, horizon u) and I^s_{x-u}(.) (s-chain, horizon x-u)
are independent. The double sum converges absolutely and |D_b(u)| is bounded uniformly in u.

*Proof.* For u in [0,x] let phi(u) be E f(integral_0^x M) for the "hybrid" process that is the
stationary s'-chain on [0,u] and continues from Y_u with the s-dynamics on [u,x]. Then phi(0) = F(s),
phi(x) = F(s'). Conditioning on Y_u = y (law pi) and using Lemma 1 for the past,
phi(u) = sum_y pi(y) E f(a + I^s_{x-u}(y)) with a := Itilde^{s'}_u(y) independent of the future.

Constants c below depend only on x, L, Lambda := sum_c max(s_c,s'_c) lambda_c and
nubar := max_c max(s_c,s'_c) nu_c. Three facts, for h <= min(1,x) and sigma in {s,s'}:
- (F1) Let K be the number of jumps of the sigma-chain from y in [0,h]. Then P(K >= 1) <= c h M(y)
  and E[K; K >= 2] <= E K(K-1) <= c h^2 M(y)^2. (Births are dominated by a Yule process of rate
  Lambda from M(y): E B = M(e^{Lambda h}-1), E B(B-1) = M(M+1)(e^{Lambda h}-1)^2; given the births,
  stage events are dominated by a Poisson variable of mean nubar h (M(y)+B).) All rates out of y, and
  out of any state one jump away, are <= c M(y).
- (F2) If y' arises from y by k elementary changes (add, remove or retype one individual), then under
  the coupling of Lemma 2 (shared individuals use the same clocks) E|I^s_r(y') - I^s_r(y)| <= c k for
  r <= x.
- (F3) E|I^s_{r+h}(y) - I^s_r(y)| = E integral_r^{r+h} M <= c h M(y).

Let Z be the sigma-chain from y on [0,h], r = x-u-h, and
Psi^sigma(y) := E f(a + integral_0^h M(Z_v)dv + I^s_r(Z_h)), so that
phi(u+h) = sum_y pi(y) Psi^{s'}(y) and (Markov property) phi(u) = sum_y pi(y) Psi^{s}(y).
Let f_0 := f(a + h M(y) + I^s_r(y)), with I^s_r(y) coupled to I^s_r(Z_h) as in (F2). On {K = 0} the
integrand equals f_0. On {K = 1}, jump y -> y': the integrand minus f_0 differs from
f(a + hM(y) + I_r(y')) - f(a + hM(y) + I_r(y)) by at most L h, and the expectation of the latter
differs from Delta_u(y,y') := E f(a + I^s_{x-u}(y')) - E f(a + I^s_{x-u}(y)) by at most c h M(y)
(F3), while |Delta_u(y,y')| <= c (F2). Also P(K = 1, Z_h = y') = h q^sigma(y,y')(1 + O(h M(y))).
On {K >= 2} the integrand minus f_0 is at most L(hK + |I_r(Z_h) - I_r(y)|), with expectation
<= c E[K; K >= 2] <= c h^2 M(y)^2 by (F2), (F1). Altogether

    Psi^sigma(y) = E f_0 + h sum_{y'} q^sigma(y,y') Delta_u(y,y') + O(h^2 M(y)^2),

with the O uniform in y and u. Subtracting the cases sigma = s', s (E f_0 is common) and summing
against pi (E_pi M^2 < inf):

    phi(u+h) - phi(u) = h sum_b (s'_b - s_b) D_b(u) + O(h^2),      |D_b(u)| <= c E_pi M.

So phi is Lipschitz on [0,x] with right derivative sum_b (s'_b - s_b) D_b(u) at every u < x. A
Lipschitz function is the integral of its a.e. derivative, which is the right derivative. QED

## 3. The sign (Lemma 5)

**Lemma 5.** If f is convex (and Lipschitz), then D_b(u) <= 0 for every class b, every u in [0,x]
and all speeds s, s'.

*Proof.* For a state z write C_z := Itilde^{s'}_u(z) + I^s_{x-u}(z) (independent summands). Let
(a_k)_{k>=1}, (b_j)_{j>=0} be independent of C_z and of each other, a_k distributed as
xi^{u}_{b,k} under s' (Lemma 2 for the reversed chain) and b_j as xi^{x-u}_{b,j} under s, b_0 = 0.
We evaluate the three kinds of transitions of Q_b in D_b(u), using Lemma 2 (additivity).

- (B) y -> y + (b,1,k), rate lambda_b p_k M(y). The newborn adds b_k to the future and nothing to the
  past, so the bracket is E f(C_y + b_k) - E f(C_y).
- (S),(D): an individual of type t = (b,a,j) in y = z + t completes a stage, rate nu_b. Past:
  Itilde(y) = Itilde(z) + a_a. Future before: I(z) + b_j; after: I(z) + b_{j-1} (b_0 = 0 covers
  death). The bracket is E f(C_z + a_a + b_{j-1}) - E f(C_z + a_a + b_j). Summing over y and over the
  m_t(y) individuals of type t, Lemma 3 turns sum_y pi(y) m_t(y) nu_b [...] into
  w_t nu_b sum_z pi(z) M(z) [...], and w_t nu_b = lambda_b p_{a+j-1}.

Put k = a + j - 1, so j = k+1-a and a = 1..k. Then

    D_b(u) = lambda_b sum_k p_k sum_z pi(z) M(z) E[ G_k(z) ],
    G_k = f(C+b_k) - f(C) + sum_{a=1}^{k} [ f(C + a_a + b_{k-a}) - f(C + a_a + b_{k+1-a}) ].

Telescoping, f(C+b_k) - f(C) = sum_{a=1}^{k} [ f(C + b_{k+1-a}) - f(C + b_{k-a}) ], hence

    G_k = - sum_{a=1}^{k} { [ f(C + a_a + b_{k+1-a}) - f(C + a_a + b_{k-a}) ] - [ f(C + b_{k+1-a}) - f(C + b_{k-a}) ] }.

The expectation of each brace depends only on the laws of C, a_a and on the two marginal laws of
b_{k-a}, b_{k+1-a}; by Lemma 2(i) we may couple b_{k-a} <= b_{k+1-a}. For convex f and numbers
p, d >= 0, e >= 0: f(p+e+d) - f(p+e) >= f(p+d) - f(p). With e = a_a >= 0, d = b_{k+1-a} - b_{k-a} >= 0
every brace is >= 0, so E G_k <= 0 and D_b(u) <= 0. (Absolute convergence: each bracket is bounded by
2L E(b_{k+1-a} - b_{k-a}); over a these sum to 2L E b_k <= 2L x e^{Lambda x} by Lemma 2(ii), uniformly in k.) QED

## 4. Proof of Theorem A

Let s <= s' and f convex Lipschitz. By Lemmas 4 and 5, F(s') - F(s) = sum_b (s'_b - s_b)
integral D_b <= 0, i.e. E f(T^{s'}) <= E f(T^s). Taking f(t) = t and f(t) = -t gives equal means;
f(t) = (t-c)^+ gives the stop-loss order; a convex f on [0,inf) is an increasing limit of maxima of
finitely many affine functions (convex, Lipschitz), so monotone convergence gives all convex f. QED

*Remark (pointwise form; not used, and only checked numerically for exponential f).* For one class and
s = s' the same computation indicates, for C^1 convex f:
E[f'(T) M(u)] >= E[f'(T) M(0)] = E[f'(T) M(x)] for every u in [0,x]: the population at an interior
attained-service level is more correlated with T than the population at the ends.

## 5. General size distributions: proofs of S1 and S2

### 5.1 S1 for Erlang mixtures
One class, speeds s = 1 and s' = y/x >= 1. Under Q^{s'} = s' Q the chain is the speed-1 chain run s'
times faster, so by (1.1) T^{s'} = integral_0^x M(Y_{s'u}) du = T(s'x)/s' = T(y) x/y in law, where
T(.) refers to speed 1. Theorem A gives T(y) x/y <=cx T(x); divide by x. QED

### 5.2 S2 for Erlang mixtures
Three classes a, b, d with the same (p, nu) (same B) and lambda_a = lambda_2,
lambda_b = lambda_1 - lambda_2 >= 0, lambda_d = lambda_2 (in general: lambda_d with
rho_d = rho - rho_1). Speeds (1,1,0): classes a and b together are a Poisson stream of rate lambda_1
with sizes B; the n_d class-d individuals never change: they are permanent customers. Under pi,
P(n_d = n, k others) = (1-rho) C(n+k,k) rho_d^n rho_1^k, so n_d is geometric with ratio
rho_d/(1-rho_1) = (rho-rho_1)/(1-rho_1), which is (4.5) for i = 1, and given n_d = n the others are
negative binomial (n+1, rho_1) with i.i.d. types, the stationary law of the PS queue with arrival
rate lambda_1 and n permanent customers (Lemma 1 restricted to n_d = n; thesis Theorem 3.2). By (R),
T^{(1,1,0)} = T_1(x; N^(1)) in law. (Cross-check with the thesis: by Lemma 2 the tagged customer and
each permanent customer head independent identically distributed families, and the negative binomial
configuration splits into n+1 independent geometric ones, so given n the variable is an (n+1)-fold
convolution of T_1(x), as stated in Section 4.4 of the thesis.) In the same way, with speeds (1,0,0)
the permanent customers are those of classes b and d, n_b + n_d is geometric with ratio
(rho_b+rho_d)/(1-rho_a) = (rho-rho_2)/(1-rho_2), and T^{(1,0,0)} = T_2(x; N^(2)) in law. Since
(1,0,0) <= (1,1,0), Theorem A gives T_1 <=cx T_2. QED

### 5.3 Approximation (Lemma 6)
For general B let B_nu be the law of a sum of ceil(nu B) independent Exp(nu) variables (an Erlang
mixture with rate nu, p_k = P(ceil(nu B) = k)). Given B = b this has mean ceil(nu b)/nu in
[b, b+1/nu] and variance <= (b+1/nu)/nu, so B_nu => B weakly and E B_nu -> E B as nu -> inf.

**Lemma 6.** With arrival rates fixed, T_nu(x) => T(x) weakly and E T_nu(x) -> E T(x), for each x;
the same holds for T_i(x; N^(i)).

*Proof.* Cited fact (C1): E exp(-zT(x)) = 1 / sum_{n>=0} z^n alpha_n(x)/n!, alpha_0 = 1,
alpha_1 = x/(1-rho), and for n >= 2
alpha_n(x) = n/(1-rho) sum_{m>=0} C(m+n-2,n-2) rho^m integral_0^x (x-y)^{n-1} B_m(y) dy,
B_m the m-fold convolution of the equilibrium law B_e(y) = integral_0^y (1-B)/E B (thesis (2.1)-(2.3);
(4.6) with rho_i = rho). (C2): the same with alpha_n replaced by gamma_n(x, rho_i) of (4.6) for
T_i(x; N^(i)) (thesis Lemma 4.12). Now rho_nu -> rho; B_{e,nu}(y) -> B_e(y) for every y (bounded
convergence), B_e is continuous, so the convolutions converge pointwise; the sums over m are dominated
by sum_m C(m+n-2,n-2) rhobar^m with rhobar = sup rho_nu < 1 (nu large), and alpha_n <= x^n/(1-rhobar)^n
dominates the sum over n. So the Laplace transforms converge for z >= 0, which is weak convergence.
The means are x/(1-rho_nu) -> x/(1-rho). QED

### 5.4 Conclusion
For c real, (t-c)^+ = t - min(t,c), and min(t,c) is bounded and continuous on t >= 0; so weak
convergence together with convergence of means gives E(T_nu(x)/x - c)^+ -> E(T(x)/x - c)^+. The
inequalities E(T_nu(y)/y - c)^+ <= E(T_nu(x)/x - c)^+ (5.1) and
E(T_{1,nu} - c)^+ <= E(T_{2,nu} - c)^+ (5.2) pass to the limit; the means are equal; this is the
convex order. **S1 and S2 are proved.**

Corollary (the conjecture at the end of Section 4.6 of the thesis): x/(1-rho) <=cx T(x) <=cx x(N+1),
N geometric(rho). The first is Jensen; the second is S2 with rho_2 = 0 (one class, speeds 0 and 1 in
Theorem A: at speed 0 the N customers found are permanent and nobody arrives, so T = x(N+1)).

## 6. S3: the moment orderings

(a) *Theorems 4.15 and 4.19 (non-strict).* t^k is convex on t >= 0, and all moments are finite
(thesis Corollary 4.3; for T_i use E(N^(i)+1)^k < inf and convolution). So S2 gives
v_k^(1)(x) <= v_k^(2)(x) (Theorem 4.15), hence Theorem 4.17 (rho_2 = 0). For Theorem 4.19:
T^(s)(x) = T(sx)/s in law (Section 5.1), so S1 gives E T^(s)(x)^k <= E T(x)^k for s >= 1 and the
reverse for s <= 1.

(b) *Equality cases.* Claim: if 0 <= X <=cx Y, k >= 2 and E X^k = E Y^k < inf, then X and Y have the
same law. Proof: for t >= 0, t^k = k(k-1) integral_0^inf (t-c)^+ c^{k-2} dc, so
E Y^k - E X^k = k(k-1) integral_0^inf [E(Y-c)^+ - E(X-c)^+] c^{k-2} dc with a continuous nonnegative
integrand; if it vanishes the stop-loss transforms agree, and they determine the law. QED
So equality of the k-th moments for one k >= 2 forces equality of the second moments, and:
- Lemma 4.14 / Theorem 4.15: v_2^(i) = 2 gamma_1^2 - gamma_2(x, rho_i) (Corollary 4.13), and
  gamma_2(x, rho_i) = 2/(1-rho) sum_m rho_i^m integral_0^x (x-y) B_m(y) dy is strictly increasing in
  rho_i for x > 0 (the m = 1 coefficient is positive since B_e(y) > 0 for y > 0). Hence
  v_k^(1)(x) = v_k^(2)(x) for some k >= 2 iff rho_1 = rho_2: this is Lemma 4.14, now proved.
- Theorem 4.19: E(T(x)/x)^2 = 2/(1-rho)^2 - 2/(1-rho)^2 integral_0^1 (1-t) R(xt) dt with
  R = (1-rho) sum_m rho^m B_m a distribution function. If this took the same value at x < x' then
  R(xt) = R(x't) for all t in (0,1), so R(y) = R(y x/x') for y < x', so R = R(0) = 1-rho on [0,x'),
  contradicting R(y) >= (1-rho)(1 + rho B_e(y)) > 1-rho (for rho > 0). So the second moment of T(x)/x
  is strictly decreasing in x, and E T^(s)(x)^k = E T(x)^k for some k >= 2 iff s = 1.

## 7. The gap in the thesis's proof of Lemma 4.14

For k = 2 the thesis's argument is correct (v_2 is an explicit strictly monotone function of rho_i).
For k > 2 it has to exclude "(b): v_k^(1)(x) = v_k^(2)(x) although gamma_k(x,rho_1) != gamma_k(x,rho_2)",
i.e. although rho_1 != rho_2. It says that assuming (b) "is the same as" the implication
(4.8): v_k^(1) = v_k^(2) => rho_1 != rho_2, and that (4.8) is "obviously false, since the negation of
(4.8), i.e. rho_1 = rho_2 => v_k^(1) != v_k^(2), is clearly false". This is not a proof: (i) the
statement written is not the negation of (4.8); (ii) the falsity of some other statement says nothing
about (4.8); (iii) what has to be shown is exactly that v_k^(1)(x) = v_k^(2)(x) cannot happen for
rho_1 != rho_2, and this is assumed, not derived: the alternating signs in the recursion of Corollary
4.13 are never dealt with. Theorem 4.15 (no crossing, then compare at x -> inf), Theorem 4.17 and
Theorem 4.19 ("analogous") all rest on it, so their proofs in the thesis are incomplete for k >= 3.
Section 6 replaces them. (For Theorem 4.17 alone, Brandt-Brandt 2011, Theorem 4.3, is an independent
proof.)

## 8. What is cited, what was checked by machine

Cited, not reproved here:
- (C0) standard facts on continuous-time Markov chains: a non-explosive chain is determined by its
  rates; pi Q = 0 implies stationarity; time reversal of a stationary chain; time change by a positive
  function of the state; PASTA; product form of the real-time PS queue (reverified by the computation
  of Lemma 1).
- (C1), (C2): the Laplace transforms of T(x) and T_i(x;N^(i)) for general B (thesis (2.1)-(2.3),
  Lemma 4.12, going back to Yashkov and Ott). Used ONLY in Lemma 6, to pass from Erlang mixtures to
  general B. For Erlang mixtures (a dense class) the proof does not use them.
- thesis Corollary 4.3 and Corollary 4.13 (finiteness and recursion of moments), in Section 6.

Machine checks (numpy/mpmath, floating point; they test the lemmas, they are not part of the proof):
- `check_identity.py`: Lemma 1 (pi Q = 0 to 1e-16), Lemma 2 (family factor independent of the base
  state), and Lemmas 3+5 in the form
  E[e^{th T}M(x)]/E[e^{th T}M(u)] = 1 + (lambda/th) sum_k p_k d_k(u) for exponential, Erlang-2 and two
  mixtures, th of both signs: agreement to 9-10 digits (truncation of the state space).
- `check_classspeed.py`: two classes; product form stationary for all speeds; E e^{th T} decreasing in
  the speed of class b; derivative formula; speed 0 reproduces the thesis's permanent-customer LST
  p v/(1 - q v) with the Coffman-Muntz-Trotter v (8 digits).
- `check_duhamel.py`: Lemma 4 with different speeds for past and future, including s = 0 -> s' = 1.
- `check_cx.py`, `check_kink.py`, `explore1.py`: S1 and S2 tested directly, without the proof, from the
  classical transforms: scaled moments k = 2..8 and stop-loss values for deterministic and exponential
  sizes. No violation (one apparent one at the 2e-4 level was an inversion error next to the atom of
  T at T = x; `check_kink.py` removes the atom and shows monotone values to 1e-6).
