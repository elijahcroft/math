# Two partial results on the covering conjecture for the first Lee-Yang zero

Reference: Y. Watanabe, "A Covering Conjecture for the First Lee-Yang Zero of the Ferromagnetic Ising Model", arXiv:2612.02542v1 (1 Dec 2026), called "the paper" below. Everything not marked "paper" is proved here. The statements taken from
the paper were compared with its text but not proved again.

## 0. Setting and notation

Graphs are finite, without loops, possibly with parallel edges. Every edge has a coupling J_e > 0.
For a graph X and complex fields h on V(X),

    Z_X(h) = sum over sigma in {+1,-1}^V(X) of exp( sum_{e=uv} J_e sigma_u sigma_v + sum_u h_u sigma_u ),   Z_emptyset = 1.

A *direction* is a nonzero vector lambda in [0,infinity)^V. F_X(y) = Z_X(iy) for real y;
t_X(lambda) = first positive zero of t -> F_X(t lambda). For a cover pi: H -> G, couplings and directions are pulled back.
For nonempty S in V(X), P_{X,S}(t) is the sum over configurations with sigma = +1 on S of w_X(sigma) e^{i t <lambda,sigma>};
when it has no real zero, Psi_{X,S} is its continuous argument with Psi_{X,S}(0) = 0, and psi_{X,v} = Psi_{X,{v}}.

Throughout sections 1-5: G is connected, v is a vertex of G, Y = G - v, lambda is a direction on G, T_G = t_G(lambda),

    r_u = sum of J_e over the edges e joining u and v   (u in V(Y)),        h(t) = r + i t lambda   on V(Y).

For A in V(Y) write  z_A(t) = Z_{G[A]}( h(t) restricted to A ).

### Results of the paper that are used (with their hypotheses)

* (P1) Lemma 2.9. First zeros of a disjoint union; every component H' of a cover of a connected graph G is a cover of G,
  and pi^* lambda is nonzero on H'.
* (P2) Theorem 2.10 (Camia-Jiang-Newman, with the erratum cited in the paper; any graph, no connectivity). First statement:
  if 0 <= J_e <= J'_e for all e, then t_X(J', lambda) <= t_X(J, lambda). Second statement: for couplings J >= 0 and spins
  sigma_{v_1},...,sigma_{v_2k} (repetitions allowed) the zero-field Ursell function u_2k satisfies (-1)^{k-1} u_2k >= 0,
  and (-1)^{k-1} u_2k is nondecreasing in each J_e.
* (P3) Lemma 2.12 and formula (2.4), valid for every graph with J >= 0 (the paper notes that connectivity is not used):
  for 0 <= t < t_X(lambda), the imaginary magnetization M_{X,v}(t lambda) = -(d/dy_v) log F_X at y = t lambda equals the
  convergent series sum_{k>=1} a_k t^{2k-1},
  a_k = (1/(2k-1)!) sum_{j_1..j_{2k-1} in V(X)} (-1)^{k-1} u_2k(sigma_v, sigma_{j_1},...,sigma_{j_{2k-1}}) lambda_{j_1}...lambda_{j_{2k-1}}.
* (P4) Lemma 2.22 / Lemma 4.6 (induced subgraphs; J >= 0, no connectivity): if A in V(X) then
  F_{X[A]}(t lambda|_A) > 0 for 0 <= t < t_X(lambda); hence t_{X[A]}(lambda|_A) >= t_X(lambda) when lambda|_A != 0.
* (P5) Lemma 2.27, for X connected with positive couplings, lambda a direction on X, S nonempty:
  (i) P_{X,S} has no real zero, and Psi'_{X,S}(t) >= sum_{x in S} lambda_x, Psi'_{X,S}(t) > 0;
  (ii) psi_{X,v}(t_X(lambda)) = pi/2 and 0 <= psi_{X,v} < pi/2 on [0, t_X(lambda));
  (iii) M_{X,v}(t lambda) = tan psi_{X,v}(t) for 0 <= t < t_X(lambda);
  (iv) P_{X,v}(t) = e^{i t lambda_v} Z_{X-v}(r^{(v)} + i t lambda) (an identity valid for every graph).
* (P6) Lemma 2.28, for X connected with all J_e > 0, lambda a direction on X, S in V(X), s = |S| >= 1:
  Psi_{X,S}(t) < s pi/2 for 0 <= t < t_X(lambda); and if s >= 2 also Psi_{X,S}(t_X(lambda)) < s pi/2.
* (P7) Lemma 3.3 and the discussion after Definition 3.2 (split presentations), used only in Corollary 4.
* (P8) Theorem 4.2 with Lemma 4.1 and Lemma 4.3(ii) (two-sheeted identity; any graph, J >= 0, all complex h), used only in
  sections 5-6.
* (P9) Proposition 12.3(i): for a connected two-sheeted cover and S = {x,x'} a fibre, Im P_{H,x} = Im P_{H,S}. (The proof
  in the paper, via the sheet-exchanging automorphism, works verbatim for every pulled-back direction.)

## 1. Monotonicity of the pinned phase

**Lemma 1.** Let G'' be a connected graph, v a vertex, G' a connected induced subgraph containing v, and lambda a direction
on G''. Then for 0 <= t <= t_{G''}(lambda):

    t lambda_v <= psi_{G',v}(t) <= psi_{G'',v}(t) <= pi/2 .

(Here psi_{G',v} is taken with lambda restricted to G'; if that restriction vanishes, P_{G',v} is a positive constant and
psi_{G',v} = 0.)

*Proof.* If lambda vanishes on G' then lambda_v = 0, psi_{G',v} = 0, and psi_{G'',v} >= 0 by (P5)(i); the upper bound is (P5)(ii).
Otherwise (P5)(i) for G' gives psi_{G',v}(t) >= t lambda_v. By (P4), t_{G'} >= t_{G''} =: T''. Let 0 <= t < T''.
Both phases lie in [0, pi/2) by (P5)(ii), and tan psi = M by (P5)(iii), so it suffices to show
M_{G',v}(t lambda) <= M_{G'',v}(t lambda). Let G''_0 be G'' with the couplings of all edges that have an end outside V(G')
set to zero; it is the disjoint union of G' and isolated vertices. Then F_{G''_0} = F_{G'} times a function not depending on
y_v, so M_{G''_0,v} = M_{G',v}. At zero field the spins of G''_0 outside G' are independent of everything else, so an Ursell
function u_2k(sigma_v, sigma_{j_1},...) of G''_0 vanishes if some j_i lies outside V(G') and equals the Ursell function of G'
otherwise. By (P2), each term of a_k in (P3) is therefore no larger for G''_0 than for G'' (and the terms of G'' are >= 0).
Both series converge for 0 <= t < T'': for G'' by (P3), and for G''_0 by (P3) because t_{G''_0}(lambda) >= T'' by the first
statement of (P2). Hence M_{G',v}(t lambda) = M_{G''_0,v}(t lambda) <= M_{G'',v}(t lambda). The case t = T'' follows by
continuity of both phases. QED

## 2. Ratios of partition functions of induced subgraphs

**Lemma 2.** Let B in V(Y) be a union of connected components of Y, and A in B. Then for 0 <= t <= T_G:
z_B(t) != 0 and

    Im [ ( z_A(t) / z_B(t) )^2 ] <= 0 .

Moreover z_B has a continuous argument theta_B with theta_B(0) = 0, theta_B nondecreasing, 0 <= theta_B(t) <= pi/2 - t lambda_v,
and psi_{G,v}(t) = t lambda_v + sum over the components C of Y of theta_C(t).

*Proof.* Every component of Y has a vertex adjacent to v, so G'' = G[B + v] is connected, and by (P5)(iv)
z_B(t) = e^{-i t lambda_v} P_{G'',v}(t). If lambda vanishes on G'' all quantities are positive reals and there is nothing to
prove. Otherwise z_B != 0 by (P5)(i), theta_B = psi_{G'',v} - t lambda_v is nondecreasing, and by (P4) T_G <= t_{G''}, so
theta_B(t) <= pi/2 - t lambda_v on [0, T_G] by (P5)(ii). For B = V(Y) this is the formula for psi_{G,v}, since z_{V(Y)} is the
product of the z_C.

Split the components of G[A] into those containing a neighbour of v (union A_1) and the others (union A_0);
z_A = z_{A_0} z_{A_1}. On A_0 the real field r vanishes, so z_{A_0}(t) = F_{G[A_0]}(t lambda), which is > 0 for t < T_G and
>= 0 at T_G by (P4). The graph G' = G[A_1 + v] is connected, and z_{A_1}(t) = e^{-i t lambda_v} P_{G',v}(t) has continuous argument
theta_{A_1} = psi_{G',v} - t lambda_v. By Lemma 1 (G' is an induced subgraph of G'', and T_G <= t_{G''}),

    0 <= theta_{A_1}(t) <= theta_B(t) <= pi/2       (0 <= t <= T_G).

Hence z_A/z_B = rho e^{i(theta_{A_1} - theta_B)} with rho >= 0 and theta_{A_1} - theta_B in [-pi/2, 0]; its square has
nonpositive imaginary part. QED

Remarks. (a) z_A can vanish, but only at t = T_G and only through the factor z_{A_0}; the inequality is then trivial.
(b) No assumption on the cycles of G is used in Lemmas 1 and 2.

## 3. Pieces that are cyclic gluings of a split graph

Let C be a connected graph, w a vertex of C, and E_R a set of edges of C at w. The split graph D is obtained by replacing w
by two vertices L, R, the edges of E_R being attached to R and the other edges at w to L. Put I = V(C) - {w} (the inner
vertices); D has no edge joining L and R. For k >= 1 let C_k be the graph obtained from copies D^(1),...,D^(k) by identifying
R of D^(i) with L of D^(i+1) (indices mod k). C_1 = C, and C_k -> C is a k-sheeted cover.

For complex fields h on V(C) and s, q in {+1,-1} let

    T_{sq} = sum over configurations of D with sigma_L = s, sigma_R = q of exp( sum_{e in E(D)} J_e sigma sigma + sum_{u in I} h_u sigma_u ),
    M_{sq} = e^{h_w s} T_{sq}.

**Lemma 3 (trace).** Z_{C_k}(pi^* h) = tr(M^k); in particular Z_C(h) = tr M. Also det M = T_{++}T_{--} - T_{+-}T_{-+}.

*Proof.* Sum first over the inner spins of each copy, then over the spins s_1,...,s_k of the identified vertices:
Z_{C_k} = sum prod_i e^{h_w s_i} T_{s_i s_{i+1}} = tr M^k. The factors e^{h_w s} cancel in the determinant. QED

**Lemma 4 (determinant expansion).** There are numbers d(U) >= 0, U in I, depending only on the couplings, such that for
all complex h

    det M = sum_{U in I} d(U) * Z_{C - w - U}(h)^2 .

Explicitly d(U) = 2^{|U|+1} * sum of prod_e (2J_e)^{n_e}/n_e! over the currents n (nonnegative integer vectors) on
D[U + {L,R}] whose support is connected with vertex set U + {L,R} and whose odd-degree vertices are exactly L and R.

*Proof.* Write the products T_{++}T_{--} and T_{+-}T_{-+} as sums over pairs (sigma, sigma') of configurations of D and put
s = (sigma + sigma')/2, q = (sigma - sigma')/2, so that at every vertex (s,q) is one of (+-1, 0), (0, +-1), and
sigma_a sigma_b + sigma'_a sigma'_b = 2(s_a s_b + q_a q_b), sigma_u + sigma'_u = 2 s_u. In both products s_L = s_R = 0 and
q_L = 1; q_R = +1 in the first and -1 in the second. Group the terms by Q = {u in I : s_u = 0}. An edge contributes through
s only if both ends are outside Q + {L,R}, and through q only if both ends are inside. Therefore

    det M = sum_{Q in I} A_{I - Q}(h) B(Q),
    A_W(h) = sum_{s in {+-1}^W} exp( 2 sum_{e in E(C[W])} J_e s s + 2 sum_{u in W} h_u s_u ),
    B(Q) = sum_{q in {+-1}^{Q + R}, q_L = 1} q_R exp( 2 sum_{e in E(D[Q+{L,R}])} J_e q q ).

Expanding the exponentials in B(Q) and summing over q gives B(Q) = 2^{|Q|+1} sum w(n) over the currents n on D[Q + {L,R}]
with even degree at every vertex of Q and odd degree at R (hence at L), w(n) = prod (2J_e)^{n_e}/n_e!. The connected component
of the support of such an n that contains R has an even number of odd-degree vertices, so it contains L; let U be its vertex
set minus {L,R}. The rest of n is an arbitrary current with all degrees even on D[Q - U] = C[Q - U], and conversely. Hence

    B(Q) = sum_{U in Q} d(U) E(Q - U),     E(Q') = 2^{|Q'|} sum of w(n') over the even currents n' on C[Q'] .

The same two-replica computation applied to Z_{C[W]}(h)^2 (all pairs of configurations, no pinned vertices) gives
Z_{C[W]}(h)^2 = sum_{Q' in W} A_{W - Q'}(h) E(Q') for every W (this is (4.6) of the paper). With W = I - U,

    det M = sum_U d(U) sum_{Q' in I - U} A_{(I-U) - Q'}(h) E(Q') = sum_U d(U) Z_{C[I - U]}(h)^2 .

All series converge absolutely (sum_n w(n) = prod e^{2J_e}). QED

**Lemma 5 (a polynomial identity).** For a 2x2 complex matrix M with tr M != 0 and k >= 1,

    tr(M^k) = (tr M)^k * q_k(x),   x = det M / (tr M)^2,   q_k(x) = prod_{j=1}^{floor(k/2)} ( 1 - 4 cos^2( (2j-1) pi / (2k) ) x ).

*Proof.* p_j = tr M^j satisfies p_j = (tr M) p_{j-1} - (det M) p_{j-2}, p_0 = 2, p_1 = tr M (Cayley-Hamilton). Hence
p_k = (tr M)^k q_k(x) with q_0 = 2, q_1 = 1, q_j = q_{j-1} - x q_{j-2}; q_k is a polynomial of degree at most floor(k/2) with
q_k(0) = 1, and q_k(x) = mu_+^k + mu_-^k where mu_+- are the roots of mu^2 - mu + x. For x = 1/(4 cos^2 phi), cos phi != 0,
the roots are e^{+-i phi}/(2 cos phi), so q_k(x) = 2 cos(k phi)/(2 cos phi)^k, which vanishes for phi = (2j-1)pi/(2k),
j = 1..floor(k/2). These are floor(k/2) distinct roots, which gives the product. QED

**Proposition 6 (pieces).** In the setting of section 0, let C be a connected component of Y, w a vertex of C, E_R a set
of edges of C at w, and k >= 1. Give C_k the pulled-back fields h(t). Assume Z_{C_k}(h(t)) != 0 for 0 <= t <= T_G. Then
the continuous arguments omega of Z_{C_k}(h(t)) and theta_C of Z_C(h(t)) (both vanishing at t = 0) satisfy

    0 <= omega(t) - k theta_C(t) <= floor(k/2) pi        (0 <= t <= T_G).

*Proof.* By Lemma 3, Z_C(h) = tr M and Z_{C_k}(h) = tr M^k; tr M != 0 on [0, T_G] by Lemma 2. By Lemma 4,

    x(t) = det M / (tr M)^2 = sum_{U in I} d(U) ( z_{V(C) - w - U}(t) / z_{V(C)}(t) )^2 ,

and by Lemma 2 (with B = V(C)) every term has nonpositive imaginary part: Im x(t) <= 0 on [0, T_G]. By Lemma 5,
Z_{C_k}/Z_C^k = prod_j f_j(t) with f_j = 1 - c_j x, 0 < c_j < 4. Each f_j is continuous, has Im f_j >= 0, and does not vanish
(the product does not). At t = 0 the fields are real, M has positive entries, so
(tr M)^2 - 4 det M = (M_{++} - M_{--})^2 + 4 M_{+-}M_{-+} > 0, i.e. x(0) < 1/4 and f_j(0) > 0. A continuous path in the closed
upper half-plane minus the origin that starts on the positive real axis has continuous argument in [0, pi]. Summing over j
gives the claim. QED

Lemma 4 and Proposition 6 do not use any assumption on the cycles of C.

## 4. First theorem

**Theorem A.** Let G be a connected graph with couplings in (0, infinity), v a vertex, lambda a direction, and pi: H -> G a finite
cover such that for every component C of G - v, every connected component of pi^{-1}(C) is isomorphic over C to a cyclic
gluing C_k of a split graph of C (section 3; k = 1 means a copy of C). Then for every connected component H' of H, with m'
sheets and S' = pi^{-1}(v) in H':

    Psi_{H',S'}(t) >= m' psi_{G,v}(t)      for 0 <= t <= t_G(lambda),

and consequently t_H(pi^* lambda) <= t_G(lambda), with equality only if the cover is trivial.

*Proof.* H' is a connected m'-sheeted cover of G and pi^* lambda is a direction on it (P1). No edge joins two vertices of S'.
A vertex x of H' - S' over u has exactly one edge to S' for every edge joining u and v, so pinning S' to +1 puts the real field
r_u on x, and

    P_{H',S'}(t) = e^{i t m' lambda_v} * prod_X Z_X(h(t)),

the product over the connected components X of H' - S' = (pi|H')^{-1}(G - v), each with the pulled-back field. Each X is a
component of pi^{-1}(C) for one component C of G - v, hence of the form C_k with k = k_X, and for each C the numbers k_X of
the pieces over C add up to m'. By (P5)(i), P_{H',S'} has no real zero, so no Z_X(h(t)) vanishes, and Proposition 6 applies:
omega_X >= k_X theta_C on [0, T_G]. With Lemma 2,

    Psi_{H',S'}(t) = m' t lambda_v + sum_X omega_X(t) >= m' ( t lambda_v + sum_C theta_C(t) ) = m' psi_{G,v}(t).

At t = T_G = t_G(lambda) this gives Psi_{H',S'}(T_G) >= m' pi/2 by (P5)(ii). If t_{H'} > T_G, (P6) gives
Psi_{H',S'}(T_G) < m' pi/2, a contradiction; so t_{H'} <= T_G. If m' >= 2 and t_{H'} = T_G, the second part of (P6) gives the
same contradiction; so t_{H'} < T_G when m' >= 2. A component with one sheet is a copy of G. By (P1), t_H = min t_{H'} <= T_G,
with equality only if all components have one sheet, i.e. the cover is trivial. QED

**Corollary 7.** Let G be connected and v a vertex such that every component of G - v has at most one cycle (a pair of
parallel edges counts as a cycle). Then for all couplings in (0, infinity), all finite covers H -> G and all directions lambda,
t_H(pi^* lambda) <= t_G(lambda), with equality only for trivial covers. In particular Conjecture 1 of the paper holds for G.
Examples: all wheels (v = hub), and more generally a vertex joined arbitrarily, with multiplicities, to a disjoint union of
unicyclic graphs and trees.

*Proof.* Let C be a component of G - v. If C is a tree, pi^{-1}(C) is a union of copies of C (k = 1). Otherwise let f be an
edge of the cycle of C and w an end of f. C - f is a tree, so the cover is trivial over C - f, and by (P7) the restriction of
pi to C is split at w with E_R = {f}; by the discussion after Definition 3.2 of the paper, pi^{-1}(C) is obtained from copies
of the split graph D by identifying R of the i-th copy with L of the tau(i)-th copy, so its components are the graphs C_k,
one for each cycle of tau of length k. Theorem A applies. QED

Remark. The intermediate inequality Psi_{H,S} >= m psi_{G,v} is not true for general bases: for G - v a triple edge and
directions with lambda_v = 0 it fails at t = t_G (numerical, one instance confirmed with 60 digits). So the method
is limited to classes of pieces for which an analogue of Proposition 6 holds.

## 5. Two-sheeted pieces

For a two-sheeted cover X -> C with sign vector epsilon (paper, section 4.1), a cycle is *negative* if the product of its
signs is -1, equivalently if its preimage is connected.

**Proposition 8.** Let B in V(Y) be a union of components of Y and X -> G[B] a two-sheeted cover such that G[B] has no two
vertex-disjoint negative cycles. Give X the pulled-back fields h(t) and assume Z_X(h(t)) != 0 on [0, T_G]. Then the
continuous argument omega of Z_X(h(t)) satisfies 0 <= omega(t) - 2 theta_B(t) <= pi on [0, T_G].

*Proof.* (P8): Z_{G[B]}(h)^2 = sum over families U* of pairwise disjoint nonempty subsets of B of
prod_{U in U*} D_eps(U) * Z_{X_{B - union U*}}(pi^* h), with D_eps(U) >= 0, and D_eps(U) = 0 unless G[U] contains a negative cycle
(Lemma 4.3(ii) with Lemma 4.1). By hypothesis a family with nonzero coefficient has at most one member U, and then G[B - U]
has no negative cycle, so the induced subcover over B - U is trivial on every component and its partition function is
Z_{G[B-U]}(h)^2. Hence

    Z_X(pi^* h) = z_B^2 - sum_U D_eps(U) z_{B-U}^2 ,      Z_X/z_B^2 = 1 - sum_U D_eps(U) (z_{B-U}/z_B)^2 .

By Lemma 2 the right side has nonnegative imaginary part on [0, T_G]; it is positive at t = 0 and never zero. As in
Proposition 6 its continuous argument stays in [0, pi]. QED

Consequently Theorem A remains true if, over some components C of G - v, the pieces are allowed to be connected two-sheeted
covers of C without two vertex-disjoint negative cycles (use Proposition 8 with B = V(C) in place of Proposition 6).

## 6. Second theorem (Conjecture 12.1 of the paper for a class of two-sheeted covers)

**Theorem B.** Let G be connected with couplings in (0, infinity), pi: H -> G a connected two-sheeted cover, v a vertex of G
such that G - v has no two vertex-disjoint negative cycles, S = pi^{-1}(v) = {x, x'}, and lambda a direction. Then

    0 <= Psi_{H,S}(t) - 2 psi_{G,v}(t) <= pi   on [0, t_G(lambda)],    and    psi_{H,x}(t_G(lambda)) >= pi,  psi_{H,x'}(t_G(lambda)) >= pi.

In particular, if G has no two vertex-disjoint negative cycles, then (12.1) of the paper holds at every vertex of H
(Conjecture 12.1 for this cover; lambda = 1).

*Proof.* P_{H,S}(t) = e^{2 i t lambda_v} Z_{H-S}(pi^* h(t)), and H - S -> Y is a two-sheeted cover. H is connected, so
P_{H,S} has no real zero (P5)(i). Proposition 8 with B = V(Y) and Lemma 2 give the first claim. At T = t_G(lambda),
Psi_{H,S}(T) >= 2 psi_{G,v}(T) = pi. Since Psi_{H,S} is continuous with Psi_{H,S}(0) = 0, there is t* in (0, T] with
Psi_{H,S}(t*) = pi, so Im P_{H,S}(t*) = 0, and by (P9) Im P_{H,x}(t*) = 0, i.e. psi_{H,x}(t*) is a multiple of pi. As
psi_{H,x} is strictly increasing from 0 (P5)(i), psi_{H,x}(t*) >= pi, hence psi_{H,x}(T) >= pi. The same for x'. QED
