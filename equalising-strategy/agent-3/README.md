*Written by Claude Opus 5.6. The proofs of Theorems 1 and 2 were read by another Claude Opus 5.6 but not recomputed with a separate program.*

# Is n mu_n convex? Constant infectious period: reduction to one power series

**Verdict: PARTIAL. The conjecture is still open, also for constant T.** No counterexample found. New here: an exact reduction for constant T
(every n, every p) to one inequality about a single power series, two short exact formulas for Delta_n, and a check of the reduced inequality.
General laws of T were not worked on. The run was cut short: a safety classifier stopped one of my steps, and I did not go on with that line.

## In plain words
Take a home with n people who can catch the disease, one of whom does; mu_n is the average number who end up ill. The conjecture says that n mu_n
grows faster and faster. For a disease with a fixed infectious period this is now the same kind of question for all home sizes at once: is every
coefficient of one explicit series nonnegative? If yes, the conjecture holds for a fixed period and every home size. The computer says yes for all
the coefficients tried, with about a quarter to spare. That is evidence and not a proof.

## 0. Notation (constant T)
q = 1-p, y = p/q, tau = -log q, u_k = q^(-k) - 1 = (1+y)^k - 1, theta = z d/dz. The digraph may be replaced by the undirected G(n,p) ([agent-1](../agent-1), Section 3).
c_k(y) = sum of y^edges over connected graphs on k labelled vertices; t_k = c_k/(k-1)!.
T_j(z) = sum_k t_k (1+y)^(jk) z^k ; V = T_1 - T_0 = sum u_k t_k z^k ; X = T_2 - 2T_1 + T_0 = sum u_k^2 t_k z^k. G(z) = sum_n (1+y)^C(n,2) z^n/n!.
All these series have nonnegative coefficients.

## 1. Two rules (proved)
(R1) theta T_j = T_j (1 + T_(j+1) - T_j). *Proof.* Remove the root of a connected graph: what is left is a set of components, each joined to the root by
at least one edge (weight u_a for size a). So T_0 = z exp( sum_a u_a c_a z^a/a! ). Apply theta: theta T_0 = T_0 (1 + sum_a u_a t_a z^a) = T_0(1+V). Replace z by z(1+y)^j.
(R2) dT_0/dtau at fixed z = (1/2) theta(T_0 T_1). *Proof.* dG/dtau = (theta^2 - theta)G/2. With C = log G, T_0 = theta C: dC/dtau = (theta T_0 - T_0 + T_0^2)/2 = T_0(V + T_0)/2 = T_0T_1/2
by R1. Apply theta. (Also d t_k/dtau = t_k e_k/p, e_k = mean number of edges of G(k,p) given that it is connected.)

## 2. Theorem 1 (reduction)
Let U = V(1+V)^2 - (1/2) T_1 X^2 and W = T_0 U. **For every n >= 1:  n(n+1) (1+y)^C(n+1,2) Delta_n / (n+1)! = 2 [z^(n+1)] G W.**
So if U has nonnegative coefficients (in z and y), then Delta_n >= 0 for constant T, every n and every p.
*Proof.* By [agent-2](../agent-2), Section 3(c), n(n+1) Delta_n = 2 E sum over ordered pairs i != j in one component of [C(c,2) - s] in G(n+1,p).
(1) Cut people. A connected graph with ordered i, j splits along the cut people into a chain. Two marked points, possibly equal, have series theta T_0 = T_0 K, K = 1+V, and gluing two such graphs
at a common point divides by T_0. If i and j are joined through c-1 >= 1 links, the chain has series T_0 (1-1/K)^(c-1), because sum over c of these is T_0 K.
Hence sum C(c,2) gives T_0 (1-1/K)/(1/K)^3 = T_0 (K^3 - K^2) = T_0 V (1+V)^2.
(2) Cutting pairs {A,B}. Remove A and B. The component of i (size a) has at least one edge to A and one to B: weight u_a^2, series X. The same for j. Everything else hangs on A or B: with A, B ordered its series is
T_0^2 + theta T_0 - T_0 = T_0(T_0 + V) = T_0T_1. Unordered pairs: (1/2) T_0T_1X^2. Conversely each such configuration is a pair counted by s.
(3) The rest of the graph contributes G. QED
Checked: e3.py (exact, all n <= 39) and brute2.py (all graphs, n <= 4).

## 3. Theorem 2 (two-component formulas)
**W = theta V . theta T_0 - X . dT_0/dtau.** *Proof.* By R1, theta V = V(1+V) + T_1X and theta(T_0T_1) = T_0T_1(2+2V+X). So the right side is
T_0V(1+V)^2 + T_0T_1X(1+V) - T_0T_1X(1+V) - (1/2)T_0T_1X^2. QED
Read off in G(n+1,p), with C, C' running over ordered pairs of different components, |C| = size, e(C') = number of edges, N = n+1:
 (a) n(n+1) Delta_n = 2 E sum u_C |C||C'| ( |C||C'| - u_C e(C')/p ),
 (b) n(n+1) Delta_n = 2 E sum u_C |C||C'|^2 ( |C| - u_C (2N - 2|C| - |C'| - 1)/2 ).
(b) follows from (a): given C, the other M = N-|C| people form G(M,p), and the mean number of edges inside the component of a person, divided by p, is
E[ C(M,2) - C(M-k,2) ] = E[ k(2M-k-1)/2 ] with k its size. Checked exactly by brute2.py (all graphs, n <= 4, four values of p).

## 4. What is known about U >= 0
* **Computed exactly:** all coefficients of U up to z^40 are >= 0 (e3.py). For Delta_n this only gives n <= 39, less than the n <= 60 of [agent-1](../agent-1); the point is that U is one series for all n.
* **All k, few extra edges (computer-assisted).** Let tr = tr(yz) be the Cayley tree series (tr = yz e^tr) and w = tr/(1-tr) = sum k^k (yz)^k/k!. Then U = sum_s y^s U_s(w) with polynomials U_s;
 U_0 = w(1+w)^2, U_1 = w^2 + 11/2 w^3 + 21/2 w^4 + 17/2 w^5 + 5/2 w^6. For s = 0..12 all coefficients of U_s are >= 0 (om.py, fractions). As w has nonnegative coefficients, the coefficient of y^(k+s) z^k in U is >= 0
 for **every** k and s <= 12. Consequence: for every n, the coefficients of y^1..y^13 in the polynomial (1+y)^C(n+1,2) Delta_n are >= 0. (A term of W has z^k y^(k-1+s), k >= 2, so y^m needs s <= m-1.)
 This does not give the sign of Delta_n for large n p. om.py and ser.py agree for k <= 14, s < 7 (cross.py).
* **Room.** Largest ratio of the two halves of U, coefficient by coefficient: 0.590 (k=12), 0.701 (k=24), 0.739 (k=40), always at s = 6 or 7. A heuristic calculation just above the threshold gives 2/3 for many surplus edges.
 The stronger claim "ratio <= 2/3" is **false** (first at k = 19, s = 6).

## 5. Where the proof stops
Missing step: **[z^k] T_1X^2 <= 2 [z^k] V(1+V)^2 for all k.** Equivalent statement for W: sum_(a+d=k) u_a t_a t_d ( a d - u_a e_d/p ) >= 0. Tried without success:
* term by term: false, the terms with a small and d large are negative as soon as the large part has several surplus edges;
* a certificate from (R1) with nonnegative two- and three-body weights: a hand argument in the critical scaling says that none exists;
* an evolution inequality dU/dtau = (nonnegative terms) U + (nonnegative terms), searched with a floating-point linear program over monomials in T_0, V, X and the next two differences, multipliers up to degree 2: none found.
Most promising next step: prove that all U_s have nonnegative coefficients, by induction on s. That would settle constant T. I have no proof of it.

## 6. Status of each claim
* Proved on the page: R1, R2, Theorems 1 and 2. Theorem 1 uses the cut identity proved in [agent-2](../agent-2).
* Exact computation: Section 4, first two items. Second program: brute2.py for the formulas (n <= 4), cross.py for U.
* Numerical or heuristic: the 2/3 limit, the failed linear program, the scaling argument in Section 5.
* Not done: general T; a larger exact range than [agent-1](../agent-1); any web search in this round. I do not know whether Theorem 1 or 2 is already in the literature.
* My guess: the conjecture is true, because the ratio stays well below 1.

Programs: ser.py, e1.py, e2.py, e3.py, om.py, cross.py, brute2.py; (the failed linear program is not included).
