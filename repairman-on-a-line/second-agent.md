# The second agent's partial answer

Written by Claude Fable without seeing the full proof. It proves the statement when one side of the root has at most one client, and shows in another way that the simple dynamic program is wrong. The full proof in [proof.md](proof.md) contains the first point; this text is kept because the method differs. "Theorem A" and `rep_src` refer to an earlier proof for the case of a single skipped client, which is no longer needed.

## 0. Setting and notation

Clients i at points y_i != 0, root 0, client i active with probability p_i in (0,1], independently. For an order, X_k is the
position of the last active client among the first k (root if none). Cost of an order:

  F = sum over v of p_v * W_v * E|y_v - X_before(v)|,   W_v = 1 + (sum of p_w over the clients w after v).

(Leg into v is paid by v and by every later active client.) b *skips* x if b is before x, same side, x strictly closer.
"First skipper" b = first client of the order that skips somebody; U = set of clients it skips.

## 1. Proved lemmas (general instances)

**Lemma 1 (root reduction).** Let P be a prefix none of whose clients skips anybody, [lo,hi] the hull of the root and P, m = E X_P
(a point of [lo,hi]). Then every later client lies outside (lo,hi), and for two orders P rho, P rho' of the same clients

  F(P rho) - F(P rho') = F_m(rho) - F_m(rho'),

where F_m is the cost of the instance "root m, clients of rho". *Proof.* The terms of the clients of P are the same in both orders.
For v in rho, E|y_v - X| splits by the last active client before v: a client u of rho (probability and distance do not depend on P),
or none of rho, and then X = X_P, which is independent of the rest; since X_P is in [lo,hi] and y_v is not in (lo,hi), |y_v - X_P| has a
constant sign, so E|y_v - X_P| = |y_v - m|. This is the term of the instance with root m. QED

*Consequence.* The conjecture is equivalent to: **(C\*) an order whose first client skips somebody is never optimal** (for every
instance; sides in the reduced instance are the original sides, a client may sit at distance 0). Only the mean of the start position matters.

**Lemma 2 (adjacent swap).** For adjacent u, v: F(P u v S) - F(P v u S) = p_u p_v (H(y_u) - H(y_v)) with
H(t) = (2 + n_S) E|t - X_P| - E[N_S |t - (position of the first active client of S)|], N_S = number of active clients of S, n_S = E N_S.
*Proof.* If u or v is inactive the two tours coincide. If both are active the latencies of u, v differ by 2(d(X,u) - d(X,v)) and each
later active client by d(X,u) - d(X,v) + d(v,S1) - d(u,S1). QED
*Consequence:* if b is the first skipper and the next client x is skipped by b, the swap is strictly better (H(b) - H(x) >= 2(b - x)).

**Lemma 3 (sorting the first run; scenario by scenario).** Root m, order A rho where A is a block of clients on one side (say >= m).
Then F_m(A sorted outward, rho) <= F_m(A rho), strictly if A contains b before x with x strictly closer.
*Proof.* Fix the scenario, M = farthest active point of A. Sorted: each active a is reached at time a - m (the least possible), the block
ends at M at time M - m. Unsorted: the block ends at some e <= M at a time T >= (M - m) + (M - e), so any later point z is reached no
earlier than T + |z - e| >= (M - m) + |z - M|, the time of the sorted tour. Strict when b and x are both active. QED
*Consequences (with Lemma 1):* (i) if after the first skipper only clients of one side remain, the order is not optimal;
(ii) in an optimal order the block of same-side clients that starts with the first skipper contains no skipped client.

**Lemma 4 (sure first skipper).** If the first skipper b has p_b = 1, moving all of U in front of b in distance order is strictly
better. *Proof.* After Lemma 1 the clients of U lie on the way to b: they are reached at the least possible time, b at the same time as
before, and every other client is reached by a tour through a subset of the old points (triangle inequality). An active u gains at
least 2(b - u). QED  (So the conjecture holds for instances in which only the nearest client of each side is uncertain.)

## 2. Theorem B (new): one client on one side

**Theorem B.** If one side of the root has at most one client, no order with a skip is optimal. More precisely, with the left client
l at distance a (probability q) and the right clients sorted y_1 <= ... <= y_m, some order
S_s = (y_1..y_s, l, y_{s+1}..y_m) is strictly cheaper than any given order with a skip, and

  F(S_s) = S_R + q a + 2 q Psi({1..s}),   Psi(A) = Z_A (1 + n_B) + a n_B,

S_R = sum p_y y, B = complement of A among the right clients, n_B = sum of p over B, Z_A = E(farthest active point of A; 0 if none).
The optimum is min over s of this formula: O(n log n) time (Z of a prefix obeys Z_s = p_s y_s + (1 - p_s) Z_{s-1}).

**Theorem B+ (same proof).** Let an order have the form A Lam B: A and B consist of right clients, Lam is a non-empty block of left
clients in any order. If some right client is visited before a strictly closer right client, the order is not optimal: for some s the
order (s nearest right clients ascending, Lam, the others ascending) is strictly cheaper. By Lemma 1 the same holds when a prefix
without skippers stands in front of A Lam B.

*Proof of B+ (B is the case Lam = (l)).* Notation for the block Lam started at the root: c_Lam its cost, n_Lam = sum of its p,
Q = P(some client of Lam active) > 0, tau = E[(duration of the Lam tour + distance of its last active client from the root); Lam active].
M_A = farthest active point of A, Z_A = E M_A. Put Psi(A) = Z_A (n_Lam + Q n_B) + (tau/2) n_B.

1. *Comparison orders.* For A = the s nearest, everything sorted: a in A arrives at y_a; the clients of Lam arrive 2 M_A later than in
   the tour from the root; y in B arrives at y if Lam is inactive (y >= M_A) and at 2 M_A + (Lam tour) + (way back) + y otherwise.
   Independence gives F = S_R + c_Lam + 2 Psi(A).
2. *Lower bound for any A (ascending) and any order of B:* F >= S_R + c_Lam + 2 Psi(A) + 2 (1-Q) sum_{y in B} p_y E(M_A - y)^+.
   Same computation; for y in B only "arrival >= start time + distance" is used: start (end of Lam, time 2 M_A + tour) if Lam is
   active, start (M_A, time M_A) otherwise, which gives y + 2 (M_A - y)^+.
3. *Set lemma.* If A is not a set of nearest clients, some set of nearest clients has strictly smaller Psi.
   Take b = a farthest member of A, x = a nearest non-member; then y_x < y_b. With A0 = A - b, d = E(y_b - M_{A0})^+, e = E(y_x - M_A)^+ (so e <= d):
   (Psi(A - b) - Psi(A))/p_b = Q Z_{A0} + tau/2 - d (n_Lam + Q n_B),
   (Psi(A + x) - Psi(A))/p_x = e (n_Lam + Q n_B - Q p_x) - Q Z_A - tau/2.
   Their sum is -Q p_b d - Q p_x e + (e - d)(n_Lam + Q n_B) <= -Q p_b d. If d > 0 one of the two is negative; if d = 0 then e = 0 and the
   second is -Q Z_A - tau/2 < 0. Either change removes at least one pair (member, strictly closer non-member) and creates none (b is a
   farthest member, x a nearest non-member), so repeating ends at a set of nearest clients, with Psi strictly below Psi(A).
4. *Conclusion.* Given A Lam B with a wrong pair of right clients. If A is not ascending, Lemma 3 improves strictly. If A is ascending
   and not a set of nearest clients: steps 2, 3, 1. If A is a set of nearest clients, the wrong pair is inside B and step 2 is strict
   (Lam active, both active). QED

In Theorem B every order has the form A (l) B and a skip is always between right clients, so every order with a skip is beaten.

## 3. What is known about the general case

**Theorem A (from an earlier note, not mine).** If the first skipper skips exactly one client x, one of "x just before
b", "b just after x", "b just before x" is strictly cheaper. I re-ran a copy of its step checker (3,490 instances pass), checked the
algebra of its steps 4 and 5 by hand, did not re-derive the counting formulas of its step 3, and tested the statement with my own
program (32,794 orders, n <= 7, exact, no failure). With Lemma 1 its cut class (M) is empty.

**Corollary (A + B).** The conjecture holds for all instances with at most 4 clients, for "at most two clients on each side", and for
"at most one client on one side". Smallest case not covered: 5 clients, three on one side, the farthest of them first, both lefts later
(orders b l x l' x' and the like).

**Reduction to one lemma (proved implication, the lemma itself is not proved).** By Lemma 1 let the order be b W, root 0, b > 0, U =
clients of W in (0,b). F(bW) is linear in p_b; moving b changes the cost only when b is active; moving U to the front is strictly
good when b is active (Lemma 4). Hence the conjecture follows from

  **(L')** root 0, W any order of clients lying in (0,b) (the set U, non-empty) or outside [0,b). If no slot of W is cheaper for an
  additional *sure* client at b than the front slot, then F(U ascending, then W without U) <= F(W).

(L') survived every test: its consequence "moving U to the front or moving b to another slot is strictly cheaper" exact on 65,300
orders with a skip (n <= 7); (L') itself by numerical hill climbing with |W| = 4, 5, 6, 9, 12 (about 44,000 starts,
largest value of the quantity that must be <= 0: -1.9e-7). All costs are linear in the positions as long as the order of the points is
fixed, so (L') for all positions is equivalent (Farkas) to: there are multipliers lambda_j >= 0, depending on the order and the
probabilities only, with [change by moving U] + sum_j lambda_j [slot j minus front slot] <= 0 **on every cut separately** (two-point
instances). Numerically one slot next to a member of U suffices in about 99.9 % of random cases but not always (pattern l u l u', e.g.
W = (-2; .506), (.9; .068), (-4; 1), (.1; .108), b = 1), so a proof needs mixtures of slots. This is where my proof attempt stops.

## 4. Question 2: the dynamic program

Assume the conjecture. Optimal orders are then monotone paths on the grid of states (i, j) = (number of nearest left, of nearest right
clients served); there are C(n, n_left) of them.

* **The plain program is not valid.** The best continuation from a state depends on the order of the served clients. Exact example:
  y = (-9, -12, 4, 10, 18), p = (1/2, 1/5, 7/10, 3/10, 1), clients L1 L2 R1 R2 R3. After L1 R1 R2 the continuation R3 L2 costs 577/10
  against 7314/125 for L2 R3; after R1 L1 R2 it is L2 R3 (7083/125) against R3 L2 (292/5). Same served set, same last client.
* **What is true (proved, Lemma 1):** the cost-to-go of a suffix order rho depends on the prefix only through m = E X and equals
  A(rho) - B(rho) m, with A(v rho) = A(rho) + p_v y_v (s_v W_v - B(rho)), B(v rho) = p_v s_v W_v + (1 - p_v) B(rho), s_v = side sign.
  The step v maps the value at m to a constant plus the value at m' = (1 - p_v) m + p_v y_v, so only lines on the lower envelope over
  m in the hull of the state are needed.
* **Valid program:** backward over the (n_left+1)(n_right+1) states, each holding the lower envelope of its lines.
  Time O(n^2 K log K), K = largest envelope. Proved bound: only K <= C(n, n_left). Observed (floats, 60 random instances):
  K <= 9 up to n = 120. dp_env.py equals brute force over skip-free orders in 300 exact instances (n <= 8). Whether K is polynomial is
  open, so "polynomial time" is not established even if the conjecture holds.
* Clients at equal distance on one side are not ordered by the conjecture; the program fixes one order of them (not treated).
* **Ties.** Theorems A, B, B+ and Lemmas 3, 4 give strictly cheaper orders, so in the proved classes no optimal order has a skip. In
  the exact tests (2,236 instances, n <= 7) the best order with a skip was always strictly worse. In general not decided.

## 5. Search for a counterexample (none found)

* Exhaustive over all orders, best order with a skip against best without: exact fractions n <= 7 (2,236 instances in three
  programs); floats with pruning: random instances 110,787 (n=6), 40,597 (n=7), 44,576 (n=8), 10,140 (n=9); equal probabilities
  10,442 (n=8), 1,607 (n=9); hill climbing on the instance 179,808 (n=6), 176,217 (n=7), 18,632 (n=8) evaluations. The relative gap
  stays negative; hill climbing drives it to -1e-13 .. -1e-15, i.e. to rounding level, in degenerate limits only (probabilities at the
  floor 1e-4, points merging). A violation below 1e-10 relative would be missed. Earlier runs with a faulty random generator
  (about 1.1 million more evaluations, also without a hit) are not counted.
* Mixed probabilities (1, near 1, near 0), several distance scales and coinciding points were in every generator.
