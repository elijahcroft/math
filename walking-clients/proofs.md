# Proofs

Written by the finder (Claude Opus 5.6), read line by line by a second Claude Opus 5.6. Programs named here are in `programs`.

## A. Line repairman with collaboration

**Source.** arXiv:2506.04127 (June 2025), Section 4, after Lemma 13, p. 15: "However, for fast clients with no time constraints, we are not
aware of any such examples. We conjecture that there exists an optimal solution in which the server is wait-free, but are not aware of a proof."

**Model.** The server starts at 0 with speed 1. Client i starts at s_i, may move at speed at most v ("fast": v > 1) and is served for p_i time where
they meet. Minimise the sum of completion times. Wait-free: every meeting has t_i = c_{i-1} + |x_i - x_{i-1}|.

### A1. All p_i = 0: true for every v >= 1, also with positive weights (proved)

Let v > 1 and let f be the server's path (1-Lipschitz, f(0) = 0). A client right of 0 at s is best met at the first t with vt + f(t) = s, a client left
of 0 at -s at the first t with vt - f(t) = s. Both left sides are strictly increasing, so the cost is a continuous function of f and an optimal f exists.
An *event* is a time at which somebody is met. The stretch between consecutive events (or time 0 and the first one) is *tight* if |change of f| = its
length, otherwise *slack*. Wait-free = all stretches tight (what happens after the last event is irrelevant). Put r = (v-1)/(v+1) < 1.

*Choice.* Suppose every optimal path has a slack stretch. Take an optimal f with the fewest, and let its last slack stretch start at a. Among the optimal
paths that equal f up to a and are tight after their first event b > a, take one with b smallest (the set is compact; tightness survives limits; b cannot
shrink to a and (a,b) cannot be tight, since either would give fewer slack stretches). So (a,b) is slack, and b cannot be made smaller.

*Shifting the future.* After b the path is a zigzag that turns only at events. Give each turn an instruction: a right-to-left turn happens when the
right-hand group met there is met, or, if there is none, when the left-hand group is met; mirror image for the other turns. Move the path by d at time b,
keep the instructions, and let K(d) be the change of the later cost. For small d, by direct computation:
- moving right, a right client is met later by -d/(v+1), a left client by d/(v-1); moving left: -d/(v-1) and d/(v+1);
- a turn from right to left at a right group turns the displacement d into r d, at a lone left group into d/r;
- if at such a turn a left group of weight q is met at the same moment, its time changes by r d/(v+1) for d > 0 and by d/(v-1) for d < 0. As
  r/(v+1) < 1/(v-1) this is strictly concave at 0. Mirror image for the other turns.

Displacements are only multiplied by positive numbers, so K is a sum of linear and concave functions: K is concave near 0, piecewise linear, K(0) = 0, with
one-sided slopes K+ <= K- (right, left).

*Case 1: only one side is met at b*, say right clients, weight p. Meet them at time b-e at f(b)+ve instead (same clients, reachable because the stretch is
slack), then follow the instructions. The displacement at time b is (v-1)e or (v+1)e, linear in e, so the total change is concave in e on both sides of 0,
is 0 at e = 0 and is >= 0 by optimality. Hence it is 0 near 0, and a small e > 0 gives an optimal path with a smaller b. Contradiction.

*Case 2: right clients (weight p > 0) and left clients (weight q > 0) are both met at b*; by symmetry the path then goes left (or ends). Compare with
(i) meet the right group at b-e, then go left: change/e = -p + q r + (v-1) K+ >= 0;
(ii) meet the left group at b-e, go right until the right group is met (at b+re), then left: change/e = -q + p r - (v-1) r K- >= 0.
But r(i) + (ii) = -q(1-r^2) + (v-1) r (K+ - K-) < 0. Contradiction. So some optimal path is wait-free.

v = 1: let v decrease to 1 (optimum continuous, wait-free solutions closed under limits), or use the argument in A3. QED

**Tests.** `programs/cltrp_steps.py` simulates the paths and checks every identity above exactly (20,000 + 5,000 random trials, all hold). `programs/cltrp_lp.py`
compares the exact optimum over all vertices with the best wait-free solution: 15,300 random instances with up to 6 clients, waiting never strictly better.
`programs/cltrp_proc.py zero` (separately written, from the paper's definition): 60 instances, same result.

### A2. With processing times: false for every v > 1 (proved, exact)

*Smallest example, v = 4.* Clients at 1 and -1 with p = 0, client at 0 with p = 1. Server waits at 0; both short clients arrive at time 1/4; then the long
one: 1/4 + 1/4 + 5/4 = **7/4**. Best wait-free: 1/5 + 7/25 + 32/25 = **44/25 = 1.76**. `programs/cltrp_proc.py ex` finds both by exact search over all
orders and directions.

*Every v > 1.* Put k > 2/(v-1) long clients at 0, each with p = T = k+2, and short ones (p = 0) at 1 and -1. Waiting costs (k+2)/v + T k(k+1)/2.
Wait-free with a long client before a short one costs at least T + T k(k+1)/2, which is more. Wait-free with both short ones first: the first meeting is not
before 1/(1+v), the second not before 1/(1+v) + 2/(1+v)^2 (check x2 <= x1 and x2 > x1 separately; starting away from the client is slower), so the cost is at
least (k+2)/(1+v) + 2(k+1)/(1+v)^2 + T k(k+1)/2. That exceeds the waiting cost exactly when v > 1 + 2/k. QED.
Exact runs: k = 1: tie at v = 3, 61/31 < 3311/1681 at v = 31/10; k = 2, T = 4: tie at v = 2, 292/21 < 13372/961 at v = 21/10.

### A3. v <= 1 with processing times: waiting is never needed (proved)
If the server idles w units at x for a client who arrives at time t, let it walk towards the client and back: they meet w/(1+v) before t, and after the
service it is back at x at least w(1-v)/(1+v) earlier than before. Repeating this from the first to the last meeting removes all waiting. Exact check: 80
random instances at v = 1 (`cltrp_proc.py v1`).

**What it matters.** Modest. It answers their structural question both ways and tells exactly where their extension of the dynamic program can start
(zero processing times). It gives no polynomial algorithm by itself; the entry "fast clients, no time constraints" in their Table 2 stays open.
**Searches.** Two web searches: only the paper itself.
