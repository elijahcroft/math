# Can big voters lose more than half their power by splitting up? (settled by others: no)

**In plain words.** In a weighted vote there are some big players and m small ones with one vote each. The big players may split their votes over several names. Y. Gafni, R. Lavi and M. Tennenholtz (IJCAI 2021, [arXiv:2108.09216](https://arxiv.org/abs/2108.09216), Conjecture 1) conjecture that together they never lose more than half of their power (Shapley-Shubik index) by doing so.

> **Settled by others.** The full conjecture was proved on 11 December 2026 in the collection [solved-conjectures](https://github.com/alvinhhh/solved-conjectures/tree/main/results/weighted-voting-splits) by alvinhhh, with a proof reported as fully checked in Lean 4: the big voters always keep at least half of their joint power, and the factor two cannot be improved. What follows is our own earlier, weaker work, kept for the record. (We read the statement and the summary there, not every step.) Two later records, seen only as abstracts: R. Patel, [DOI 10.5281/zenodo.25397862](https://doi.org/10.5281/zenodo.25397862) (18 December 2026), and T. Werby, [DOI 10.5281/zenodo.25473725](https://doi.org/10.5281/zenodo.25473725) (21 December 2026), who gives exact values for one splitting player. Where the text below says "open", read "not proved here".

**What we had.** No counterexample in about 7.7 million exactly computed cases. Proved in these cases: the pieces are at least as many as the small players; the threshold is at most as large as every piece (or the mirror image of this); one big player splits into two pieces. The numbers suggest a sharper bound, 2 - 1/(m+1) instead of 2.

Work of one Claude Fable 5.2. The proofs below were read by one more Claude model but not refereed; a planned second, independent attempt did not take place.

## 1. Exact statement
Game {A, m, T}: big players a_1..a_r (positive integers), m small players of weight 1, 1 <= T <= m + sum a_i.
A random order of all players is drawn; the pivot is the player whose arrival brings the running weight to >= T.
Shapley-Shubik index of a player = chance that it is the pivot. Each big player i replaces itself by pieces
b_i1..b_ic_i (positive integers, sum a_i; pieces of weight 1 allowed); this gives game {B, m, T}.
Write S_A = chance the pivot is a big player in A, S_B = chance the pivot is one of the pieces in B.

    Conjecture 1:   S_A <= 2 * S_B   for every A, m, T and every such B.

Equivalent form: let phi_G be the index of one genuine small player in game G. Since S_G = 1 - m*phi_G,
the conjecture reads  2m*phi_B <= 1 + m*phi_A.

## 2. Is "split everything into single votes" the worst split? NO (refuted, exact)
A = {4}, m = 1, T = 3:  S_A = 1.  B = {2,2}: S_B = 2/3.  Full split B = {1,1,1,1}: S_B = 4/5.
So a partial split is worse than the full split (both programs agree on these three numbers).
Larger gap: A = {2k}, B = {k,k}, m < 2k, T = k + j: S_B = 1 - 2j(m-j+1)/((m+2)(m+1)), about 1/2 for j ~ m/2,
while the full split gives 2k/(2k+m), close to 1 for k large.
Consequence: the conjecture is NOT the statement "S_A <= 2 * (share of votes)". That statement is Theorem 1 of the
paper (R-bar = 2), and it is exactly the full-split case (the paper's Remark 1 says so). What is open is every
partial split.

## 3. What is proved here
Notation: c_B = number of pieces in B (weight-1 pieces included), s = sum a_i, W = s + m.

**Lemma A (many pieces).** S_B >= c_B/(m + c_B). Hence the conjecture holds whenever c_B >= m.
Proof. (1) If player p is at least as heavy as player q then index(p) >= index(q): swap p and q in an order where q
is pivot; if p came after q, p now sits where q was with the same weight in front, so p is pivot; if p came before q,
p now has weight (old weight in front of q) + 1 - w_p < T in front and reaches >= T, so p is pivot. The swap is a
bijection. (2) Every piece weighs >= 1, so each piece has index >= phi_B. (3) m*phi_B + S_B = 1 (exactly one pivot).
So S_B >= c_B*phi_B = c_B(1 - S_B)/m, i.e. S_B >= c_B/(m + c_B). (4) If c_B >= m then S_B >= 1/2 >= S_A/2.  QED
Corollary: the case m = 1 is fully proved (c_B >= 1 always).

**Lemma A' (proportional case, uses the paper's Theorem 1, cited not re-proved).** If S_B >= s/(s+m) then
S_A <= 2s/(s+m) <= 2 S_B.

**Lemma C (low or high threshold).** If T <= every piece of B, then S_B >= S_A. Proof: in both games the first
big-owned player to arrive is the pivot unless T small players arrive before it; the chance that no big-owned player
is among the first T arrivals is C(m,T)/C(m+c,T), which decreases in the number c of big-owned players, and c_B >= r.
By reversal of the order (pivot for T in an order = pivot for W+1-T in the reversed order) the same holds when
W+1-T <= every piece.  QED

**Theorem B (one big player, split into two pieces).** A = {a}, B = {b_1, b_2}, b_1 + b_2 = a, any m >= 1, any T:

    S_B >= S_A/2 + 1/(2(m+2)).     In particular S_A <= 2 S_B.

Proof. (1) In A the pivot is small only if it is the T-th small player with the big one behind it (needs T <= m),
or the (T-a)-th small player with the big one in front (needs T > a). So 1 - S_A = (u + v)/(m+1) with
u = max(0, m+1-T), v = max(0, T-a).
(2) In B place the two pieces among the m small players: (m+2)(m+1) equally likely placements. The pivot is small in
four disjoint ways: T-th small with no piece in front: u(u+1) placements; (T-a)-th small with both in front: v(v+1);
(T-b_i)-th small with piece i in front and the other behind: G(j_i) placements, j_i = T - b_i,
G(j) = j(m+1-j) for 0 <= j <= m+1 and 0 otherwise. So (m+2)(m+1)(1 - S_B) = G(j_1) + G(j_2) + u(u+1) + v(v+1).
(3) Claim: G(j_1) + G(j_2) + u(u - m/2) + v(v - m/2) <= (m+1)^2/2.
 - If u <= m/2 and v <= m/2: the last two terms are <= 0 and G <= (m+1)^2/4.
 - If u > m/2 (the case v > m/2 is its mirror image under T -> W+1-T): then T - 1 = m - u < m/2, so j_i <= m - u
   lies on the increasing part of G, and v <= T - 2 < m/2.
   If v = 0: j_1 + j_2 = 2T - a <= T = m+1-u; negative j_i may be replaced by 0; by concavity
   G(j_1)+G(j_2) <= 2G((m+1-u)/2) = ((m+1)^2 - u^2)/2, so the left side is <= (m+1)^2/2 - u(m-u)/2 <= (m+1)^2/2.
   If v >= 1: j_1 + j_2 = T + v = m+1-u+v, so G(j_1)+G(j_2) <= ((m+1)^2 - (u-v)^2)/2 and the left side is
   <= (m+1)^2/2 - (u+v)(m-u-v)/2 <= (m+1)^2/2, because u + v <= m - 1.
(4) From (2),(3): (m+2)(m+1)(1 - S_B) <= (m+1)^2/2 + (m+2)(u+v)/2, i.e.
1 - S_B <= (m+1)/(2(m+2)) + (1 - S_A)/2, which is the claim.  QED
Checked exactly (lemmas.py): the formulas in (1),(2) and the final inequality for all m <= 40, a <= 40, all T, all
b_1: 762,800 games, no failure, 210 equality cases (so the constant 1/(2(m+2)) cannot be improved).

Lemma A, Lemma C, Theorem 1 and the reversal symmetry were also checked exactly on 276,708 (A,B,m,T) (lemmas.py).

## 4. Computed (exact fractions), no counterexample
- ex1.py, all partitions A of s (parts >= 1, at least one part >= 2), ALL refinements B, all T:
  s <= 11, m <= 9: 344,785 pairs;  s <= 13, m <= 13: 4,013,288 pairs;  s <= 17, m <= 3: 1,888,887 pairs.
- rnd.py, random start plus hill climbing on the ratio, s <= 70, m <= 45, r <= 6: 1,465,009 games.
- Largest ratio for every m, in every run:  **S_A/S_B = 2 - 1/(m+1)**, at A = {m+1}, B = m+1 single votes,
  T = m+1 (this is the paper's Example 1). No game exceeded 2 - 1/(m+1). Equality also at m = 1, A = {2k},
  B = {k,k}, T = k+1 (ratio 3/2).
- brute.py (second program, lists all orderings, written separately): agrees with ex1.py on all 8,003 games with at
  most 8 players in B, and on the examples of Section 2 and the extremal family.
- So the data support a sharper statement (COMPUTED, not proved, and I did not find it in the paper):

      S_A <= (2 - 1/(m+1)) * S_B,   equivalently  phi_B - phi_A <= S_B/(m+1).

  The constant 2 is then never reached in a finite game; it is only a limit as m grows.

## 5. Many small voters (limit; float search only, plus one exact family)
Small voters become a continuous mass 1 arriving at rate 1 on [0,1]; pieces b_j arrive at independent uniform times.
Then 1 - S = sum over sets Q of pieces with x_Q = T - w(Q) in [0,1] of x_Q^|Q| (1-x_Q)^(c-|Q|)
(pieces split to dust join the mass). cont.py / cont2.py (r <= 3, up to 4 pieces each, random hill climbing):
largest ratio found 1.9999999999, always below 2. The value 2 is attained exactly in the limit by A = {2b},
B = {b,b}, T = b + 1/2, any b > 1/2 (S_A = 1, S_B = 1 - 2*(1/2)*(1/2) = 1/2). For three equal pieces I got
4/9 < 1/2 at the points I worked out by hand (not a proved maximum). So in the limit the bound 2 is attained on a whole family, which is why any
proof has to be sharp and why crude estimates fail.

## 6. Where the proof stops
The first unproved case is the paper's own "clean" problem (its Section 7): one big player, m < T <= a, so S_A = 1,
and B any split into c pieces with 3 <= c < m. Needed: the chance that the pivot in B is small is <= 1/2
(sharp form: <= m/(2m+1)). Equivalent walk form: take m-1 unit steps and the c pieces in random order; for a level t
with m <= t < a, the chance that some partial sum equals t is at most (m+c)/(2m+1).
What I tried and why it failed:
- Injection small-pivot orders -> big-pivot orders by swapping the pivot with the nearest piece before (or after)
  it: the map is k-to-1 where k is the length of a run of small players, and that run is long when pieces are few.
- LYM (the sets of weight exactly T-1 form an antichain): gives only phi_B <= 1/(m+c_B), which is Lemma A.
- Reversal symmetry: pairs level T with W-T; the two events are not disjoint, and coincide at T = W/2, which is
  exactly where the extremal family sits.
- Step by step along binary splits: impossible as such, a single player's loss is unbounded (paper, Examples 6, 7),
  and merging can cost an unbounded factor (best partition vs worst partition of the same total reaches 3.86
  already at s = 9, m = 5), so the refinement relation between A and B must be used.
Theorem B's method (count placements, concavity) handles c = 2 for a single big player; for c >= 3 the middle terms
are sums of hypergeometric probabilities at linked points and I have no bound for them.
