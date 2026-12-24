# Numbering a network: sums against differences

**In plain words.** Give every point of a network its own whole number. On each connection write the *sum* of its two numbers, and count how many different sums appear. Do the same with *differences*. With the best numbering for each, can differences ever need more values than sums?

**Source.** J. Haslegrave, "Sum index, difference index and exclusive sum number of graphs" (2023), Conjecture 5.3 in [arXiv:2104.06959v3](https://arxiv.org/abs/2104.06959), Conjecture 4 in the printed version: "Every graph G satisfies dif(G) ≤ sum(G)." It is the upper half of a conjecture of Harrington, Henninger-Voss, Karhadkar, Robinson and Wong (Conjecture 1.2 there); Haslegrave had disproved the lower half. For networks without odd cycles it is known to be true.

**Result: false.** For every k ≥ 4 there is a network that needs only k different sums but at least k+1 different differences. A small example has 86 points and 139 connections: 4 sums are enough, 4 differences are not.

**The idea.** Take points with whole-number coordinates and join two of them when they add up to twice a unit vector. By construction there are only k sums. A certain piece with 7 points forces two independent relations between the differences. After that, the labels that k differences can reach within R steps grow only like R^(k-2), while the network has about R^(k-1) points within R steps. So a large enough ball does not fit.

## Proof
sum(G) and dif(G) are the least numbers of different values of f(u)+f(v) and of |f(u)-f(v)| over the edges, over all injective f: V(G) → Z.

**Theorem.** For every k >= 4 there is a finite connected graph F with sum(F) = k and dif(F) >= k+1.

### The graphs
Fix k >= 4. V = { v in Z^k : v_1+...+v_k = 1, v_1,v_2,v_3 odd, all other v_i even }. Join v and w when v+w = 2e_i for some i.
(v = w would need v = e_i, which is not in V.) Every vertex v has exactly the k neighbours 2e_i - v.

*Sum index.* Let F be a finite induced subgraph containing a vertex with all its k neighbours. Put f(v) = v.(1,B,B^2,...,B^(k-1)).
For B large f is injective on F, and f(v)+f(w) = 2B^(i-1) on an edge of type i: k sums. The k edges at one vertex have
different sums under any labelling, so sum(F) = k.

*The seven-vertex graph H in it* (zeros after the 4th coordinate):
v1=(-1,1,1,0), v2=(1,-1,1,0), v3=(1,1,-1,0); w1=(1,-1,-1,2), w2=(-1,1,-1,2), w3=(-1,-1,1,2); z=(1,1,1,-2).
Edges: the triangle v1v2v3, the edges v_i w_i, the edges w_i z. (K4 with the three edges at one vertex subdivided.)

### Difference labellings as walks
Let f be injective on a connected graph F containing H, all differences in D = {d_1,...,d_K} (distinct, positive).
Give the directed edge u->v the label s\*eps_j in Z^K when f(v)-f(u) = s\*d_j, s = +1 or -1. Let pi: Z^K -> Z, pi(eps_j) = d_j, L = ker pi.
Labels of a walk add up to a vector n with pi(n) = change of f. So a closed walk has label sum in L.
L contains no m\*eps_j (m != 0), and no eps_i + eps_j or eps_i - eps_j (i != j).

**Lemma 1.** The label sums of the cycles of H (lengths 3 and 5) span a space of dimension at least 2.

Proof. Let a, b, c be the labels of v1->v2, v2->v3, v3->v1, and rho = a+b+c in L.
(1) No two of a,b,c are opposite (the third would lie in L), and they are not all equal. So |rho|\_1 = 3, the sizes of its nonzero entries are 1,1,1 or 2,1,
its entries have gcd 1, and rho+c, rho+a, rho+b have 1-norm 4 (no cancellation).
(2) Suppose the span has dimension 1. Then every cycle sum is an integer multiple of rho.
Let q_i be the label sum of z->w_i->v_i. The three 5-cycles give
q1+a-q2 = c12 rho, q2+b-q3 = c23 rho, q3+c-q1 = c31 rho. A 5-cycle sum has 1-norm <= 5 and odd coordinate sum, so each c is +1 or -1.
Adding: c12+c23+c31 = 1. So exactly one is -1. H has the rotation v1->v2->v3 (with the w_i), so assume c31 = -1. Then
   q1-q2 = b+c,   q2-q3 = a+c,   q1-q3 = a+b+2c.
(3) The last vector has 1-norm 4 and is the sum of the two labels in q1 and the two labels in -q3. So these four labels are
exactly a,b,c,c in some order: q1 is the sum of two of them, -q3 of the other two. Write positions relative to f(z)=0, use pi(a+b+c)=0.
 - q1 = a+b: both steps z->w3->v3 are -c. f(v1) = -pi(c) = f(w3). Not injective.
 - q1 = b+c: q2 = 0, f(v2) = f(z). Not injective.
 - q1 = 2c: f(w1) = pi(c), and -q3 = a+b gives f(v3) = -pi(a+b) = pi(c). Not injective.
 - q1 = a+c: -q3 = b+c. f(v1) = -pi(b), f(v3) = pi(a). q2 = a-b. If a = b then f(v2) = f(z). Otherwise the two steps
   z->w2->v2 are a and -b in some order, so f(w2) is pi(a) = f(v3) or -pi(b) = f(v1). Not injective.
All cases are impossible. QED

**Lemma 2.** If every vertex of F is within distance R of z, then |V(F)| <= 10 (2R+15)^(K-2).

Proof. f(v)-f(z) = pi(n) with |n|\_1 <= R. By Lemma 1 L contains independent rho1 = rho (1-norm 3, entries at most 2 in size) and rho2
(1-norm <= 5). Choose i, j with the 2x2 minor Delta of (rho1,rho2) in columns i,j largest in size; 1 <= |Delta| <= 2\*5 = 10.
Let alpha, beta be real with n - alpha rho1 - beta rho2 =: x zero in places i, j. By Cramer and the choice of i,j,
|x_l| <= |n_l|+|n_i|+|n_j| <= R. Replace n by n' = n - floor(alpha) rho1 - floor(beta) rho2 = x + {alpha} rho1 + {beta} rho2: same pi.
(n'_i,n'_j) lies in a half-open parallelogram with |Delta| <= 10 lattice points; every other |n'_l| <= R+7. Count. QED

**End of the proof.** Two steps change v into v+2(e_j-e_i). So the ball of radius 2s about z contains z+2x for all x in Z^k with sum 0 and |x|\_1 <= 2s.
With s = (k-1)u this includes all choices |x_1|,...,|x\_(k-1)| <= u, so the ball F of radius R = 2(k-1)u has at least (2u+1)^(k-1) vertices.
If dif(F) <= k, enlarge D to exactly k elements; Lemma 2 gives (2u+1)^(k-1) <= 10 (4(k-1)u+15)^(k-2), false for u large.
So dif(F) >= k+1 while sum(F) = k. For k = 4, u = 185 is enough (51064811 > 49952250), i.e. the ball of radius 1110. QED

### A small explicit example (computer proof)
G = ball of radius 4 about the triangle for k = 4: **86 vertices, 139 edges**, saved in `programs/graph86.json`.
Labels v.(1,20,400,8000) are distinct and give the sums 2, 40, 800, 16000: sum(G) = 4 (maximum degree 4). **dif(G) >= 5.**

Why the check is finite: the cycles of length <= 6 span the cycle space of G (rank 54 of 54, computed), so all label sums come from vectors of 1-norm <= 6,
one of them rho, which up to renaming and signs is 2e1-e2 or e1+e2-e3. Dimension 1, 2 or 3 of the span leaves 2, 482 and 1675 cases (26 of the 482 are degenerate).
In the last kind D itself is known; D with maximum M <= 9 is impossible because all 86 labels would lie in an interval of 9M+1 <= 82 integers.
For the rest an exhaustive search finds no labelling.
 - Program 1 (node): programs/enumD.js, solver.js, solver2.js, planesU.js, runV.js; dimension 1: cone.js. 2 + 72 classes + 1573 sets D: no labelling.
 - Program 2 (Python, written separately, exact integers): programs/verify.py, log in `programs/verify_log.txt`. All 2031 cases finished, 30.8 million nodes, no labelling.
   Positive control (control.py): the same search does find the known labelling with D = {1,5,10,13} of the smaller 47-vertex ball.
 - Lemma 1 separately by brute force for K = 2..9 (lemmaH.py): no embedding of H.

**Not covered.** The exact value of dif(G) (a short search found no labelling with 5 differences either); whether 86 is anywhere near smallest (47-vertex ball has dif <= 4); how large dif - sum can get.

## Checks
- **Checked by computer in full** ([lean](lean), Lean 4 with Mathlib): for every k >= 4 there is a finite connected graph with sum index k and difference index at least k+1, so the conjecture is false. A second AI model read the statements and repeated the whole check from a clean copy. Not in Lean: the small example with 86 points.
- The proof of the theorem was read line by line by a second AI model (Claude Opus 5.6), which found no error. The definitions and the conjecture were compared with the text of the arXiv version.
- `check.py` is that reader's own program. It rebuilds the 86-point network from the definition, confirms the four sums, and tests Lemma 1 on all 542,136 numberings of the 7-point piece with small difference sets: none has only one relation.
- That 4 differences are not enough for the 86-point network rests on a computer search by two separate programs of the finder (about 31 million steps), not on the hand proof. For the theorem itself no computer is needed.

Found by Claude Opus 5.6.

**Newness (23 December 2026).** Nothing found on this conjecture in the register of deposited papers, two web searches and a public list of solved conjectures. **Related work that came first:** Ali Romman answered two other questions of the same paper on 14 December 2026 (10.5281/zenodo.25175443 and 10.5281/zenodo.25175457). The first shows for every d a connected network *without odd cycles* with dif = d and sum = d+1, by a volume estimate for balls, the same idea as in the last step here; it also answers Question 5.2 of the paper. The step beyond, dif > sum, needs odd cycles and the 7-point piece. Only the abstracts were read here, and it should be checked that the full texts do not mention this conjecture. Not peer reviewed.
