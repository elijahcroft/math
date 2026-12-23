# Conjecture 9 of Simeon (arXiv:2603.18497v2) is false, in both models

## In plain words

Record a network of n neurons in many sessions. Some pairs of neurons are never recorded together (the "missing pairs").
The paper gives two simple counting tests on the missing pairs. It proves that a pattern failing either test cannot pin down
the circuit, and conjectures that passing both is enough. That was checked by computer for up to 10 neurons.

It is not enough. Take 14 neurons: two groups of 6, plus 2 extra neurons. Two neurons of the same group are never recorded
together; every other pair is. This passes both tests, yet the circuit can be changed continuously without changing any recorded
number (model with self-connections). When neurons have no self-connections, a similar pattern works with 18 neurons.

## Statement refuted

Conjecture 9: for every n >= 11, in both models, the generic deficiency of a pattern P with m missing pairs equals

- self-connections allowed: F(P) = max{0, 3m - n(n-1)/2, max_A (3 m_A - 2a(n-a))},
- zero diagonal: F(P) = max{0, 3m - n(n+1)/2, max_A (3 m_A - n - 2a(n-a))},

with A running over sets of a <= n/2 neurons and m_A the number of missing pairs touching A. "In particular the count and
cover conditions together suffice for local identification."

| model | n | pattern P (missing pairs) | m | formula F | true generic deficiency |
|---|---|---|---|---|---|
| self-connections | 14 | K_6 + K_6 + 2 isolated vertices | 30 | 0 | 1 |
| zero diagonal | 18 | K_7 + K_7 + one neuron joined to all 17 others + 3 more neurons | 59 | 6 | 7 |
| zero diagonal | 18 | the same with two pairs inside the first K_7 recorded | 57 | 0 | 1 |

So both the formula and the "in particular" sentence fail in both models. The lower bounds on the deficiency are proved below;
the upper bounds (hence "exactly 1, 7, 1") come from ranks modulo a prime, used as in the paper.

## Notation

V is the set of n neurons, e_c the unit vectors of R^n, w_c = W e_c the c-th COLUMN of W. By Lemma 11 of the paper the deficiency is
3m minus the rank of the linear map (S, T) -> (off-diagonal part of N [, diagonal in (Z)]), N = S - TW' - WT' + WSW', where S is
symmetric, T arbitrary, both supported on P. The number of equations is E = n(n-1)/2 with self-connections and E = n(n+1)/2 with zero
diagonal. So

    deficiency = 3m - E + (dimension of the space of linear relations among the equations).      (1)

## Theorem 1 (two-set bound)

Let A, B be sets of a, b <= n/2 neurons, such that every pair of P lies inside A, or lies inside B, or contains a neuron of A∩B.
Put u = n-2a, v = n-2b, c = n-|A∪B|, t = max(0, n-2|A∪B|). For W outside a proper algebraic subset and every D,

    deficiency(P) >= 3m - E + uv - t(t-1)/2 - c.

(For A = B this is exactly the paper's cover bound, Proposition 4. The new content is A != B.)

**Proof.**

1. Let U_A = {x in R^n : x_a = 0 and x·w_a = 0 for all a in A}, and U_B likewise. A vector of U_A lives on V\A and is orthogonal to the
   columns of W[V\A, A]. This block avoids the diagonal of W, so for generic W (either model) it has rank a, as a <= n-a. Hence
   dim U_A = n-2a = u, and dim U_B = v. In the same way U_A∩U_B is the set of vectors on C = V\(A∪B) orthogonal to the columns of
   W[C, A∪B], which generically has full rank, so dim(U_A∩U_B) = t.
2. Let Q be the span of all symmetric matrices xy'+yx', x in U_A, y in U_B. It is the image of U_A⊗U_B under M -> M+M'. The kernel
   consists of the skew matrices with column space in U_A and row space in U_B. For a skew matrix these spaces coincide, so the kernel is
   the space of skew forms on U_A∩U_B, of dimension t(t-1)/2. So dim Q = uv - t(t-1)/2.
3. Let Om be in Q and {c,d} in P. Then Om_cd = (Om W)_cd = (Om W)_dc = (W'Om W)_cd = 0. It is enough to check Om = xy'+yx':

       Om_cd = x_c y_d + y_c x_d,
       (Om W)_cd = x_c (y·w_d) + y_c (x·w_d),
       (W'Om W)_cd = (x·w_c)(y·w_d) + (y·w_c)(x·w_d).

   If c,d are both in A, then x_c = x_d = x·w_c = x·w_d = 0 and everything vanishes. If both are in B, the same holds with y.
   If c is in A∩B, then x_c = y_c = x·w_c = y·w_c = 0 and again everything vanishes, also for (d,c).
4. The diagonal entry Om_cc = 2 x_c y_c is 0 for c in A∪B. So requiring a zero diagonal costs at most c linear conditions, and
   Z = {Om in Q : diagonal 0} has dim Z >= uv - t(t-1)/2 - c.
5. Let Om be in Z and (S,T) supported on P. By step 3,
   tr(Om S) = sum Om_cd S_cd = 0, tr(Om T W') = sum (Om W)_cd T_cd = 0, tr(Om W T') = 0, tr(Om W S W') = sum (W'Om W)_cd S_cd = 0.
   So tr(Om N) = 0. As Om has zero diagonal, this says that sum_{c<d} Om_cd N_cd = 0: a linear relation among the equations (N) alone.
   Different Om give different relations. By (1) the deficiency is at least 3m - E + dim Z. QED

## Counterexample 1: self-connections, n = 14

A = {1..6}, B = {7..12}, C = {13,14}. P = all 15 pairs inside A and all 15 pairs inside B; m = 30.

*True deficiency.* u = v = 2, t = max(0, 14-24) = 0, c = 2, E = 91. Theorem 1: deficiency >= 90 - 91 + 4 - 2 = 1.
(There are 91 equations for 90 unknowns, but they satisfy at least 2 linear relations.)

*Formula.* Count: 3m - 91 = -1. Cover: let the set take p neurons of A, q of B and r of C, s = p+q, a = s+r <= 7. Then
3 m_A = (3/2)(p(11-p) + q(11-q)) <= (3/2)(11 s - s²/2), and 2a(14-a) >= 2s(14-s) since a -> 2a(14-a) increases on [0,7].
If s = 0 the cover value is negative. If s >= 1 then
2a(14-a) - 3 m_A >= 28s - 2s² - 16.5 s + 0.75 s² = s(11.5 - 1.25 s) >= 2.75 s > 0. So F = 0.

Deficiency >= 1 means the Jacobian has rank below the number of parameters everywhere. By the constant-rank argument in the paper's own proof of
Proposition 3, no generic circuit is then locally identifiable from this pattern.

## Counterexample 2: zero diagonal, n = 18

A = A0∪{i}, B = B0∪{i}, |A0| = |B0| = 7, and C has 3 neurons. P = all pairs inside A0, all pairs inside B0, all 17 pairs at i:
m = 21+21+17 = 59. Here a = b = 8, u = v = 2, |A∪B| = 15, t = 0, c = 3, E = 171.
Theorem 1: deficiency >= 177 - 171 + 4 - 3 = 7. Formula: the count gives 6 and the best cover value is -1 (attained by {i}), so F = 6.
The cover maximum is a finite check over all sets, done by three programs (2^18 subsets twice, and by class sizes).

Now record two of the pairs inside A0: m = 57. The hypothesis of Theorem 1 still holds, so deficiency >= 171 - 171 + 4 - 3 = 1. The count
is 0 and the cover values can only go down, so F = 0. Both conditions hold and the circuit is not locally identifiable.

## The gap grows like n²/50

**Theorem 2.** Let P be a subset of the pairs between two disjoint sets X, Y of x, y <= n/2 neurons, T(k) = k(k+1)/2,
t = max(0, n-2x-2y). Then generically

    deficiency(P) >= 3m - E + T(n-2x) + T(n-2y) - T(t) - n.

Proof. Take Q = Q_X + Q_Y, where Q_X is the space of all symmetric forms on U_X (Theorem 1 with A = B = X), of dimension T(n-2x), and Q_Y likewise.
Every pair of P contains a neuron of X and one of Y, so step 3 applies to Q_X and to Q_Y. Q_X∩Q_Y is the space of symmetric forms on
U_X∩U_Y, of dimension T(t). A zero diagonal costs at most n conditions on the sum. Conclude as in step 5. QED

Take P = K_{2k,2k} plus k neurons recorded with everybody, n = 5k. Then the deficiency is at least k(k-3)/2 with self-connections and
k(k-13)/2 with zero diagonal. The formula gives 0 for every k >= 5 (self-connections) and every k >= 1 (zero diagonal):

- count: 12k² - 5k(5k-1)/2 = k(5-k)/2 <= 0 for k >= 5; with zero diagonal it is -k(k+5)/2 < 0;
- cover: with p, q neurons from the two sides, s = p+q <= a <= 5k/2, we have 2a(5k-a) >= 2s(5k-s), so
  3m_A - 2a(5k-a) <= 3(2ks - pq) - 2s(5k-s) = 2s(s-2k) - 3pq. For s <= 2k this is <= 0. For s = 2k+j with 0 < j <= k/2, p,q <= 2k forces
  pq >= 2kj, so it is at most 2j(2k+j) - 6kj = 2j(j-k) < 0. With zero diagonal subtract n more.

So at n = 5k both conditions hold while the number of free directions grows like n²/50. The first cases are n = 25 (deficiency 5) with
self-connections and n = 70 (deficiency at least 7) with zero diagonal.

## What was computed

`check.py` in this folder computes the formula over all sets A, the rank of the system of Lemma 11 modulo a prime, and the rank of the moment map itself in floating point. The agent ran further programs that are not kept here: two rank programs with different primes, an exact check of the
relations in step 5 at an integer W, and a numerical search that found a second stable circuit with the same recorded moments to about 3e-15 (weights differ by up to 0.095 for n = 14 and 0.128 for n = 18).

## Search for smaller failures (computed, not a proof of minimality)

- Block patterns (neurons split into groups; between and inside groups everything is missing or everything is recorded, up to 3m <= E' + 3n with
  E' the count limit): no failure with self-connections for n = 11, 12, 13 (up to 5 groups) nor with zero diagonal for n = 11 to 17 (up to 4 groups).
- The more general version of Theorem 1 with four sets (U orthogonal to e_c for c in A' and w_c for c in A, V likewise with B', B): no choice with at most
  4 kinds of neurons (5 kinds for self-connections, n = 11 to 13) beats the formula below n = 14 (self-connections) or, for n = 14 to 17, with zero diagonal.
- Random walks over general graphs near the count limit: about 818,000 graphs with self-connections and 357,000 with zero diagonal at n = 11, 12, 13; no failure.
  This is weak evidence: the same walk over 70,000 graphs at n = 14 did not find the failure proved above.

## What stays open

- Whether n = 14 (self-connections) and n = 18 (zero diagonal) are the smallest failures.
- The right formula. The two-set bound of Theorem 1 does not explain everything: K_{9,10} plus 5 neurons (n = 24, self-connections) has formula 0 and
  deficiency 1, which comes from Theorem 2. A correct formula must allow sums of several such spaces.
  This is the kind of behaviour known from symmetric low-rank matrix completion, where simple counts do not give the generic rank.

## Earlier work

arXiv lists only v1 (19 March 2026) and v2 (21 December 2026) of the paper on 23 December 2026. Web searches for the title, the conjecture and a
counterexample found nothing that settles it, and the README pages of two public collections of settled conjectures (ryan-opatka, alvinhhh) do not mention it.
Zenodo could not be checked.
