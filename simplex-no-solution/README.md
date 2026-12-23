# The "at least one" half of the simplex conjecture is false too

**Conjecture** (Braun, Davis, Hanely, Lane, Solus, *Integers* 24 (2024), #A60, Conjecture 1; arXiv:2103.17156, Conjecture 3.5).
For every multiplicity vector x and every divisibility poset that is not an antichain, there is a *unique* IDP reflexive simplex
with multiplicity vector x whose support vector is division compatible with the poset.

**Already known (not ours):** "at most one" fails. Credit: comment of 18 September 2026 on trureturing issue 7333; foraevum/solved-conjectures, December 2026.

**Theorem.** Let x = (1,1,1,1,y) and let the poset on {1,...,5} have exactly the relations 1<3, 1<4, 2<3, 2<5.
For every y >= 2 there is **no** IDP reflexive simplex with these data and support vector r1 < r2 < r3 < r4 < r5. (For y = 1 a computer search finds exactly one: (8,27,216,504,756).)

**About the order.** The paper lists support vectors in increasing order in its theorems (for example Theorem 7), but does not repeat this in
Conjecture 1. It must be meant: without it, x = (1,1,1) with the single relation 1<2 would have two solutions, (2,6,9) and (3,12,8), against the paper's own
statement that three distinct entries allow at most one. The theorem needs the order too: (6,175,1050,168,1400) with 1400 taken twice has the same
divisibilities and is reflexive and IDP. So if any order were allowed, "at most one" would fail at once, and this example would not settle "at least one".

## Setup
r1 < r2 < r3 < r4 < r5, N = 1 + r1 + r2 + r3 + r4 + y*r5. Reflexive means every ri divides N; put ci = N/ri.
The only divisibilities are r1|r3, r1|r4, r2|r3, r2|r5. Two facts are used:
- **(C)** Corollary 1 of the paper: reflexive and IDP implies 1 + sum_i xi*(ri mod rj) = rj for every j.
- **(B)** Box points: b = 0,...,N-1 has coordinates b/N and frac(b/ci) (taken xi times); its height is their sum,
  h(b) = b - sum_i xi*floor(b/ci). If h(b) >= 2 and the only box points lying below b in every coordinate are 0 and b, the simplex is not IDP.

## Step 1: r4 and r5
(C) at j=5: r5 = 1+r1+r2+r3+r4. Let S = 1+r1+r2+r3, so r5 = S + r4. (C) at j=4: S + y*(r5 mod r4) = r4, so S <= r4.
S = r4 would give r5 = 2*r4, not allowed. So r5 mod r4 = S, r4 = (y+1)S, r5 = (y+2)S.

## Step 2: r3
Let u = 1+r1+r2, k = r3, S = u+k, A = (y+1)u mod k, B = (y+2)u mod k. (C) at j=3: u + A + y*B = k. A and B are not 0, since r3 divides neither r4 nor r5.
So 0 < A+u < k, hence B = A+u and k = (y+1)B >= (y+1)u. Equality would give A = 0, so k > (y+1)u, A = (y+1)u, B = (y+2)u.
With M = (y+1)(y+2): r3 = M*u, r4 = (y+1)(M+1)u, r5 = (y+2)(M+1)u, N = (y+1)*r5 = M(M+1)u, so c3 = M+1, c4 = y+2, c5 = y+1.

## Step 3: r1 and r2
r1 divides r3 and r4, whose gcd is (y+1)u; r2 divides r3 and r5, whose gcd is (y+2)u. (M+1 is 1 modulo both y+1 and y+2.)
Modulo r1: r5 = u = 1+r2. Let g = 1 + (r2 mod r1). If g = r1 then r1 | r5, not allowed. So (C) at j=1 reads g + y*g = r1: **r1 = (y+1)g**.
Let t = (y+2)u/r2. If r2 = r1+1 then u = 2*r2 and r2 | r4, not allowed. So r2 < u < 2*r2, and t = y+2+j with 1 <= j <= y+1.
Clearing denominators: **(y+2)(1+r1) = j*r2**.

## Step 4: a first bad point forces j = 1
c2 = (y+1)(M+1)t, which is -j modulo y+2. Take b = c2 + j (b < N). A box point b' below b has b' <= c2+j, (b' mod c2) <= j and (y+2) | b'.
So b' is in {0..j} or {c2..c2+j}, and divisibility by y+2 leaves only 0 and b. Its height is j if j <= y, and 1 if j = y+1
(c1 and c2 are multiples of M+1 and c1 > c2, so floor(b/c1) = 0). So IDP forces j = 1 or j = y+1.
j = y+1 would make y+1 divide 1+r1, but y+1 divides r1. So j = 1 and r2 = (y+2)(1+r1), which is y+2 modulo r1, so g-1 = y+2 modulo r1 = (y+1)g.
g = 1 is impossible, and for g >= 2 both sides are below r1, so g = y+3. With w = y+2: **r1 = w^2 - 1, r2 = w^3**.

## Step 5: the one survivor has a bad point too, once y >= 2
Let P = w^2-w+1. Then c1 = w^3*P, c2 = (w^2-1)P, c3 = P, c4 = w, N = w^3(w^2-1)P.
Take b = a*P + 2 with a = w-2 modulo w^3, a = 0 modulo w^2-1, 0 <= a < w^3(w^2-1). Then w | b, since P = 1 modulo w.
Let b' = a'*P + p' lie below b. Then p' <= 2 (from c3), a' = 0 modulo w^2-1 (from c2), (a' mod w^3) <= w-2 (from c1), and w | (a' mod w^3) + p'.
That sum is between 0 and w, so either both are 0 (b' = 0) or both are maximal (b' = b). The height of b is 2 when 2 <= w-2, that is y >= 2. Not IDP. QED

Smallest case y = 2, a 6-dimensional simplex: the only two candidates passing (C) are (9,20,360,1170,1560) (bad point 236, j = 2) and (15,64,960,3120,4160) (bad point 5852).

## Checked by computer
- All reflexive simplices with x = (1,1,1,1,y), y = 1..6, listed; those with this pattern passing (C) match Steps 1-3 exactly.
- The bad points for those lists, and Step 5 heights for y up to 38; nothing lies below the Step 5 point for y = 2..6 (full scan).
- IDP decided from scratch for the survivor: yes for y = 1, no for y = 2, 3.
Lean proof: done for every y >= 2 (Lean 4.37.1 with Mathlib, folder `lean`), with the order condition above. It uses the paper's geometric definitions, has no `sorry`, and depends only on Lean's three standard axioms. The y = 1 count is a computer search, not Lean.

No earlier report of this half was found (23 December 2026); the search was not exhaustive. Not peer reviewed.

Run `python hand.py` to repeat the checks (Python 3, nothing else needed). `python order.py` checks the examples in the note about the order.
