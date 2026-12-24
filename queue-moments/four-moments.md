# Four fixed moments: the claim is true at low load for three or more servers

Notation as in [five-moments.md](five-moments.md): g_F(x) = E(S-x)^+, J_k(F) = integral of g_F^k, and R(v) = R_s(v) = N(v)/(1+v)^2 with
N(v) = sum over j = 3..k+1 of C(k+1,j)(sv)^(j-2) - (k-1)^2 v - (k-1)(k-2)v^2/2, for a number s > 1.

**Theorem E.** Let k >= 3, and let D\* have the values 0 < x1 < x2 with positive chances. Then J_k(F) <= J_k(D\*) for every service time F with the same first four moments.

So at low arrival rates D\* gives the longest wait, as conjectured, for 3 or more servers. For 2 servers it does not. As in Theorem D this is about the leading term, not about one arrival rate for all F.

**Lemma 1.** R'(v) > 0 for k >= 3, v >= 0. *Proof.* With N = n1 v + n2 v^2 + ..., the numerator N'(1+v)-2N of R' has the coefficients n1, then 2n2-n1, then (i+1)n_(i+1)+(i-2)n_i for i >= 2. Here n1 = C(k+1,3)s-(k-1)^2 > C(k-1,3) >= 0, and
2n2-n1 = 2C(k+1,4)s^2-C(k+1,3)s+(k-1) is 2(s-1)^2 for k = 3 and positive for k >= 4, where 2C(k+1,4) >= C(k+1,3). The others are >= 0. QED

**Lemma 2.** Let F have finitely many values, at least three of them positive, the largest being y1 < y2 < y3 with chances w1, w2, w3. Let f'' = k g_F^(k-1), f(0) = f'(0) = 0, and let p have degree at most 4 such that H = p-f has double zeros at y2 and y3.
Put l = y3-y2, c = w3^(k-1) l^(k+1)/(k+1), s = (w2+w3)/w3, v = (y2-x)/l. Then for some number q, H = c v^2(1+v)^2 [q-R(v)] on [y1,y2], and H is at most this just below y1.
*Proof.* As in five-moments.md, f/c minus v^2 N(v) is a polynomial of degree at most 4 on [y1,y2] that touches f/c at y2 and y3. Two such polynomials differ by a multiple of v^2(1+v)^2. Below y1, g_F is larger than the continued line, so f is larger. QED

**Proof of Theorem E.**
1. Let K be all laws on [0, infinity) with the first three moments m1, m2, m3 of D\* and fourth moment at most m4. K is convex and compact for weak convergence (the bound on the fourth moment keeps m1, m2, m3 continuous). J_k is convex, and
   continuous since g_F(x) <= min(m1, m3/x^2). By Bauer's maximum principle the maximum over K is reached at an extreme point M of K, and extreme points have at most 5 values.
2. By convexity J_k(F) >= J_k(M) + E f(F) - E f(M), with f built from M as in Lemma 2. So E f(F) <= E f(M) for all F in K.
3. *Suppose M has at least three positive values.* Then there is a polynomial p of degree at most 4 with p >= f on [0, infinity) and p = f at the values of M. To see this, look first at laws on a finite set containing the values of M. Linear programming duality
   gives such a p with p >= f on that set. Now let the finite sets grow to a dense set. The sets of possible p are closed, convex and shrinking. A direction in which all of them are unbounded is a polynomial r >= 0 of degree at most 4 that is 0 at three positive
   points. These would be three double zeros, so r = 0. Hence the sets are compact from some point on, and they have a common element.
4. Then H = p-f >= 0 touches 0 at the three largest values of M, so Lemma 2 applies. H(y1) = 0 gives q = R(v) at y1. Just below y1, v is larger, so H < 0 by Lemma 1. This is a contradiction.
5. So M has at most two positive values. Since m1 m3 > m2^2, it has exactly two, and maybe the value 0. Such a law is fixed by its first four moments: it is the D\*(t) with fourth moment t, for some t <= m4.
6. J_k(D\*(t)) increases with t: let p touch f at both positive values and agree with it at 0. Then the derivative of J_k(D\*(t)) is the coefficient of x^4 in p (the first three moments do not change, and p-f contributes nothing since it is 0 at 0 and has double
   zeros at the moving values). This coefficient is c((k-1)(k-2)/2 + R(v))/l^4 > 0, with v taken at x = 0.
7. So t = m4 and M = D\*. QED

**Why two servers are different.** For k = 2, R(v) = (s-1)v/(1+v)^2 goes down again after v = 1, and step 4 fails.

Found by an AI agent (Claude Fable), followed step by step by a second model (Claude Opus). `check_four_moments.py` checks the formula in Lemma 2 in exact fractions. A separate numerical search over other service times also always ended at D\* or below it.
Not peer reviewed.
