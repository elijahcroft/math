# Five fixed moments and six or more servers: the claim is true at low load

Notation as in [README.md](README.md): g(x) = E(S-x)^+, J_k = integral of g^k. At low arrival rates the average wait is L^k J_k/k! to leading order, so the claim "D gives the shortest wait" becomes "J_k is smallest at D".

**Theorem D.** Let k >= 6, and let D have three positive values x1 < x2 < x3 with chances p1, p2, p3. Then J_k(F) >= J_k(D) for every service time F with the same first five moments.

This is about the leading term. It does not give one arrival rate that works for all F at once.

**Proof.** Let f'' = k g_D^(k-1) with f(0) = f'(0) = 0, and let p be the polynomial of degree at most 5 with the same value and slope as f at x1, x2, x3. The map F -> J_k(F) is convex, with slope at D given by f. So
J_k(F) - J_k(D) >= E f(F) - E f(D) = E h(F), where h = f-p, because F and D agree on polynomials of degree 5 and h vanishes on D. It is enough to show h >= 0 on [0, infinity).

*Units.* Let l = x3-x2, c = p3^(k-1) l^(k+1)/(k+1), s = (p2+p3)/p3 > 1, v = (x2-x)/l, u = 1+v = (x3-x)/l, v1 = (x2-x1)/l. Up to a linear function, f/c is u^(k+1) on [x2,x3] and (1+sv)^(k+1)/s^2 on [x1,x2]. Put

N(v) = sum over j = 3..k+1 of C(k+1,j) (sv)^(j-2)  -  (k-1)^2 v  -  (k-1)(k-2) v^2/2,   and   R(v) = N(v)/(1+v)^2.

The two subtracted terms make a double zero at v = -1, that is at x3. The remaining freedom in p is v^2(1+v)^2 times a linear function, fixed by the double zero at v1. Hence, with a = R(v1), b = R'(v1):
- on [x1,x2]: h = c v^2 (1+v)^2 [R(v) - a - b(v-v1)];
- on [0,x1]: the same expression plus something >= 0, since g_D is larger there than the continued line;
- on [x2,x3]: h = c u^2 [u^(k-1) - T(u) + q t^2 + b t^3], with t = 1-u, q = b v1 - a, and T the second-order Taylor polynomial of u^(k-1) at u = 1;
- beyond x3: the same without the term u^(k-1).

*R is convex on v >= 0.* Write N = n1 v + n2 v^2 + ... The numerator of R'' is (1+v)^2 N'' - 4(1+v) N' + 6N. Its coefficients are
- order 0: 2(n2-2n1) = 2[C(k+1,4)s^2 - 2C(k+1,3)s + 2(k-1)^2 - (k-1)(k-2)/2]. This parabola in s has its lowest point at 4/(k-2) <= 1, and its value at s = 1 is 2C(k-1,4) > 0;
- order 1: 2(3n3-2n2+n1) = 2[3C(k+1,5)s^3 - 2C(k+1,4)s^2 + C(k+1,3)s - (k-1)] > 0. For k >= 7 the first term outweighs the second and the third outweighs the last; for k = 6 it is 2(63s^3-70s^2+35s-5), which increases from 46;
- order i >= 2: (i+2)(i+1)n_(i+2) + (i+1)(2i-4)n_(i+1) + (i-2)(i-3)n_i >= 0. (n2 appears only with the factor 0.)

*Conclusion.* A convex function lies above its tangents, so h >= 0 on [0,x2]. Since R(0) = 0, convexity gives q >= 0 and b >= R'(0) = n1 = C(k+1,3)s - (k-1)^2 > C(k+1,3) - (k-1)^2 = C(k-1,3). On [x2,x3], Taylor's
theorem gives u^(k-1) - T(u) >= -C(k-1,3)t^3, so the bracket is >= 0. Beyond x3 we have t >= 1, and the bracket is at least C(k-1,3)t^3 - C(k-1,2)t^2 + (k-1)t - 1 >= C(k-2,3)t^3 > 0. QED

**Why six.** For k = 5 the order 0 coefficient is negative for s between about 1.12 and 1.54, and there the claim does fail when x1 and x2 are close together.

**Four moments, three or more servers.** The same formulas show that D* (values 0, x1, x2) cannot be beaten by mixing in a *little* of another service time: there h = p-f equals c v^2(1+v)^2[R(v1)-R(v)] on [0,x1], and R is increasing for
k >= 3. That does not rule out a very different service time, so this case stays open. None was found.

Found by an AI agent (Claude Fable), followed step by step by a second model (Claude Opus). `check_five_moments.py` compares the formulas for h with a direct calculation in exact fractions. Not peer reviewed.
