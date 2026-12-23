# Six or more fixed moments: false at low load for every number of servers

Notation as in [README.md](README.md). J_k(F) = integral of g_F^k. By Theorem A the service time with the larger J_k has the longer average wait at all low enough arrival rates.

Let D be a lower principal representation (n odd: (n+1)/2 positive values; n even: the value 0 and n/2 positive values). Let phi'' = k g_D^(k-1), phi(0) = phi'(0) = 0, and let p be the polynomial of degree at most n with the value and slope of phi at the positive values of D,
and the value of phi at 0 if 0 is a value of D.

**Lemma 1.** For every y >= 0 that is not a value of D there are service times F_e (small e > 0) with the same first n moments as D and J_k(F_e) = J_k(D) + e (phi(y) - p(y)) + o(e). So if D has the largest J_k, then p >= phi on [0, infinity), and if it has the smallest, then phi >= p.

*Proof.* Put chance e on y and change the chances and the positive values of D so that the moments stay the same. The matrix of this linear system is a confluent Vandermonde matrix times positive chances, so it is invertible, and the implicit function theorem applies. The derivative of J_k is that of E phi(F_e).
The response of the old values is a functional of the values and slopes on which phi and p agree, and it equals -q(y) for every polynomial q of degree at most n. So it gives -p(y) for phi. QED

**Theorem C.** For every k >= 2 and n >= 6 there are moments for which the conjecture is false at low load.

*Proof.* Let D have a cluster of values x0 + h t_i with fixed chances w_i, and the remaining values fixed, at least one of them larger than x0. Let h -> 0 and s = (y - x0)/h.

1. Let G = lim g_D(x0) > 0. Since phi'' = k g_D^(k-1) and the slope of g_D jumps by w_i at the cluster values, phi = (a cubic in s) + h^3 S(s) + O(h^4) for bounded s, with S(s) = sum of (c_i/6) (s - t_i)_+^3 and c_i = k(k-1) G^(k-2) w_i > 0. The same holds for one derivative in s.
2. Let N be the number of conditions on p at the cluster, and H the interpolant of S for these conditions. The interpolant of phi at the cluster is (the same cubic) + h^3 H(s) + O(h^4). At the other values this is O(h^(4-N)). To satisfy the other conditions, p adds the product of all cluster factors, which is O(h^N) for bounded s, times
   a polynomial of size O(h^(4-N)). So p - phi = h^3 (H - S) + O(h^4) for bounded s, and the sign of H - S decides.
3. *n >= 6 even.* Take the cluster 0, a, b (times h) with a < b < 2a, where 0 is a simple condition, so N = 5. On (0,a) one gets H - S = (s-a)^2 [C(s-b)^2 - (c_a/6)(a-s)], and H(0) = S(0) gives C = c_a a/(6b^2). The bracket is 0 at s = 0 and has slope (c_a/6)(1 - 2a/b) < 0 there. So p < phi just to the right of 0, against p >= phi.
4. *n >= 7, odd or even.* Take the cluster x0 + h{0, 1, 3} with x0 > 0, so N = 6. On the cluster conditions the first term of S agrees with a cubic, and the last one with 0. So only the middle term contributes to the coefficient of s^5 in H, which is -(1/27)(c_mid/6), not 0. S is 0 far to the left and a cubic far to the right, so H - S has opposite
   signs at the two ends. So neither p >= phi nor phi >= p holds. QED

Found by an AI agent (Claude Opus), followed step by step by a second Claude Opus. Exact examples for n = 6 with 2 to 12 servers are in `check_all.py`. Not peer reviewed.
