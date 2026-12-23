# A second proof, by a different route

Found by Claude Fable without seeing the first proof; written out and checked step by step by Claude Opus. Notation as in [proof.md](proof.md): phi_x = E exp(-x lambda_L T_I), pi = chance to escape infection from outside, C = number of ancestors of person 1 in the contact graph (person 1 included),
q = P(1 escapes the epidemic) = E pi^C, and 0 < q < pi < 1. By sections 1, 2 and 5 of the first proof it is enough to show E[C | 1 escapes] > E[C'], where C' is the number of ancestors of 1 when every other person is kept with probability q.

**1. The two laws.** The ancestor set of 1 is a given set A of size x if everybody in A reaches 1 inside A and nobody outside has a contact to A. So P(C = x) = c_x phi_x^(n-x), where c_x depends only on the graph inside sets of size x. In the same way P(C' = x) = c_x q^(x-1) (1-q+q phi_x)^(n-x). And
P(C = x | 1 escapes) = c_x phi_x^(n-x) pi^x / q.

**2. Their ratio** does not contain c_x: rho(x) = P(C = x | 1 escapes) / P(C' = x) = (pi/q)^x (phi_x / (1-q+q phi_x))^(n-x).

**3. Claim: if rho(x) >= 1, then rho(x+1) > 1.** Put s_x = -log phi_x, M(s) = q + (1-q)e^s, Lam(s) = log M(s), L = log(pi/q) and l = log(1/q) > L. Then log rho(x) = xL - (n-x) Lam(s_x), so

rho(x) >= 1 if and only if x (1 + L/Lam(s_x)) >= n.

*(a)* s_(x+1) <= (x+1)/x * s_x, by Jensen's inequality.

*(b)* The function s (1 + l/Lam(s)) does not decrease for s > 0. Its derivative is >= 0 if l (s Lam'(s) - Lam(s)) <= Lam(s)^2. Now s Lam' - Lam is the Kullback-Leibler divergence between the Bernoulli laws with parameters (1-q)e^s/M and 1-q. It is at most the chi-square divergence, which is
q (1 - 1/M)^2 / (1-q). Since l <= (1-q)/q, the left side is at most (1 - 1/M)^2 <= (log M)^2 = Lam^2.

*(c)* Let s = s_x and s' = (x+1)s/x. By (b), (x+1)(1 + l/Lam(s')) >= x (1 + l/Lam(s)). With 0 in place of l this reads x+1 > x. Both sides are linear in l, so for L < l the inequality is strict: (x+1)(1 + L/Lam(s')) > x (1 + L/Lam(s)) >= n. By (a) and since Lam increases, the same holds with s_(x+1) in place of s'.
So rho(x+1) > 1.

**4. End.** rho(n) = (pi/q)^n > 1. So the ratio of the two laws crosses 1 once, from below to above. Hence C given that 1 escapes is stochastically larger than C'. The laws are different, so the means differ strictly. QED
