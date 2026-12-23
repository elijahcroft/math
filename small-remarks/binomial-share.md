# Proof: P(Bin(n,p) >= cn) strictly decreases in n (c n integer), for every 0 < p <= c < 1

Source of the question: H. N. Nagaraja, S. Sanders, The aggregation paradox for statistical rankings and nonparametric tests, PLoS ONE 15(3) 2020,
e0228627, PMC7067399, "Theorem 3 (Conjecture)": X_N binomial (N, 1/2), positive integers n1 < n2, c in [1/2,1], c n1 and c n2 integers; then
P(X_{n2}/n2 >= c) < P(X_{n1}/n1 >= c). The authors prove c = 1/2 and c = 1.

c = 1: the probability is p^n. Let 0 < p <= c < 1.
1. For real n > 0 put g(x) = c log x + (1-c) log(1-x) and F(n) = A/(A+B), A = int_0^p e^{n g(x)} dx/x, B = int_p^1 e^{n g(x)} dx/x.
   For c n integer F(n) = P(Beta(cn, (1-c)n+1) <= p) = P(Bin(n,p) >= cn). To show: B/A is strictly increasing in n.
2. g'(x) = (c-x)/(x(1-x)): g rises on (0,c), falls on (c,1), and tends to -infinity at 0 and 1. Use s = g(x) as variable. A lives on s < g(p) with density
   (1-y)/(c-y), where y < p, g(y) = s. B lives there with density (1-z)/(z-c), where z > c, g(z) = s, and has further mass (from (p,c) and part of
   (c,1)) only at s >= g(p).
3. On s < g(p) the quotient of densities is rho(s) = (1-z)(c-y) / ((z-c)(1-y)). With dy/ds = y(1-y)/(c-y) and dz/ds = -z(1-z)/(z-c):
   (log rho)' = (1-c) [ z/(z-c)^2 - y/(c-y)^2 ].  This is > 0 iff sqrt(z)(c-y) > sqrt(y)(z-c), i.e. iff c > sqrt(yz).
4. c > sqrt(yz): g(y) = g(z) gives c (log z - log y) = (1-c)(log(1-y) - log(1-z)). With the logarithmic mean M(u,v) = (u-v)/(log u - log v) this is
   c = M(y,z) / (M(y,z) + M(1-y,1-z)). As sqrt(uv) < M(u,v) < (u+v)/2 for u != v, the denominator is < 1, so c > M(y,z) > sqrt(yz).
5. So rho is strictly increasing. B/A = [mean of rho(s) under the weight e^{ns} on the A-part] + [int_{s>=g(p)} e^{n(s-g(p))} dB] / [int_{s<g(p)} e^{n(s-g(p))} dA].
   The first term strictly increases in n (larger n shifts the weight to larger s); in the second the numerator does not decrease and the denominator decreases. QED

Remark. The case p = c is a theorem of Jogdeo and Samuels (1968); the case p < c follows from it (see README.md, item 5). The argument above proves both at once.
