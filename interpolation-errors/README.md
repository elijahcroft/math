# Worst-case interpolation error with complex nodes: a conjecture that fails for odd derivatives

> **The disproof is not new.** The conjecture was refuted first, for n = 2 and k = 1, in the public collection [trureturing](https://github.com/the-omega-institute/trureturing/pull/11705), merged on 1 October 2026. We found that out after
> writing this page. We have not found the extension to all even n and all odd k, or the point about monomials, anywhere else.

**Source.** Ostrovskii and Shcherbakov, arXiv:2508.13554v2 (August 2025), Section 6.

**Setting.** g is an entire function whose n-th derivative is at most 1 in size on the closed unit disc D. It is interpolated at n nodes z_1, ..., z_n in D by a polynomial G of degree below n. Let f(z) = (z-z_1)...(z-z_n). The nodes are
*self-conjugate*: non-real nodes come in conjugate pairs and real nodes have even multiplicity, so n is even.

**Conjecture 6.1.** For 0 <= k <= n-1, the largest possible |g^(k)(z)-G^(k)(z)| is |f^(k)(z)|/n! at z = 1, and also at z = 0 if all nodes have real part >= 0.

**It fails for every even n and every odd k, at both points.**

- *Smallest example, z = 0.* n = 2, k = 1, nodes i and -i, g = z^3/6. Then f = z^2+1, G = -z/6, and the error in the slope at 0 is 1/6. The conjecture says 0.
- *Smallest example, z = 1.* n = 2, k = 1, nodes (4+3i)/5 and (4-3i)/5, g = z^3/6. The error is 6/25. The conjecture says 1/5.
- *All cases, z = 0.* Take nodes +-i b_j with 0 < b_j <= 1. Then f is even with positive coefficients p_0, p_2, ..., so f^(k)(0) = 0 for odd k. For g = z^(n+1)/(n+1)! we have g-G = z f(z)/(n+1)!, whose k-th derivative at 0 is
  k! p_(k-1)/(n+1)! > 0.
- *All cases, z = 1.* With the same g and s = the sum of the nodes, g-G = (z+s)f/(n+1)!. The ratio of the error to the conjectured maximum is (1+s+k f^(k-1)(1)/f^(k)(1))/(n+1). Let all pairs be e^(+-ib) with b -> 0. With a = 1-cos b we have
  f(1+e) = (e^2+2a(1+e))^(n/2), so k f^(k-1)(1)/f^(k)(1) tends to 2/(n-k+1) and s to n. The ratio tends to 1 + 2/((n+1)(n-k+1)) > 1.

**A second point.** The paper says it is enough to look at monomials g = z^t. That is not so. Take n = 2, k = 1, nodes e^(+-i pi/3), z = 1. The errors for z^t/(t(t-1)) are 1/2, 1/2, 5/12, ... and never exceed 1/2 = |f'(1)|/2. But
g'' = (24+575z-24z^2)/577 is at most 1 in size on D, since 575^2+48^2 = 577^2, and gives the error 579/1154 > 1/2.

**What may survive.** For even k no failure was found (floating point, n = 4, 6, 8), and k = 0 is true. The authors' own checks at z = 1 were for even k.

**Status.** Found by AI agents (Claude Opus), then followed by hand by another instance of the same model. `check.py` does the examples in exact fractions. A small result. Not peer reviewed.
