# Two monotonicity questions about reproduction numbers

Both statements were left open in the papers named below; both proofs are short. Found by Claude Opus 5.6, followed step by step and checked with a second program by another Claude Opus 5.6. Not peer reviewed.

## 1. Long latent periods: the growth rate asks for too little vaccine

**In plain words.** From how fast an epidemic grows one can compute a reproduction number R_r, and from it the share of people to vaccinate, 1 - 1/R_r. Take a disease with a long latent period and a short burst of contacts, spreading in households. If households have four or more members, that share is never enough.

**Source.** F. Ball, L. Pellis, P. Trapman, "Reproduction numbers for epidemic models with households and other social structures II" ([arXiv:1410.4469](https://arxiv.org/abs/1410.4469), Math. Biosci. 274 (2016), 108-139), Appendix F. After a proof for household size 4: "Numerical evidence suggests that the same conclusion holds whenever n_H >= 4." For households and workplaces: "We conjecture that it also holds whenever max(n_H, n_W) >= 4." The conclusion is R_r < R_V, where R_V is the number that gives the right share.

**Setting.** The latent period T is exponential and the infectious period shrinks to a point: an infective makes all contacts at time T after infection. M(r) = E e^{-rT}, R_r = 1/M(r), r > 0 is the growth rate.

**Proof** (for any law of T >= 0). Put p = M(r) = 1/R_r and x_i = e^{-r T_i}: independent, in [0,1], with mean p. Vaccinate everybody with probability 1 - p.
1. Fix who would contact whom in a household, a random directed graph G independent of the T_i. Let 0 be the first case and v another member. Then v is infected at the smallest sum of T_i over the vertices i of a path 0 -> v, v not counted. So e^{-r time(v)} is the maximum over paths of the product of the x_i.
2. In each single x_i this is a maximum of affine functions, so it is convex, and a convex f on [0,1] satisfies f(x) <= (1-x) f(0) + x f(1). Replacing x_i by an independent B_i with P(B_i = 1) = p, P(B_i = 0) = 1 - p therefore does not lower the mean. Do this for one i after the other: E max prod x_i <= P(some path 0 -> v has all B_i = 1).
3. Vertex 0 is on every path and contributes the factor p on both sides. So L(r) = E sum_{v != 0} e^{-r time(v)} is at most p times the mean number of v that are reached from 0 through unvaccinated people only. This is the mean number of household cases after vaccination (v itself must be unvaccinated: the factor p). Call it L^V(0).
4. Households: before vaccination mu_G p (1 + L(r)) = 1. After it mu_G p (1 + L^V(0)) >= 1, so the epidemic does not decline: R_V >= R_r. Households and workplaces: 1 = F(r) = mu_G p (L_H + 1)(L_W + 1) + L_H L_W at r, and the same expression with L_H^V(0) >= L_H and L_W^V(0) >= L_W is at least 1. For unequal sizes average over the size.
5. Strict inequality: if a household or workplace has four or more members, G contains with positive probability the paths 0 -> 1 -> 3 and 0 -> 2 -> 3 and no other path to 3. There E max(x_1, x_2) = 2p - E min(x_1, x_2) < 2p - p^2, because min(x, y) > xy unless one of them is 0 or 1. QED

With at most three members there is equality, as the paper says.

**Checks.** `latent_check.py`: exact fractions, all 512 contact graphs on 4 people for three growth rates, 1,500 random graphs on 5 to 7 people and 700 cases with other latent periods, no violation; it reproduces the paper's own term for size 4. `second_check.py`: whole households of 3 (equality) and 4 (strict) summed over all graphs.

**How much it matters:** moderate. It settles a stated conjecture and holds for every latent period law, but the limit is an idealisation.

## 2. Test and trace: more tracing and more testing always help

**In plain words.** People who test positive are isolated, and each of their contacts is traced with probability p. Does better tracing always lower the number of people an infected person infects? In the standard model yes, and more testing does too.

**Source.** D. Zhang, T. Britton, "Analysing the effect of test-and-trace strategy in an SIR epidemic model", Bull. Math. Biol. 84 (2022), 105 ([open access](https://pmc.ncbi.nlm.nih.gov/articles/PMC9400008/)). Remark 2: "the individual reproduction number seems to be decaying in p as expected. We have failed in producing a formal proof of this result." The discussion asks for a proof that it "is the correct one and it is monotonically decreasing both in p and testing fraction". Only the monotonicity is proved here.

**Model.** Contact rate beta, recovery gamma, diagnosis delta > 0. A traced component with K infectives goes up at rate beta p K, down at rate gamma K, and is removed as a whole at rate delta K. Equations (7) and (21): R = (mu - 1 + R_c)/mu, with mu the mean size of a component and R_c the mean number of new components it starts.

**Proof.** Let A = E int K dt, b = beta p, and x the probability that a component dies out undetected.
1. mu = 1 + bA and R_c = beta (1-p) A, so R = beta A/(1 + beta p A). The probability of a diagnosis is delta A, so A = (1-x)/delta. Together: **1/R = p + delta/(beta (1-x))**.
2. The first event gives b x^2 - (b + gamma + delta) x + gamma = 0. For gamma > 0 this reads b = gamma/x - delta/(1-x), so db/dx = -(gamma/x^2 + delta/(1-x)^2).
3. d(1/R)/dp = 1 - [delta/(1-x)^2]/[gamma/x^2 + delta/(1-x)^2] > 0. For gamma = 0: x = 0 and R = beta/(beta p + delta). So R is strictly decreasing in p.
4. More testing with gamma fixed: A = E min(I, E_1/delta), where I > 0 is the integral of K without diagnosis and E_1 is an independent exponential variable. This is strictly decreasing in delta, and R increases with A.
5. More testing with gamma + delta fixed: each "end" event is a diagnosis with probability q = delta/(gamma + delta). With the same uniform variables a larger q never stops the component later, so A decreases (strictly if p > 0; for p = 0 it is constant). QED

**A misprint in the paper.** Equation (8) has mu = 1 + [beta p/(beta p + gamma)] E N_c. The factor should be beta p/(beta p + gamma + delta), since a jump can also be the diagnosis. With (8) as printed the result does not agree with the paper's own equation (11) for gamma = 0. The threshold R = 1 is not affected. We do not know which version the figures use.

**Checks.** `tracing_check.py`: exact rational bounds, 120 parameter sets, the decrease is certified in all 360 comparisons. `second_check.py`: 7,600 comparisons with a different method (floating point), no violation.

**How much it matters:** modest, easy to explain.

## Newness
Checked on 23 December 2026 (web, Crossref, OpenCitations; citing papers mostly by title). Part of both results was known:
- **First result.** For a *constant* latent period E. Goldstein et al. (Math. Biosci. 221 (2009), 11-25, [Lemma B.3.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC2731010/)) proved R_V >= R_r for all household sizes. Ball, Pellis and Trapman note that this proof does not work for exponential latent periods. New here, as far as found: latent periods of any law, workplaces, and the strict inequality. The journal version of the 2016 paper could not be opened; the wording above is from the arXiv version.
- **Second result.** D. Zhang, T. Britton (Adv. Appl. Probab. 2025, [arXiv:2211.12869](https://arxiv.org/abs/2211.12869)) proved the decrease for *digital* tracing. For manual tracing, the case treated here, they give the number of new components in closed form. With gamma + delta = 1 this leads to 1/R = p/2 + 1/(2 beta) + sqrt((beta p - 1)^2 + 4 beta delta p)/(2 beta), which equals the formula in step 1 and increases in p. So the result is a short step from their paper.
