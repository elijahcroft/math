# A small gap in a conjecture on compartment models

> **Not new.** The same counterexample was posted first by others: a [pull request in AI-Biology-Lab](https://github.com/ArtificialZeng/AI-Biology-Lab/pull/1), merged on 30 October 2026, and two Zenodo records (25053826, 25068397), which according to search summaries also settle all other cases.
> We found that out after writing this page.

**Setting.** In a directed-cycle compartment model a substance flows 1 -> 2 -> ... -> n -> 1 with rates k21, k32, ..., k1n. We add it in compartment 1 and measure compartment p. Some compartments also leak, with rate k0i. The measurements determine the coefficients of an input-output equation. The *singular
locus* is the set of rates where the Jacobian matrix of these coefficients has less than full rank, so where the rates are harder to recover.

**Conjecture** (Ahmed, Crepeau, Dessauer, Edozie, Garcia-Lopez, Grimsley, Lopez Garcia, Neri, Shiu, arXiv:2412.05283v3, Conjecture 4.6, as printed). Let n >= 3 and let the model be generically locally identifiable. For every a in {1, ..., p-1} that does not leak and every leaking l <= p, the singular locus contains the
hyperplane k_(l+1,l) + k_(0,l) = k_(a+1,a).

**Counterexample.** n = 3, output p = 2, one leak, in compartment 2. The conjecture (a = 1, l = 2) says that the hyperplane k32 + k02 = k21 lies in the singular locus.

*Proof that it does not.* The input-output equation is

y''' + (k21+k13+k32+k02) y'' + (k21 k13 + (k21+k13)(k32+k02)) y' + k21 k13 k02 y = k21 u' + k21 k13 u.

Take the four coefficients k21, k21 k13, k21+k13+k32+k02 and k21 k13 k02. Their derivatives with respect to k21, k13, k32, k02 form a triangular matrix with determinant k21^2 k13. So the rank is full whenever k21 and k13 are not 0. That is true at almost every point of the hyperplane,
for example at (k21, k32, k13, k02) = (22, 3, 5, 19). QED

The same happens whenever the only leak is in the measured compartment: `python check.py` confirms it in exact fractions for n = 3 to 7. According to the agent's search, all other cases of the conjecture up to n = 7 hold, so excluding this case seems to repair it (392 cases, not proved).

**How much it matters:** little. It is an overlooked boundary case, and the index ranges printed in the paper may contain a slip: the paper's own Example 4.2 uses a = p, which the ranges exclude.

## Status
- **Newness:** already published, see the top. The journal version of the paper (SIAM J. Appl. Dyn. Syst. 25(1), 2026) could not be opened, so its wording may differ.
- Found by an AI agent (Claude Fable), checked by hand and with a separate program by a second model (Claude Opus). Not peer reviewed.
