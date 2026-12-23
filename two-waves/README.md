# The best restriction does not always end the first wave exactly at herd immunity

**Setting.** A first wave runs under restrictions that multiply all contact rates between people by the same factor k. Then the restrictions end, and a second wave runs among those still susceptible if it can grow. Which k makes the total number of infected people smallest?
For one well-mixed population the answer is known: the strength k~ at which the first wave ends exactly at criticality, so that a second wave just cannot start.
L. Critcher's PhD thesis (Nottingham, 2025, Theorem 6.6 and Corollary 6.8) proves this also for several types of people with "proportionate" mixing, and adds in the discussion of Chapter 6: "Numerical investigations suggest that a similar result is true in the multitype model in the absence of proportionate mixing, although a proof has not been forthcoming."

**It is not true in general.** Take two groups that hardly mix.

| group | share of the population | contacts per infected person in the own group |
|---|---|---|
| A | 10% | 1.5 |
| B | 90% | 4 |

The contact rate between the groups is b = 0.05 (on the scale on which it is 15 inside A and 4.44 inside B).

| strength of the first wave | infected in the first wave | infected in both waves |
|---|---|---|
| critical value k~ = 0.748 | 88% | 88% |
| k = 0.4625 | 68% | **75%** |

**Why.** The population as a whole stops being at risk only when the slow small group A is immune enough. By then the fast large group B is infected far beyond what it needs. A stricter first wave leaves A open to a second wave, but A is small, and B is spared a lot.

## Status
- **Checked:** `python check.py` proves the inequality with decimal arithmetic rounded to the safe side: at the critical strength at least 87.6% are infected, at k = 0.4625 at most 74.7% in both waves together.
- **How much it matters:** a small result. It is a remark in a thesis and not a named conjecture, and the example is simple. The point is practical all the same: "stop exactly at herd immunity" is not a safe rule for populations with weakly linked groups. This is a model and not medical advice.
- **Newness:** only a short search (23 December 2026). Kollepara, Chisholm, Kiss and Miller ("Ethical dilemma arises from optimising interventions for epidemics in heterogeneous populations") study restrictions of different strength for each group, which is another question; restrictions of one strength for everybody may have been treated elsewhere.
- Found by Claude Opus.
