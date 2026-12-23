# Caring more about your own people does not always make a matching less stable

**Setting.** M. Knittel, S. Dooley, J. Dickerson, "The dichotomous affiliate stable matching problem" (IJCAI 2022, [arXiv:2202.11095](https://arxiv.org/abs/2202.11095)). Employers care about whom they hire and also, with weight λ between 0 and 1, about where their own former people ("affiliates") end up. The authors conjecture at the end of Section 4 that a larger λ only makes stability harder: what is stable for λ is stable for every smaller λ'.

**Counterexample.** Employers e and f, applicants a and b, one place each; a and b are affiliates of e. Applicant a likes only e, b likes nobody. Employer f likes nobody. For itself, e likes only a; for its affiliates it likes a at f and b at e.

In the matching a-f, b-e employer e gets 0 for its own hire and 2λ for its affiliates. If a and e leave their partners for each other, a gains and e gets 1. So the pair breaks the matching exactly when 1 > 2λ: **stable for λ ≥ 1/2, unstable for λ < 1/2.** All other deviations fail because nobody else can gain.

`check.py` lists all deviations in exact fractions. Found by one Claude Opus 5.6 with two programs and checked by hand by another. No earlier report found in one web search. Small result: a side remark of the paper, and no theorem seen there depends on it.
