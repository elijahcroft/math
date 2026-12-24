# 5. Superspreaders: the shape of the infectious period matters

**The question.** An infection that leaves no immunity goes round a town until, by chance, it dies out. The time until then grows extremely fast with the size of the town: roughly e^(A × number of people). How big is A when some people are much more infectious than others?

**What was believed.** D. Clancy (2018) found A exactly for one convenient assumption about how long people stay infectious (the "exponential" law). He conjectured that the same formula holds for the more realistic "Erlang" laws, where infection passes through several stages.

**What breaks it.** Half the people have infectiousness 1/5, the other half 9/5, there are two stages, and each case infects 10 others on average at the start:

| | A |
|---|---|
| conjectured formula | 1.0454 |
| proved upper limit | **1.0344** |

So the infection dies out sooner than the formula says. In a town of 1,000 people that difference in A alone is a factor of at least e^11, about 60,000.

**The idea.** A is the price of the *cheapest* way for the infection to die out, so any one way gives an upper limit. We wrote down an explicit way in 16 steps, and it is already cheaper than the formula.

**See it yourself.** `python check_5_superspreaders.py` (under a second, ordinary decimals). The exact version is `python path_check.py` in [persistence-times](../persistence-times).

**Why it matters.** The formula cannot be carried over to realistic infectious periods. Clancy's main message survives: the more unequal the infectiousness, the sooner the infection dies out.

**How sure are we?**
- Proof on paper, with the price of the path computed exactly by three programs, and a fourth in decimals.
- A second AI agent disproved it separately with its own path.
- The formula fails for every kind of unequal infectiousness when the infection is only just able to spread; that part uses computer algebra and was not repeated by anyone.
- Earlier disproof: none found. Clancy's second paper of 2018 allows any infectious period when people differ in how easily they catch the infection, but only the exponential law when they differ in how infectious they are. One related paper (Ball and Clancy, 2023) has not been read; as Clancy describes its model in 2025, new infections depend only on the total number infected, so unequal infectiousness is not covered.
- Not peer reviewed.

**Paper.** PDF with the full proof, and all programs: [doi.org/10.5281/zenodo.25587649](https://doi.org/10.5281/zenodo.25587649)

**Source.** D. Clancy, "Persistence time of SIS infections in heterogeneous populations and networks", *Journal of Mathematical Biology* 77 (2018), 545-570, Discussion ([open access](https://pmc.ncbi.nlm.nih.gov/articles/PMC6132977/)). **Full details:** [persistence-times](../persistence-times)
