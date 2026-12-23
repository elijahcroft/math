# Four small questions about queues with choices

All four come from the closing remarks of papers on queues in which somebody has a choice. Full proofs and numbers: [proofs.md](proofs.md).

| Question | Answer |
|---|---|
| **1. Should all servers be equally fast?** A firm splits a fixed capacity among k servers; customers take the fastest free one and leave if all are busy. Hassin, Shaki and Yovel (Naval Research Logistics 2015, Conjectures 3.5 and 3.6): equal servers earn most. | **True for 3 servers** when their number is fixed (new proof by computer algebra; 2 was known), **false** for every k ≥ 4 when traffic is light, and for every load below 1 when k is large. With 4 servers, load 1/100 and scaled reward 9,999,000, the shares 103/400, 99/400, 99/400, 99/400 beat every number of equal servers. But the rule is never far off: it costs less than C/μ per arriving customer. |
| **2. When should one change to another channel?** n channels switch between good and bad at random; every change costs c. Wang, Nazarathy and Taimre (Probab. Engrg. Inform. Sci. 2022): if all channels are seen, "move at once to a good one, or never move" is best for every n; if only the present one is seen and n = 2, "wait a fixed time before you change again" is best. | **Both true**, with short proofs. They had proved the first for n = 2 and called the second "a challenge for a future study". |
| **3. Two customers who may choose long or short service.** Benelli and Hassin (QTNA 2019, Conjectures 8 and 16): the best common choice is never a mixture, and there is always a pure equilibrium of the kind they describe. | **Both true** (the second apart from ties). The proofs use polynomials with only positive coefficients, expanded by computer algebra; the second also uses three results of the paper. |
| **4. Can a higher reward make everybody worse off?** In a queue where failed service sends you to the back, Fackrell, Taylor and Wang (Queueing Systems 2021) conjecture that it always does so for customers at the last sure position m; they prove m = 1, 2. | **False from m = 3 on**, but the opposite effect is tiny (6·10⁻¹¹ in the example for m = 3, 5·10⁻⁶ for m = 8). Their paradox itself stands. |

A side remark in proofs.md, Section 5: a sentence in Hassin and Wang (2025) about equally efficient services is false as worded, but only slightly and only under one reading of the model.

A later addition, [reneging.md](reneging.md) (one agent, not yet checked): in the same feedback queue, the right to leave the queue makes customers worse off, proved for one form of the payoff and in part for another.

**How much it matters.** Questions 2 and 3 confirm what the authors expected. In questions 1 and 4 the conjecture falls, but the money at stake is very small, so the practical advice of both papers stays good.

**Checks.** `check_servers.py`, `check_two_customers.py` and `check_feedback.py` are a second reader's own exact programs. They give the same fractions for questions 1 and 4 and no violation in 3,231 random cases for question 3. `check_three_servers.py` repeats the proof for three servers. A third model, Claude Fable, went through the proofs for questions 1 and 3 as a hostile referee, with its own programs: no error, a few small gaps closed. The finder's programs are in `programs`.

**Newness (23 December 2026).** The register of deposited papers (searched by authors and by subject), web searches and two public lists of solved conjectures show no earlier answer. Read were the authors' or arXiv versions, **not the printed ones**; papers that cite them were not gone through. Not peer reviewed.
