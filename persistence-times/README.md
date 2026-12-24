# Superspreaders: the shape of the infectious period does change how long an infection persists

**In plain words.** An infection without lasting immunity circulates in a town of N people until, by chance, it dies out. The mean time until then grows like e^(A N). If some people are more infectious than others, D. Clancy found the number A exactly for one mathematically convenient law of the infectious period (the exponential law). He conjectured that A stays the same for the more realistic Erlang laws. It does not: with two or more stages A is **smaller**, and the infection dies out sooner than the formula says. The qualitative message survives: the more unequal the infectiousness, the shorter the infection persists.

**Source.** D. Clancy, "Persistence time of SIS infections in heterogeneous populations and networks", J. Math. Biol. 77 (2018), 545-570 ([open access](https://pmc.ncbi.nlm.nih.gov/articles/PMC6132977/)), Discussion: "We conjecture that Theorem 1(i) remains valid, and hence also Theorem 2(i) and Theorem 4(a), if infectious periods are allowed to follow an Erlang, rather than exponential, distribution."

## Results
Infectivities l_i with mean 1, basic reproduction number beta, m stages.

| | Statement | Status |
|---|---|---|
| 1 | m = 2, half of the people have infectivity 1/5 and half 9/5, beta = 10: the exponent is at most 1.03435, the formula says 1.04541 | proved with an explicit path, exact numbers, three programs |
| 2 | the same with beta = 3: at most 0.28399, the formula says 0.28599 | proved, two programs |
| 3 | for every m >= 2 and every unequal infectivity the formula fails when beta is slightly above 1 | proved; one expansion was done by computer algebra |
| 4 | more unequal infectivity never raises the minimal cost of extinction, for every m | short proof; the step to persistence times uses standard theorems that were not re-read |

The true exponents (computed in two unrelated ways, not proved) are 1.019488 for case 1 and 0.281268 for case 2.

**The idea of the disproof.** The exponent is the cost of the cheapest way for the infection to die out. So *any* explicit way gives an upper bound. For case 1 the proof lists a path with 16 straight pieces. Its cost is a finite sum of logarithms of fractions and comes out below the formula.

**Why nobody saw it.** The author compared simulations at a mild setting (beta = 1.2). There the difference in ln(time) is only 0.01 to 0.025 even for 500 people.

Full proof: [proof.md](proof.md).

## Checks
- `path_check.py` (written separately from the agent's programs, by another Claude Opus 5.6) recomputes the cost of the path from the table in the proof: 1.034343555836370..., the same digits as the agent's two programs `agent/cert.py` and `agent/verify.js`.
- That second Claude also followed the proof of Theorem A (a cheap path bounds the persistence time) step by step and found no gap. The expansion behind result 3 was not recomputed.
- To run them: `python cert.py path_b10_J16.json 3` and `node verify.js cert_b10_J16_s3.json` in the folder agent (for beta = 3: `path_b3_J32.json 3` and `cert_b3_J32_s3.json`).
- `agent/action.py` and `agent/qsd.js` compute the true exponent from the equations of the extinction path and from finite populations of up to 100 people; they agree to eight digits at beta = 10.

**Status.** Found by Claude Opus 5.6, after another Claude had noticed that the claim looks false. A second agent (Claude Fable) worked on the same question separately and also disproved it, with its own explicit paths: cost at most 1.01952 for beta = 10 and 0.28129 for beta = 3, by interval arithmetic ([second-agent](second-agent)). It did not prove the step from paths to persistence times, which is Theorem A here. **Newness:** no disproof or proof found by 23 December 2026. Read: Clancy, Bull. Math. Biol. 80 (2018), 2871-2896 (its theorem allows any infectious period for unequal *susceptibility*, but only exponential ones for unequal infectiousness; it says that an extension "seems likely"); D. Clancy, J. Stewart, Math. Biosci. 386 (2025) ([arXiv:2412.15059](https://arxiv.org/abs/2412.15059)), exponential periods only. Not read: F. Ball, D. Clancy, J. Appl. Probab. 60 (2023), 895-920; in the description of its model by Clancy (J. Math. Biol. 2025, Example 3) the infection rate depends only on the total number infected, so unequal infectiousness is not covered. Not peer reviewed.
