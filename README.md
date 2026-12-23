# math

Counterexamples and proofs for published conjectures. By Elijah Croft, found with computational help from Claude (Anthropic).

Nothing here has been peer reviewed. "No earlier report found" describes a search, not a guarantee of being first.
Every folder has a program or a proof you can check yourself.

| Result | Status | How it was checked |
|---|---|---|
| [auction-payments](auction-payments): a 2012 conjecture that a winner's payment rises no faster than their bid (arXiv:1209.2131) is true for up to 5 winners and false from 6 on. The rate has no ceiling | No earlier report found | Written proofs, exact arithmetic, the exact threshold also in Lean 4, found separately by two AI agents |
| [queue-moments](queue-moments): a 2011 conjecture on which service times give the longest average wait with several servers (Gupta and Osogami) is false, in quiet and in busy systems. In very quiet systems we know exactly when it holds: 4 fixed moments, 3 or more servers; 5 moments, 6 or more servers; never for 6 or more moments | No earlier report found | Written proof at low load; computer-assisted exact proof for 2 servers at loads of 50% to 90% |
| [voting-power](voting-power): the Shapley-Shubik power of voters differs from their voting weights by at most order sqrt(largest weight), and that is the exact order. Kurz (7 December 2026) calls this question open | No earlier answer found in two rounds of searching; one 1982 paper not read | Two-page written proof; a second and a third AI reader went through every step and found no mistake |
| [neural-circuits](neural-circuits): a December 2026 conjecture on which pairs of neurons must be recorded together to work out a circuit (arXiv:2603.18497v2, Conjecture 9) is false: 14 neurons pass both tests and still cannot be determined | No earlier report found; the conjecture is two days old | One-page written proof, found separately by two AI agents, two kinds of computation |
| [sensor-placement](sensor-placement): a 2011 conjecture on the best places for sensors (arXiv:1109.5466, Conjecture 5.1) fails with 9 sensors and 9 places | No earlier report found; a small result | Exact arithmetic, two separate programs |
| [fair-sequences](fair-sequences): a 2018 conjecture on fair timetables (Pessoa, Aloise, Cabral) is false: with 11 tasks and at most 240 slots, every best timetable gives a less important task more turns than a more important one | No earlier report found in two rounds of searching | Exhaustive search by three separate programs |
| [booby-traps](booby-traps): a 2020 conjecture on the form of optimal strategies in a search game with booby traps (Lidbetter, Lin) fails for 5 boxes and 2 traps (small result) | No earlier report found | Half-page proof by hand, exact arithmetic |
| [two-waves](two-waves): the best lockdown strength does not always end the first wave exactly at herd immunity (a remark in a 2025 thesis suggested it does) | Only a short search | Rigorous decimal arithmetic, small result |
| [service-times](service-times): a 2008 conjecture on how long to work on impatient tasks (Glazebrook, Punton) is false: with more tasks waiting, the rule can give each one more time (small result) | No earlier report found; three citing works not read | Interval arithmetic, two more programs |
| [truth-telling](truth-telling): a proposition left open in a thesis on sharing scan capacity (Zonderland) is true: honest forecasts are an equilibrium for every group of four or more (small result) | The thesis already states it; whether the journal version has a proof is not known | Short written proof |
| [maximum-parsimony](maximum-parsimony): Fischer's 2019 conjecture on evolutionary trees and "fewest changes" (arXiv:2403.01282, Conjecture 1), proved for n >= 6k-3 leaves (k >= 3) against every other tree; three changes are settled for every n >= 12. The full conjecture (n >= 4k+1) stays open | No earlier report found | Written proof and Lean 4 proof |
| [herd-immunity](herd-immunity): a 2023 conjecture (Ball, Critcher, Neal, Sirl) is true: in households of equal size, herd immunity through an epidemic needs more immune people than random vaccination | No earlier proof found; still a conjecture in a 2025 thesis by one of the authors | **Lean 4** (rerun from a clean copy); two different one-page proofs, found separately by two AI agents
| [herd-immunity/shifted-contacts](herd-immunity/shifted-contacts): a 2025 thesis conjecture (Critcher) is true: if a lockdown moves contacts from outside into the household, herd immunity afterwards needs even more immune people | No earlier proof found; the authors have a related manuscript in preparation | Two proofs, found separately by two AI agents, exact arithmetic |
| [household-epidemics](household-epidemics): a 2016 conjecture comparing two reproduction numbers for epidemics in households (Ball, Pellis, Trapman) is true | No earlier proof found | Two different one-page proofs, found separately by two AI agents, exact arithmetic |
| [patch-populations](patch-populations): a 2021 conjecture on animal populations in connected habitats (Elbetch, Benzekri, Massart, Sari) is true: under a balance condition, movement never lowers the total population. The condition cannot be dropped | No earlier proof found; the inequality used is classical | Short written proof, exact arithmetic |
| [lee-yang-covers](lee-yang-covers): two partial results on a December 2026 conjecture about phase transitions on graph covers (arXiv:2612.02542): true for wheels and for all graphs that fall apart into trees and one-cycle pieces when one vertex is removed | No earlier report found for these cases. The topic is active, others have posted different special cases | Written proof using lemmas from the paper, followed by three AI passes, numerical tests |
| [processor-sharing](processor-sharing): claimed proofs of conjectures from a 2007 thesis on a server shared by all jobs | Searched only briefly | **Not checked yet.** Written argument by one AI agent, floating point tests |
| [sandwich-n159](sandwich-n159): Sun's conjecture on sandwiches of the second kind (OEIS A210479 comment) fails at n = 159 | No earlier report found | Exact arithmetic, two separate programs |
| [sun-conjecture-4-30-iii](sun-conjecture-4-30-iii): Sun's Conjecture 4.30(iii) (arXiv:1211.1588) fails at m = 1, n = 2 | No earlier report found; a small edge case | Exact arithmetic |
| [simplex-no-solution](simplex-no-solution): the "at least one exists" half of a conjecture on simplices (Integers 24 (2024), #A60, Conjecture 1) is false | No earlier report found for this half. The "at most one" half was disproved earlier by others | Written proof; Lean 4 proof for every y >= 2 |
| [laplacian-energy](laplacian-energy): LE(G) >= 2(n - alpha(G)) (arXiv:2611.03879v2, Table 1, row 40) is false | **Disproof not new.** The 24-vertex example may be the smallest known | Exact arithmetic, Lean 4 |

Everything tried so far is in the [research log](research-log.md).

## Found independently, but published first by others

| Result | Earlier source |
|---|---|
| A counterexample at 778,368 (OEIS A237597) | [ryan-opatka/settled-conjectures](https://github.com/ryan-opatka/settled-conjectures), 22 November 2026 |
| A counterexample at 1,471 (OEIS A237598). It also fails at 105,386 | [ryan-opatka/settled-conjectures](https://github.com/ryan-opatka/settled-conjectures), 22 November 2026 |
| The 48-vertex graph for LE(G) >= 2(n - alpha(G)) | [alvinhhh/solved-conjectures](https://github.com/alvinhhh/solved-conjectures), 11 December 2026 |
| Two simplices with the same data (the "at most one" half) | [trureturing issue 7333](https://github.com/the-omega-institute/trureturing/issues/7333#issuecomment-5733245266), 18 September 2026; [foraevum/solved-conjectures](https://github.com/foraevum/solved-conjectures), December 2026 |
| A 15-vertex graph with total distance 335 (arXiv:2611.41641, diameter 5; the best tree has 334) | [Zenodo 24804308](https://zenodo.org/records/24804308) |
| Bursty arrivals (Asanjarani and Nazarathy, arXiv:1905.01736): c^2 >= 1 is true and the stronger ordering is false. Our proof and example: [bursty-arrivals](bursty-arrivals) | Q.-M. He, [J. Appl. Probab. 58 (2021)](https://doi.org/10.1017/jpr.2021.18); Y. Shmalo, [mmpp-stationary-order](https://github.com/yspennstate/mmpp-stationary-order), November 2026 |
| Interpolation errors (arXiv:2508.13554, Conjecture 6.1) is false. Our version covers every odd derivative: [interpolation-errors](interpolation-errors) | [trureturing pull request 11705](https://github.com/the-omega-institute/trureturing/pull/11705), 1 October 2026 |
| Compartment models (arXiv:2412.05283, Conjecture 4.6) fails in a boundary case: [compartment-models](compartment-models) | [AI-Biology-Lab pull request 1](https://github.com/ArtificialZeng/AI-Biology-Lab/pull/1), 30 October 2026 |
| Nucleolus and voting weights (arXiv:1405.0823, Conjecture 6) is false: end of [voting-power](voting-power) | A. Doi, [preprint](https://atsuhitodoi.github.io/paper2.pdf), December 2026, crediting Z. He, 13 December 2026 |
| No bound linear in the largest weight for the Shapley-Shubik index (arXiv:1808.03197, Conjecture 2): example in [voting-power](voting-power) | S. Kurz, arXiv:1808.03165v3, Corollary 5.7, 7 December 2026 |

**Newness checks on 23 December 2026.** Besides papers and web searches, the main results were compared with about 20 public collections of AI-made mathematics (AI-Biology-Lab, lefttosolve, trureturing, atlas-lean, formal-papers-2026 and others). None of the results listed as new above appeared there. Large collections could be searched only by title or keyword, and one (physics-commons) and Zenodo could not be searched. "No earlier report found" is not a proof of newness.
