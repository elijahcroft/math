# math

Counterexamples and proofs for published conjectures. By Elijah Croft, found with computational help from Claude (Anthropic).

Nothing here has been peer reviewed. "No earlier report found" describes a search, not a guarantee of being first.
Every folder has a program or a proof you can check yourself.

| Result | Status | How it was checked |
|---|---|---|
| [auction-payments](auction-payments): a 2012 conjecture that a winner's payment rises no faster than their bid (arXiv:1209.2131) is true for up to 5 winners and false from 6 on. The rate has no ceiling | No earlier report found | Written proofs, exact arithmetic, the disproof and the case of up to 5 winners also in Lean 4, found separately by two AI agents |
| [queue-moments](queue-moments): a 2011 conjecture on which service times give the longest average wait with several servers (Gupta and Osogami) is false | No earlier report found | Written proof at low load, exact arithmetic, found separately by two AI agents; simulations show it at busy loads too |
| [bursty-arrivals](bursty-arrivals): two 2019 conjectures on Markov-modulated Poisson arrivals (Asanjarani and Nazarathy, arXiv:1905.01736). "c^2 >= 1" is true, with a three-line proof; the stronger ordering is false | Newness check running; the short proof may be known under another name | Written proofs, exact arithmetic, two separate programs |
| [sensor-placement](sensor-placement): a 2011 conjecture on the best places for sensors (arXiv:1109.5466, Conjecture 5.1) fails with 9 sensors and 9 places | No earlier report found so far, fuller check running; a small result | Exact arithmetic, two separate programs |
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
