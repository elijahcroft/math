# Counterexamples to published conjectures

Mathematicians publish conjectures: statements they believe but cannot prove. One example that breaks the rule is enough to settle it. Here are six we broke, each with a short page in plain words and a small program that lets you check it yourself.

By Elijah Croft, found with computational help from Claude (Anthropic). Nothing here has been peer reviewed.

| | What was believed | What breaks it | Checked by | Paper |
|---|---|---|---|---|
| **[1. Waiting lines](counterexamples/1-waiting-lines.md)** | One special pattern of service times gives the longest average wait (Gupta, Osogami 2011) | Service times 1, 4, 6 make customers wait longer than the "worst case" 0, 3, 5 | Proof, exact programs | [PDF](https://doi.org/10.5281/zenodo.25587468) |
| **[2. Rising prices](counterexamples/2-rising-prices.md)** | When betting everything stays the best plan while prices rise (Chen, Shepp, Zame 2004) | Casinos where a careful first bet wins more often, and the exact rule | **Full computer proof (Lean)** | [PDF](https://doi.org/10.5281/zenodo.25587535) |
| **[3. Fair timetables](counterexamples/3-fair-timetables.md)** | A more important task never needs fewer turns (Pessoa, Aloise, Cabral 2017) | Ten tasks where every best timetable breaks this | Proof with a complete search | [PDF](https://doi.org/10.5281/zenodo.25587573) |
| **[4. Numbered networks](counterexamples/4-numbered-networks.md)** | Differences never need more values than sums (Haslegrave 2023; also Harrington and co-authors) | A network with 86 points: 4 sums are enough, 4 differences are not | **Full computer proof (Lean)** of the general case | [PDF](https://doi.org/10.5281/zenodo.25587615) |
| **[5. Superspreaders](counterexamples/5-superspreaders.md)** | How long an infection lasts does not depend on the shape of the infectious period (Clancy 2018) | An explicit case where it dies out sooner than the formula says | Proof, exact programs | [PDF](https://doi.org/10.5281/zenodo.25587649) |
| **[6. Search on a line](counterexamples/6-search-on-a-line.md)** | A published *theorem* on when not to turn round early (Alpern, Lidbetter 2020) | Four places where turning early is faster, and the corrected condition | **Full computer proof (Lean)** | [PDF](https://doi.org/10.5281/zenodo.25587688) |

Each paper has its own permanent link on Zenodo, a public research archive run by CERN.

**Why these six?** Each breaks a claim that was printed or is openly published, no earlier disproof was found, and each was checked in at least two independent ways. "None found" describes a search, not a guarantee of being first; every page says what has not been read, and [newness-check.md](newness-check.md) lists what was searched.

## Check one yourself
You need Python 3 and nothing else. [Download the files](https://github.com/elijahcroft/math/archive/refs/heads/main.zip), unzip, open the folder `counterexamples` and run, for example:

    python check_1_waiting_lines.py

Each program prints the numbers and ends by saying what was broken. Five take under a second, number 3 about 15 seconds.

## Conjectures that turned out to be true
Not counterexamples, but the strongest of the proofs, each checked completely in Lean:

- [Hiring when applicants may refuse](hiring-with-refusals): the best plan is still "let some pass, then ask everybody who is the best so far" (Tamaki, Ohno 2000).
- [The slot machine question](feldman-bandit): always playing the machine most likely to be the good one is best (Nouiehed, Ross 2018).
- [A repairman on a street](repairman-on-a-line) should never drive past a customer and come back later (van Ee, Sitters 2018).
- [Fair classroom lotteries](leximin-allocations) always hand out more than half of the largest possible number of rooms (Kurokawa, Procaccia, Shah 2015).

## Everything else
- **[All results](all-results.md)**: the complete list, small ones included, sorted into false, true and partial, with what others published first.
- [Research log](research-log.md): everything tried so far, including what failed.

## Licence and credit
Programs and Lean files: MIT ([LICENSE](LICENSE)). Written material (proofs, notes, README files): CC BY 4.0 ([LICENSE-TEXT.md](LICENSE-TEXT.md)). Both allow reuse on the condition that credit is given. To cite: Elijah Croft, *math: counterexamples and proofs for published conjectures*, https://github.com/elijahcroft/math, with the folder name and the date of the version used.
