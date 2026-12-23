# Herd immunity in households: catching it needs more immune people than vaccinating at random

**Setting.** People live in households of the same size n. A disease spreads inside households and between them. A population has *herd immunity* when a new outbreak can no longer grow.
- h_C is the share of people who must be immune if we vaccinate at random.
- h~_D is the share if immunity comes from a first epidemic instead (the standard approximation used in the paper).

**Conjecture 4.12** (Ball, Critcher, Neal, Sirl, J. Math. Biol. 87 (2023) 83). For every common household size n > 1 and all infection rates for which an epidemic is possible, h~_D > h_C. The authors prove it for n = 2 and 3 and write that a proof for larger n "has not been forthcoming".

**Theorem.** The conjecture is true for every n >= 2, every positive finite rate of spread within households and every distribution of the infectious period with a finite positive mean.

## Why it is true
Pick one person, Ann. Her *possible infectors* are the household members from whom the disease could travel to her. The more of them are still susceptible, the easier a second outbreak grows.
- **After an epidemic:** if Ann escaped, all her possible infectors escaped too. Otherwise she would have been infected. So susceptible people come with their whole chain of infectors.
- **After random vaccination** of the same share of people, each housemate is susceptible independently of Ann.

The proof searches for Ann's possible infectors one contact at a time. At every step, whatever was seen before, the chance of finding another susceptible one is at least as large after an epidemic. So a population protected by an epidemic is easier to infect again than one with the same share vaccinated at random, and it needs more immune people.

The [full proof](proof.md) is about one page and uses only the standard contact graph and Harris's inequality.

**Limits.** It is about households of one common size. For mixed sizes the authors show that the order can reverse. It is about h~_D, not the exact level h_D of an epidemic that is stopped part-way. It compares a mathematical model with random vaccination by a perfect vaccine, and is not medical advice.

## Status
- **Earlier partial result:** Karan Anand, 12 November 2026, [DOI 10.5281/zenodo.24176799](https://doi.org/10.5281/zenodo.24176799), has computer-assisted proofs for households of **up to seven** people, for every distribution of the infectious period (programs and certificates for an article on the same question; only the abstract was read, and the article itself was not found).
- **Newness:** no earlier proof **for all household sizes** found by 23 December 2026 (web, arXiv, the register of deposited papers, titles of citing works, about 20 public collections of AI results). Anand's article must be read before this is announced. lefttosolve.com lists it as open, without contributions. L. Critcher's PhD thesis ("Disease-induced herd immunity and household epidemic models", Nottingham, 2025) proves only n = 2 and 3 and repeats the statement as Conjecture 2.16. The 2026 paper by Ball and Critcher (J. Math. Biol. 92, 77, PMC13111495) does not treat the question (main text read by an agent, supplement not read); it announces a manuscript "in preparation" on herd immunity with households and activity levels. Of the citing works, two were seen only as titles. A second round (Crossref, Europe PMC, DataCite, home pages of the authors) found nothing either; the arXiv author pages were not all checked.
- **Checked:** `python check.py` lists all contact graphs for small households in exact fractions; `check_second.py` tests the main claim of the second proof in floating point; `check_formula.py` is the agent's test for households of up to 15 people with the paper's own formula.
- **Two separate proofs.** Claude Opus and Claude Fable worked on this without seeing each other's work and proved it by different routes: [proof.md](proof.md) and [second-proof.md](second-proof.md). Both were followed line by line by a further Claude Opus.
- **Lean 4:** the whole conjecture, with existence and uniqueness of both immunity levels, is proved in [lean](lean) and was checked again from a clean copy. Continuous infectious periods need one more standard step that is not in Lean.
- Not peer reviewed.

## Second result: Conjecture 6.2 of the thesis
If the first epidemic runs under restrictions that move contacts from outside into the household, the immune share needed is even larger. Statement, proof, programs and a Lean 4 proof: [shifted-contacts](shifted-contacts).
