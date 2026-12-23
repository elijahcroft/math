# Scarce vaccine: always to the household with the most unvaccinated people?

**In plain words.** If vaccine is scarce, a natural rule gives the next dose to a household with the most unvaccinated members (the "equalising strategy"). Ball, Mollison and Scalia-Tomba conjectured in 1997 that this rule is optimal in the standard household model. This is **not settled in general**. Here it is proved for all households of up to 11 people, whatever the infectious period, and for larger households when the disease spreads weakly or very strongly. No counterexample was found, and both agents who worked on it think that it is true.

**Source.** F. Ball, D. Mollison, G. Scalia-Tomba, "Epidemics with two levels of mixing", Ann. Appl. Probab. 7 (1997), 46-89; repeated in later papers, among them M. Keeling, J. Ross, Epidemics 11 (2015), 7-13, where sizes 2 to 4 are reported as proved. We have not read the 1997 paper itself, only later papers that quote it.

**Statement.** Let mu_n be the mean size of an outbreak in a household of n people that starts with one of them. Then n mu_n is convex: Delta_n = (n+1) mu_{n+1} - 2n mu_n + (n-1) mu_{n-1} >= 0. Person i contacts each other member independently with a probability p_i, and the p_i are independent with the same law.

## Results
| Household | Law of the infectious period | How |
|---|---|---|
| up to 11 people (n <= 10) | every law | exact computation, Theorem 2 of [agent-1](agent-1) |
| up to 9 people (n <= 8) | every law, and even every nonincreasing sequence of escape probabilities | exact computation, a different method, Theorem 1 of [agent-2](agent-2) |
| any size | n E p <= 1, or strong spread (explicit condition) | written proofs, Theorems 1 and 4 of [agent-1](agent-1) |
| up to 61 people | constant period, every rate | exact computation, Theorem 3 of [agent-1](agent-1) |
| up to 37 people | exponential period, every rate | the same |

**The idea for 11 people.** Fix how many housemates each person contacts. Given these numbers, *who* is contacted is a uniformly random choice, whatever the disease. So it is enough to look at the finitely many patterns of contact numbers: 352,716 for n = 10. For each of them the averaged second difference is positive (it is 0 only if nobody contacts anybody).

## Two neighbouring statements that are false
- If every case contacts **exactly two** random housemates, the rule fails for n = 19 to 46: leaving 20 and 18 people unprotected is better than 19 and 19 (580.4801 against 580.4904 expected cases, in units of household members). Exact, two programs.
- If the escape probabilities are any nonincreasing sequence, convexity fails from n = 11 (exact, two programs). So a general proof must use that all people are drawn from the same population.

## Checks
- `patterns.js` (written separately from the agents' programs, by another Claude Opus 5.6): all patterns for n <= 10, smallest value 1/55 = 0.018 at n = 10 in double precision with rounding errors near 1e-12; compared with brute force over all contact choices for n <= 3.
- `eq_check.py` (also separate): repeats the second method for n <= 8, and a variant of it confirmed n = 9.
- The two agents worked without seeing each other's results and agree wherever they overlap.

**One series for all household sizes (constant infectious period).** Two agents, working separately, reduced the conjecture for a fixed infectious period to the same statement: all coefficients of one explicit power series are nonnegative. This is known by exact computation for the first 64 terms and every contact probability, and for all terms with few extra edges; a proof for all terms is missing. So for a fixed infectious period the conjecture holds for households of up to 65 people. The tightest place is close to the threshold where large outbreaks begin; there the positive part is still about 1.4 times the negative part (numerical). See [agent-3](agent-3) and [agent-4](agent-4). `series_check.py` is a third program: it confirms the reduction for up to 24 people and four contact probabilities.

**Newness:** no proof or counterexample for general sizes found by 23 December 2026. L. Critcher's thesis (Nottingham, June 2025) still calls the statement a conjecture with "proof of optimality given in certain special cases". Which cases are known is not fully clear: the closing section of F. Ball, O. Lyne, Math. Biosci. 177-178 (2002), 333-354 seems to mention further ones and should be read. Not peer reviewed.
