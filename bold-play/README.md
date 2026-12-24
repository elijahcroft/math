# When prices rise, bold play is not always best

**In plain words.** You have less money than a house costs, and the only way to get the rest is a casino with one kind of bet: with chance w you win r times your stake, otherwise you lose the stake. The price of the house rises by the factor 1+a every day. "Bold play" means staking everything, or just enough to reach the price. Without rising prices bold play is known to be best when the casino is fair or unfavourable, that is w ≤ 1/(1+r).

R. Chen, L. Shepp and A. Zame ("A bold strategy is not always optimal in the presence of inflation", Journal of Applied Probability 41 (2004), 587-592) showed that rising prices can break this when r > 1, and made two conjectures from their computations:

1. for r < 1 bold play stays best in every fair or unfavourable casino;
2. for r > 1 it is best as long as a is below the bound ā = (1+r) r^-(1+1/K) - 1, K = ⌊ln w / ln(1-w)⌋.

R. Chen, L. Shepp, Y.-C. Yao and C.-H. Zhang (Journal of Applied Probability 42 (2005), 121-137) proved the first for w ≤ 1/2, reported an unsuccessful search for a counterexample, and repeated the conjecture for the rest.

**Result: both are false, and here is the exact answer.** Let V(g) be the chance that bold play wins from the fraction g of the price, p = (1+a)/(1+r) and q = 1-w.

> **Theorem (complete answer).** Let r > 0, 0 < a < r and 0 < w ≤ 1/(1+r). Bold play is optimal **if and only if q W ≥ w**, where W = V(p^k/r)/w^k for any k with p^k < r (all such k give the same W).

One number decides. In particular:

| Casino | Bold play is optimal |
|---|---|
| fair, r < 1 | exactly when 1 + a ≥ r(1+r); so always when r ≤ 0.618 |
| fair, r > 1 | **never**, for any rise in prices |
| w ≤ 1/2, r ≤ 1 | always (the theorem of 2005, with a new proof) |
| unfavourable, w > 1/2, r < 1 | always if 1 + a ≥ r(1+r), otherwise exactly when V((1-r)/r²) ≥ w(2w-1)/q² |
| unfavourable, r > 1 | exactly when V(1/r) ≥ w/q; that is for a up to a critical rate, for example 0.01976 for r = 2 and w = 0.30 |

The full proof is in [exact-rule.md](exact-rule.md). What follows on this page is the earlier part: examples and two families that disprove the conjectures.

## Examples
Money is counted in units of the current price, so the goal is always 1 and money is divided by 1+a after each bet.

| r | a | w | money | first stake, then bold | chance with this plan | chance with bold play |
|---|---|---|---|---|---|---|
| 4/5 | 1/50 | 5/9 (fair) | 139009/253125 | 294491/810000 | **0.522024** | less than 0.520968 |
| 4/5 | 1/50 | 111/200 (unfavourable) | the same | the same | **0.521171** | less than 0.520285 |
| 2 | 1/20 (ā = 0.0607) | 1/3 (fair) | 147/500 | 1323/8000 | **0.259259** | less than 0.253270 |

**Why.** Without rising prices these plans tie. Bold play can leave a small remainder that needs many more bets, and rising prices punish the lost time. The first, more careful stake aims at amounts from which bold play finishes exactly.

## First proof, for two families
Put p = (1+a)/(1+r) and q = 1-w, and let V be the winning chance of bold play. Bold play stakes everything below p, so V(g) = w V(g/p) there; for p ≤ g < 1 it wins at once or falls to (g/p - 1)/r, so V(g) = w + q V((g/p - 1)/r). In particular V(p^j) = w^j. In a fair or unfavourable casino the money times (1+a)^(number of bets) never grows on average, so V(g) ≤ g/(1+a) for 0 < g < 1.

To land on t1 after a win and on t2 after a loss, start with f = p(t1 + r t2) and stake p(t1 - t2).

**Theorem 1 (against conjecture 1).** Let r < 1 and 1 + a < r(1+r), that is **a < r² + r - 1**. In the fair casino, w = 1/(1+r), bold play is not optimal. In an unfavourable one with w > 1/2 it is not optimal whenever (1-r)q² < (1+a) r² w(2w-1).

*Proof.* Pick d ≥ 1 with p(1 + p^d) < 1 and then m ≥ 1 with p(1 + r p^m + r p^(m+d)) < 1. Take t1 = p(1 + r p^m) and t2 = p^(m+d+1), and play boldly after the first bet. This wins with chance D = w² + q w^(m+1) + q w^(m+d+1). Bold play from f passes through p(1 + r p^m + r p^(m+d)), then after a loss p^m(1 + p^d), after m-1 wins p(1 + p^d), after a loss p^d/r, after d-1 wins p/r (here p < r is used), and after a loss h = (1-r)/r². So V(f) = w² + q w^(m+1) + q² w^(m+d-1)(w + q V(h)) and
D - V(f) = q w^(m+d-1) [w² - qw - q² V(h)], with V(h) ≤ h/(1+a).
In the fair case w² - qw = q² h, so the bracket is at least q² h a/(1+a) > 0. The other case is the stated inequality. QED

**Theorem 2 (against conjecture 2).** Let r > 1, a < (r-1)/2 and 1/(1 + r(1+a)) < w ≤ 1/(1+r). Then bold play is not optimal.

*Proof.* Pick m ≥ 1 with p(1 + 2r p^m) < 1, t1 = p(1 + r p^m), t2 = p^(m+1). Then D = w² + 2q w^(m+1), V(f) = w² + q w^(m+1) + q² w^m V(1/r), and D - V(f) = q w^m [w - q V(1/r)] ≥ q w^m [w - q/(r(1+a))] > 0. QED

Since the bound ā is positive for every r > 1 in the fair casino, conjecture 2 fails for every r > 1. The complete answer above contains both theorems.

**Checks.** `check.py` plays the game straight from the rules in exact fractions and encloses the chance of bold play from both sides; it confirms the table. `check_families.py` does the same for 150 random cases of each theorem. A referee (another model) re-derived the first proof, found no gap and gave the two theorems above, which are wider than the first version; programs in `referee/`. `bold_verify2.py`, `bold_family.py`, `family2.py` are the finder's. The formula for K was read from a scan of page 590.

**Checked by computer (Lean 4).** The folder [lean](lean) contains a complete formal proof of the theorem and of every line of the table except the numerical example 0.01976. Nothing is assumed: the theorem of Dubins and Savage for constant prices, which the written proof quotes, is proved there too, for casinos with one kind of bet. A strategy may use all earlier results and the present amount of money. Left out: strategies that toss extra coins, and the routine step from "within n bets, for every n" to "at some time". Written by one Claude Opus 5.6; a second one read the definitions and statements in `BoldPlay/Statement.lean` and repeated the whole check from a clean copy.

**Checks of the complete answer.** Two AI agents worked on the question without seeing each other's work. Both proved the complete answer for the fair casino, by different routes; the second proof is shorter and is given in [second-proof-fair.md](second-proof-fair.md). For unfavourable casinos only the first agent has a full proof. The second agent then refereed that proof as a hostile reader, and a third model read it line by line: no error found, three sentences made clearer. `check_rule.js` is that reader's own program (floating point): in 13,762 random casinos where the rule says "optimal" no single changed stake beat bold play, and in 10,908 where it says "not optimal" the plan of the proof won by exactly the predicted amount. As a control, the search with one changed stake finds a violation in 85 of 256 casinos where bold play is not optimal, so "none found" alone would be weak evidence; the proof carries the claim. The finder's exact programs are in `exact-rule-programs`.

**Newness: nothing found for rising prices, but the effect itself is known from 1977 for a close relative.** If the goal stays fixed and late success counts less (a discount factor), R. Chen, "Subfair primitive casino with a discount factor" (Zeitschrift für Wahrscheinlichkeitstheorie 39 (1977), 167-174), found that bold play fails in the corresponding range, again with the number 0.618, and R. Chen and A. Zame (same journal 49 (1979), 257-266) that it is optimal in the rest; both are known here only from a later paper that describes them (Yao 2007, see below). So this is the counterpart for rising prices, not a new phenomenon. The papers of 2004 and 2005 conjecture the opposite for rising prices although Chen is an author of both; the papers of 1977 and 1979 have not been read.

**A second close relative: a limited number of bets.** Y.-C. Yao (Journal of Applied Probability 44 (2007), 212-225; introduction and Sections 2 and 3 read on 23 December 2026) puts discounting, rising prices and a limited number of bets into one framework. His Theorem 1 says that bold play is best for w ≤ 1/2, r ≤ 1 (in the notation used here). His Theorem 3 says that with constant prices and at most n bets, 3 ≤ n < ∞, this condition is also necessary; Dvoretzky had examples before (in the book of Dubins and Savage). His Remark 3 names a case with rising prices, r > 1 and a limited number of bets where bold play fails, and says that the general question seems much more complicated. None of this covers unlimited play with rising prices, which is what the two conjectures are about.

Found and proved by one Claude Opus 5.6, checked by another, refereed and widened by Claude Fable. Not peer reviewed. This is about probability, not advice for gamblers: in all these casinos every plan loses on average or breaks even at best, before the price rise.
