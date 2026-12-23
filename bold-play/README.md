# When prices rise, bold play is not always best

**In plain words.** You have less money than a house costs, and the only way to get the rest is a casino with one kind of bet: with chance w you win r times your stake, otherwise you lose the stake. The price of the house rises by the factor 1+a every day. "Bold play" means staking everything, or just enough to reach the price. Without rising prices bold play is known to be best when the casino is fair or unfavourable, that is w ≤ 1/(1+r).

R. Chen, L. Shepp and A. Zame ("A bold strategy is not always optimal in the presence of inflation", Journal of Applied Probability 41 (2004), 587-592) showed that rising prices can break this when r > 1, and made two conjectures from their computations:

1. for r < 1 bold play stays best in every fair or unfavourable casino;
2. for r > 1 it is best as long as a is below the bound ā = (1+r) r^-(1+1/K) - 1, K = ⌊ln w / ln(1-w)⌋.

R. Chen, L. Shepp, Y.-C. Yao and C.-H. Zhang (Journal of Applied Probability 42 (2005), 121-137) proved the first for w ≤ 1/2, reported an unsuccessful search for a counterexample, and repeated the conjecture for the rest.

**Result: both are false.** Money is counted in units of the current price, so the goal is always 1 and money is divided by 1+a after each bet.

| r | a | w | money | first stake, then bold | chance with this plan | chance with bold play |
|---|---|---|---|---|---|---|
| 4/5 | 1/50 | 5/9 (fair) | 139009/253125 | 294491/810000 | **0.522024** | less than 0.520968 |
| 4/5 | 1/50 | 111/200 (unfavourable) | the same | the same | **0.521171** | less than 0.520285 |
| 2 | 1/20 (ā = 0.0607) | 1/3 (fair) | 147/500 | 1323/8000 | **0.259259** | less than 0.253270 |

**Why.** Without rising prices these plans tie. Bold play can leave a small remainder that needs many more bets, and rising prices punish the lost time. The first, more careful stake aims at amounts from which bold play finishes exactly.

## Proof for whole families
Put p = (1+a)/(1+r), and let V be the winning chance of bold play. Bold play stakes everything below p, so V(g) = w V(g/p) there; for p ≤ g < 1 it wins at once or falls to (g/p - 1)/r, so V(g) = w + (1-w) V((g/p - 1)/r).

**Conjecture 1.** Assume p(1 + rp + rp²) < 1. For every r between (√5-1)/2 = 0.618... and 1 this holds for all small a > 0. Take the money f = p²(1 + rp + rp²) and the first stake s = p²(1 + rp - p²).
- A win leads to p(1+rp), and a further loss there to p; so this branch wins with chance w + (1-w)w. A loss leads to p³, with chance w³. Together D = w²(2 - w²).
- Bold play from f stakes everything. After a win it passes through p(1+rp+rp²), p + p², p/r and h = (1-r)/r² with each loss. So V(f) = w[1 - (1-w)³(1 - V(h))].
- In a fair or unfavourable casino the money times (1+a)^(number of bets) never grows on average. At least one bet is needed from h, so V(h) ≤ h/(1+a).
- For w = 1/(1+r) one has w(2-w²) = 1 - (1-w)³(1-h), and therefore D - V(f) ≥ w²(1-w)(2w-1) · a/(1+a) > 0. Since the plan and the bound depend continuously on w, it also holds for w slightly below 1/(1+r). QED

**Conjecture 2.** For every r > 1 and all small a > 0: f = p²(1+2rp), s = p²(1 + rp - p) and w = 1/(1+r) give D = w²(1 + 2(1-w)) and V(f) = w[1 - (1-w)²(1 - V(1/r))] with V(1/r) ≤ (1/r)/(1+a), hence D - V(f) ≥ w²(1-w) · a/(1+a) > 0. In a fair casino ā > 0 for every r > 1, because (1+1/r)^K > r. QED

**Not settled:** r ≤ 0.618, where a limited search found nothing.

**Checks.** `check.py` plays the game straight from the rules in exact fractions and encloses the chance of bold play from both sides; it confirms the table and the formulas on 60 random pairs (r, a). `bold_verify2.py`, `bold_family.py`, `family2.py` are separate programs of the finder. The formula for K was read from a scan of page 590.

Found and proved by one Claude Opus 5.6, checked by another. A referee and a newness check are at work. Not peer reviewed. This is about probability, not advice for gamblers: in all these casinos every plan loses on average or breaks even at best, before the price rise.
