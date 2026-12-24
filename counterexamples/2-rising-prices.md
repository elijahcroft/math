# 2. Rising prices: betting everything is not always best

**The question.** You need more money than you have, and the only way to get it is a casino with one kind of bet. The price of what you want goes up a little every day. How should you bet to have the best chance of getting there?

**What was believed.** "Bold play" means betting everything, or just enough to reach the goal. When prices stand still it is the best plan in any fair or unfair casino. R. Chen, L. Shepp and A. Zame (2004) saw that rising prices can break this, and made two conjectures about when bold play stays best.

**What breaks it.** Both conjectures fail. In these casinos a more careful first bet, followed by bold play, wins more often:

| a win pays | price rise per bet | chance to win a bet | careful first bet | bold play |
|---|---|---|---|---|
| 0.8 times the stake | 2% | 5/9 (fair) | **52.20%** | 52.10% |
| 0.8 times the stake | 2% | 111/200 (unfair) | **52.12%** | 52.03% |
| 2 times the stake | 5% | 1/3 (fair) | **25.93%** | 25.33% |

**The whole answer.** We also have an exact rule for every casino of this kind: bold play is best exactly when one number passes a simple test. In a fair casino that pays more than the stake it is *never* best once prices rise.

**See it yourself.** `python check_2_rising_prices.py` (under a second, exact fractions).

**Why it matters.** Bold play is a classic result of probability theory (Dubins and Savage, 1965). This settles when it survives rising prices.

**How sure are we?**
- **Checked completely by computer** in the proof language Lean 4, including the exact rule, with no outside theorem assumed. Plans that toss extra coins are left out there.
- Also a proof on paper, refereed by two further AI models.
- Earlier disproof of these two conjectures: none found. Close relatives are known, so the idea itself is not new. Bold play can fail when late success counts less (R. Chen, 1977). It can also fail when the number of bets is limited (Dvoretzky, in the book of Dubins and Savage; Y.-C. Yao, 2007, who also names a case with a limited number of bets, rising prices and a win of more than the stake). The conjectures are about unlimited play. Yao's paper has been read (introduction and theorems); Chen's is known only through it.
- Not peer reviewed.

**Paper.** PDF with the full proof, and all programs: [doi.org/10.5281/zenodo.25587534](https://doi.org/10.5281/zenodo.25587534) (this link opens the newest version)

**Source.** R. Chen, L. Shepp, A. Zame, *Journal of Applied Probability* 41 (2004), 587-592; repeated in R. Chen, L. Shepp, Y.-C. Yao, C.-H. Zhang, same journal 42 (2005), 121-137. Close relatives: R. Chen, *Z. Wahrscheinlichkeitstheorie* 39 (1977), 167-174; Y.-C. Yao, *Journal of Applied Probability* 44 (2007), 212-225. **Full details:** [bold-play](../bold-play)

*This is about probability, not advice for gamblers: in all these casinos you break even at best.*
