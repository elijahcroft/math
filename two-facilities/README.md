# Placing a school and a clinic when nobody has to tell the truth: the exact guarantee

**In plain words.** Two different facilities, say a school and a clinic, are to be built. Everybody's address is known, but whether a person needs the school, the clinic or either of them is private, and people may lie. A simple rule that nobody can cheat works like this: (1) ignore the wishes and find two good places for the addresses alone, with a method that is at most α times worse than the best; (2) choose the cheapest way to put the two facilities on these two places. How much worse than the best plan can this be?

M. Li, P. Lu, Y. Yao and J. Zhang (IJCAI 2020, [arXiv:1907.08918](https://arxiv.org/abs/1907.08918)) proved a factor of at most 1+2α, for distances of any kind.

**Result.** The exact factor is

**R(α) = (1 + α + sqrt(α² + 6α + 1)) / 2.**

| α | R(α) | 1+2α |
|---|---|---|
| 1 | 1+√2 = 2.414 | 3 |
| 1.5 | 3 | 4 |
| 5 | 6.742 | 11 |

**Already known:** on a line with α = 1 the authors conjectured 1+√2, and a later version of the paper, with X. Sha (Games and Economic Behavior 2026), is reported to prove it. **That article could not be opened and must be read before anything here is called new.** Its abstract still gives 1+2α for general distances. A near relative with a different cost: P. Kanellopoulos and A. Voudouris, [arXiv:2607.21046](https://arxiv.org/abs/2607.21046).

**Why R(α) cannot be lowered.** Let R = R(α), o = (R-1)/(2R). On a line, very many people at 0 need the clinic; a group of weight 1 at o and a group of weight 1-2o at 1 need the school. The best plan (clinic at 0, school at o) costs (1-2o)(1-o). The places 0 and 1 cost o for the addresses alone, which is exactly α times the best. With them the school costs 1-o in either place. The ratio is 1/(1-2o) = R. For α = 3/2: three people at 1/3, one at 1, fifty at 0; best plan 2/3, the rule 2.

## Proof of the upper bound
d is the distance, o1, o2 the best places, s1, s2 the places found in step 1. Put every person into group S1 or S2: the facility needed, or for people who accept both the nearer one in the best plan. OPT = OPT1 + OPT2, OPTk = sum of d(x, ok) over Sk. The rule costs at most SC1 + SC2 with SCk = min(d(Sk, s1), d(Sk, s2)), where d(Sk, s) is the sum of d(x, s) over Sk. And the sum over all x of min(d(x, s1), d(x, s2)) is at most α OPT.

**Lemma.** Let (1+√2)/2 ≤ A ≤ 2 and B = 3A - 1 - 2 sqrt(2A(A-1)); then 1 ≤ B ≤ A. For all points s1, s2, o there is λ in [0,1] such that for every point x

λ d(x,s1) + (1-λ) d(x,s2) ≤ A d(x,o) + B min(d(x,s1), d(x,s2)).

**The bound follows.** Sum the lemma with o = ok over Sk. The left side is at least SCk. So the rule costs at most A OPT + Bα OPT. Put A = 2/(2-s²); then B = (2-s)²/(2-s²), and A + αB is smallest, with value R(α), at s = 2α/(α+R), which lies in the allowed range for every α ≥ 1. (A + αB = R becomes a quadratic equation in s with one double root exactly when R² = (1+α)R + α.)

**Proof of the lemma.** If s1 = s2 it is clear, as B ≥ 1. Otherwise scale d(s1,s2) = 1 and let a = d(o,s1) ≤ b = d(o,s2) (else exchange names). Put e = a+b-1 ≥ 0, κ = (A-B+1)/2, c = (A+B-1)/2, and **λ = min(1, Ab - κe)**. Then
- (i) (1-λ)(b-a) ≤ (B-1)a,
- (ii) 1-λ ≤ Aa,
- (iii) λ ≥ (1+B-A)/2,
- (iv) λ ≤ Ab - κe.

(iv) holds by choice. For λ = 1 the others are clear. Let λ < 1. With P = 1-A+Aa and Q = 1-2a we have 1-λ = P-ce and b-a = Q+e. (ii): 1-λ ≤ P ≤ Aa. (iii): λ = κ + cb - κa ≥ κ + (B-1)a ≥ κ ≥ (1+B-A)/2, as b ≥ a and A ≥ B. In particular λ ≥ 0. (i): let F(e) = (P-ce)(Q+e).
- PQ = a(3A-2) - (A-1) - 2Aa² ≤ (B-1)a, because (A-1)/a + 2Aa ≥ 2 sqrt(2A(A-1)). (For a = 0, P ≤ 0 and λ = 1.)
- If P ≤ cQ, F is decreasing for e ≥ 0, so F(e) ≤ PQ.
- If P > cQ, that is a > a1 = (c+A-1)/(A+2c): if P+cQ ≤ 0, then Q+e ≤ 0 because P-ce > 0, and F ≤ 0. Otherwise F ≤ (P+cQ)²/(4c), and P+cQ = (B+1-A)/2 - (B-1)a does not increase with a, while (B-1)a does not decrease. At a = a1 we have P = cQ and the bound is PQ ≤ (B-1)a1.

Let p, q, r be the distances of x to s1, s2, o.
- **p ≤ q, r ≤ a.** p ≥ a-r and q ≤ b+r. Left minus right side is at most (1-λ)(b+r) - (B-λ)(a-r) - Ar. At r = 0 it is ≤ 0 by (i), and its slope 1+B-A-2λ is ≤ 0 by (iii).
- **p ≤ q, r > a.** q ≤ p+1 gives at most (1-λ) - (B-1)p - Ar ≤ (1-λ) - Aa ≤ 0 by (ii).
- **q ≤ p.** Let r0 = b - e/2, so 0 ≤ r0 ≤ b. For r ≤ r0, p ≤ a+r and q ≥ b-r give at most V(r) = λ(a+r) - (B-1+λ)(b-r) - Ar, which is linear with V(0) ≤ 0 (a ≤ b) and V(r0) = λ - Ab + κe ≤ 0 by (iv). For r0 < r ≤ b, p ≤ q+1 and q ≥ b-r give at most λ - (B-1)(b-r) - Ar, which decreases in r and equals V(r0) at r0. For r > b it is at most λ - Ab ≤ 0. QED

**Checks.** `check.py` tests the lemma in exact fractions for 7,304 positions of o (all corner points x of each case), shows that a slightly smaller B fails, and runs the whole rule on random small towns: never above R(α). Proof by one Claude Opus 5.6, read step by step and tested with a separate program by another. Not peer reviewed.
