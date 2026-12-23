# Voting power can stray far from voting weight, even when nobody is big

**Setting.** Each voter has a weight; the weights add up to 1. A group wins if its total weight reaches the quota q. The *Shapley-Shubik index* is the usual measure of power: let the voters join in random order; your power is the chance that you are the one who turns a losing group into a winning one.
People often assume that power is close to weight when no voter is large. How close?

**Conjecture** (S. Kurz, "A note on limit results for the Penrose-Banzhaf index", arXiv:1808.03197, Conjecture 2; also in "Approximating power by weights", arXiv:1802.00497). Let D be the largest weight. The total difference between power and weight, added over all voters, is at most 5 D / min(q, 1-q).
The second paper calls it "an important open problem" whether there is any bound of the form c D / min(q, 1-q).

**Theorem.** There is no such bound, for any constant c. The total difference can be of order sqrt(D), much larger than D.

## The example
Take a number s >= 1. There are 2s+1 large voters with weight L = 4s-2 and 2s-1 small voters with weight 1, and the quota is sL + s.

With s = 50: 101 voters with weight 198, 99 voters with weight 1, quota 9950 of 20097 (49.5%). The 99 small voters have 0.5% of the votes and 5.6% of the power. The total difference is 0.10146, and the conjecture allows only 0.09950.

| voters | 100 | 196 | 200 | 400 | 800 | 1600 |
|---|---|---|---|---|---|---|
| difference * min(q,1-q) / D | 3.43 | 5.04 | 5.10 | 7.45 | 10.76 | 15.44 |

**Proof.**
1. *Total weight.* (2s+1)(4s-2) + 2s-1 = (2s-1)(4s+3). So D = 2/(4s+3), all small voters together have weight 1/(4s+3), and q = s(4s-1)/((2s-1)(4s+3)), which is below 1/2 and tends to 1/2.
2. *When is a small voter decisive?* The group before must have weight exactly sL + s - 1. All small voters together weigh 2s-1 < L, so the group has exactly s large and s-1 small voters.
3. *How often?* So the first 2s-1 voters contain s large ones, and the next one is one of the s remaining small ones among 2s+1 voters. The chance is P = C(2s+1,s) C(2s-1,s-1) / C(4s,2s-1) * s/(2s+1), which equals C(2s-1,s) C(2s,s+1) / C(4s,2s+1).
4. *It is large.* Write B(m) = C(2m,m). Then C(2s-1,s) = B(s)/2, C(2s,s+1) = B(s) s/(s+1) and C(4s,2s+1) < B(2s). With 4^m/(2 sqrt(m)) <= B(m) <= 4^m/sqrt(pi m) this gives P >= s/(s+1) * sqrt(2 pi/s)/8. (In fact P is about 1/sqrt(2 pi s).)
5. *Total difference.* Voters of the same size have the same power, so for P > 1/(4s+3) the total difference is 2(P - 1/(4s+3)). Times q/D this is q((4s+3)P - 1), which grows like sqrt(2s/pi). It exceeds every constant c for large s. QED

**In words.** Nearly half of the votes are needed, and the large voters come in blocks. Around the middle of the order the group is often just short of a full block boundary, and then the small voters decide.

The same papers expected the game with weights (n-1, 1, ..., 1) to be the worst case for its number of voters. That fails for 12 voters: weights 9, 9, 9 and nine times 1, quota 18, gives the ratio 46/55 = 0.836 instead of 10/12 = 0.833.

## A second, very small point (published first by others)
Conjecture 6 of arXiv:1405.0823 claims that the nucleolus (another way to share power) differs from the weights by at most D / min(q, 1-q). It fails for three voters with weights 2/5, 3/10, 3/10 and quota 13/20: every winning group needs voter 1, who therefore gets everything. The difference is 6/5, and the bound is 8/7.
**This is not new.** A. Doi, [The Distance between the Nucleolus and the Weights in Proper Weighted Voting Games](https://atsuhitodoi.github.io/paper2.pdf) (December 2026), already shows that the factor 1 fails and that 2 is best possible, and credits an earlier preprint by Z. He (13 December 2026).

## Status
- **Newness:** no earlier answer found by 23 December 2026. The newest arXiv version of the paper (v2, 24 July 2026) still states Conjecture 2, and arXiv:1802.00497v3 still lists the question as open. Kurz's other conjectures are being worked on by others right now (see above), so this may change quickly.
  *Not read:* the journal version (Theory and Decision 88 (2020)), most citing papers, and A. Neyman, "Renewal theory for sampling without replacement" (Ann. Probab. 10 (1982)). Neyman proves that the difference tends to 0 as the largest weight does; this result does not contradict it, but his paper could contain a similar example.
- **Checked:** `python check.py` computes the power from its definition in exact fractions and compares it with a count over all orders on small games.
- Example found by an AI agent (Claude Fable); proof for all s by a second model (Claude Opus). Not peer reviewed.
