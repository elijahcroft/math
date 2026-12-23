# How far can voting power be from voting weight? The exact order

> **Not new.** The same theorem was published on 12 December 2026 in the collection [solved-conjectures](https://github.com/alvinhhh/solved-conjectures/tree/main/results/shapley-rate) by alvinhhh: the worst-case total difference is between ρ/512 and 512ρ with ρ = min(1, sqrt(D/min(q,1-q))), for every quota, with a proof that is reported as fully checked in Lean 4. It is stronger than ours, since it gives the constants. We found ours on 23 December 2026 without knowing it. The proof here is kept as a second proof. (We read the statement and the summary there, not every step.)

**Setting.** Each voter has a weight; the weights add up to 1. A group wins if its total weight reaches the quota q. The *Shapley-Shubik index* is the usual measure of power: let the voters join in random order; your power is the chance that you are the one who turns a losing group into a winning one.
People often assume that power is close to weight when no voter is large. How close? Let D be the largest weight, p = min(q, 1-q), and E the total difference between power and weight, added over all voters.

**Known.** A. Neyman (1982): E tends to 0 when D does and q stays away from 0 and 1. S. Kurz conjectured in 2018 that E is at most a constant times D/p (arXiv:1808.03197, Conjecture 2).
**Kurz himself refuted this** in the third version of "Bounds for the diameter of the weight polytope" (arXiv:1808.03165v3, 7 December 2026, Lemma 5.6 and Corollary 5.7). He writes there: "Determining the true order of the approximation error of the Shapley-Shubik index is an interesting open problem."

**Theorem.** The true order is the square root of D/p.
1. There is a constant C with E <= C sqrt(D/p) for every voting game with weights.
2. There is a constant c > 0 such that for every quota q and every D <= p some game with largest weight at most D has E >= c sqrt(D/p).

So with no voter above 1% and a quota near one half, the total difference can be of the order of 10%, but not of a larger order. The [proof](proof.md) is about two pages. The constants are not computed; at q = 1/2 the constant C is at least 1.59.

## Why a square root, in words
Let the voters arrive one after another and watch the total weight climb towards the quota. When all large voters have the same weight, the total climbs in big steps. Just before the quota it can hang one small gap short, and then the small voters decide.
How likely is it to hang exactly there? Among about 1/D large voters the number that has arrived fluctuates by about sqrt(1/D), so one particular number has a chance of about sqrt(D). That much power goes to small voters with almost no weight: this is the lower bound.
The upper bound says that nothing worse can happen. The proof sorts the voters by size into levels, each twice as many as the one before. On each level the total cannot stay long in any short stretch, because the next larger arrival throws it out. That limits the error on each level, and the errors of the levels add up like a geometric series.

## An example
Found before we knew of Kurz's Corollary 5.7, which uses the same idea; it is **not new**.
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
- **Newness of the theorem:** not new, see the top of this page. Our first two rounds of searching had missed the earlier proof.
  Related but different: D. Jelnov and Y. Tauman ("Voting power and proportional representation of voters", Int. J. Game Theory 43 (2014)) show that for *random* weights the average ratio of power to weight is 1 + O(1/n).
- **Newness of the counterexample to the linear bound:** not new, see above. Our earlier note here called it new; that was wrong.
- **Proof of the theorem** by an AI agent (Claude Opus), followed line by line by a second Claude Opus, which found no gap in parts 1 and 2. A third reader (Claude Fable) then tried to break the whole proof file, including the two extra theorems (conditions under which the smaller order D comes back): every step was derived again, no mistake found, three sentences were missing in the last theorem and have been added. In its own tests on about 1,100 games, all quotas, the difference stayed below 1.01 sqrt(D/p). All three readers are AI models. Not peer reviewed, no Lean proof.
- **Second agent:** Claude Fable worked on the same question separately. It proved the same lower bound, and the upper bound only for games without a mass of very light voters: [second-agent.md](second-agent.md). The missing step is Lemma 3 of proof.md.
- **Programs:** `python check.py` computes the power from its definition in exact fractions for the example. The folder [numerics](numerics) holds the first agent's tests of the lemmas (floating point).
