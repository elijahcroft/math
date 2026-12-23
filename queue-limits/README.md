# How long should a queue be allowed to get? Two conjectures from 1976

**In plain words.** Customers arrive one after the other, see the queue, and decide whether to join. Service times are random (exponential), the gaps between arrivals can follow any law. Everybody values the service equally and pays the same for each minute of waiting. So all that matters is a limit: join if fewer than n are there.

**Source.** A. Simonovits, "Self- and social optimization in queues", Studia Scientiarum Mathematicarum Hungarica 11 (1976), 131-138 ([scan of the volume](http://real-j.mtak.hu/5461/)), pages 136 and 137.

| Conjecture | Answer |
|---|---|
| **I.** A toll collector wants to earn as much as possible. If the customers act as one organised group, the queue limit that results is never larger than if everybody decides alone. | **True**, for any gaps between arrivals and any number of servers |
| **II.** The limit that is best for all customers together never rises when customers come more often. | **False**, already with one server |

**The counterexample for II.** Service takes 1 unit of time on average and is worth 31/10. Nine of ten gaps are very short, one of ten is a hundred times as long. More customers, and yet a longer queue is best:

| average long gap | gain per arrival with limit 1 | with limit 2 | best limit |
|---|---|---|---|
| 25 (few customers) | 7539/13000 = 0.5799 | 435521/758100 = 0.5745 | **1** |
| 4 (6.25 times as many) | 3129/13000 = 0.2407 | 4205099/16067100 = 0.2617 | **2** |

In a second example, 62.5 times as many customers raise the best limit from 1 to 5. The reason: customers come in bursts of about ten. In the slow pattern a burst lasts longer than two services, so the server is kept busy by newcomers anyway, and whoever takes the second place mostly waits. In the fast pattern the burst is over almost at once; everybody else is lost, and the second customer is served in the quiet time that follows. With steady random (Poisson) arrivals the conjecture is true.

**The proof of I** (half a page, [proofs.md](proofs.md)): a "polite" customer, who lets everybody else go first, measures the cost of one more place. This cost grows by more than 1/c with each place, c the number of servers, while the waiting time that a selfish customer looks at grows by exactly 1/c. Everything else is bookkeeping. Waiting costs must be proportional to time.

**Checks.**
- A second reader went through the proof line by line and found no error.
- `check.py`: that reader's own exact program. It gives the same fractions and best limits in both examples; in 424 random games with 1 to 3 servers the step "more than 1/c" and the conclusion always hold (3 times the organised limit is strictly smaller). The rest of the file concerns [buying-priority](../buying-priority).
- `programs`: the finder's, two for each statement.

Found by Claude Opus 5.6, checked by another Claude Opus 5.6.

**Newness (23 December 2026).** No earlier answer found in the register of deposited papers, in six web searches or in two public lists of solved conjectures. Hassin and Haviv's book (2003) mentions the paper. A thesis by R. Snitkovsky with a general treatment of such limits (chapters 2 and 3, based on Hassin and Snitkovsky, Operations Research 2020) was searched: it generalises another inequality of the 1976 paper and does not mention these two conjectures. **Not read:** C.-L. Wang, "On socially optimal queue length" (Management Science 2016), and Stidham (1978). Not peer reviewed.
