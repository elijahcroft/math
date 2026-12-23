# Clients who walk towards the repairman

**In plain words.** A repairman drives along a street and the customers walk to meet him. They walk faster than he drives. The total waiting time should be as small as possible. Is it ever useful for him to stand still and wait for somebody? J. Golak, F. Sörensen and M. Fliedner ([arXiv:2506.04127](https://arxiv.org/abs/2506.04127), June 2025, p. 15) conjecture that he need never wait when there are no deadlines.

**Result.**
- **If the service itself takes no time, they are right**, for every walking speed of at least his own, also when some customers count more than others.
- **If service takes time, it is false for every walking speed above his own.** Example with speed 4: customers at 1 and at -1 who need no service time, and one at 0 who needs time 1. If he waits at 0, the total is 7/4. Without waiting the best is 44/25.

**What it is good for.** Modest: it shows for which cases the authors' method can be extended. It is not a fast algorithm.

## Checks
- A second reader went through the proofs line by line and found no error.
- `check.py`, the reader's own program (exact linear programmes): 3,015 random cases with up to 4 customers and no service time, waiting never strictly better.
- `programs`: the finder's, including the example by a search over all orders.

Found by Claude Opus 5.6, checked by another Claude Opus 5.6. Proofs: [proofs.md](proofs.md).

**Newness (23 December 2026).** Nothing beyond the source found in the register of deposited papers and in web searches. Not peer reviewed.
