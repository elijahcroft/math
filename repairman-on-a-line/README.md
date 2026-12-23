# The repairman should never drive past a customer

**In plain words.** Customers live along one long street, on both sides of the workshop. Every morning each customer needs a visit with a certain chance, independently of the others. The order of visits is fixed once and for all; on each day the customers who need nothing are simply left out. The aim is that customers wait as little as possible in total. Can it ever be right to drive past a customer and serve them later?

**Source.** M. van Ee and R. Sitters, "The A Priori Traveling Repairman Problem", Algorithmica 80 (2018) ([open copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC6445530/)): "in the independent model skipping is never optimal. If this is true, then dynamic programming may be used to solve this problem." They note that skipping *can* be right when the customers' needs are linked to each other.

**Result: the conjecture is true**, for any number of customers and any chances. If an order drives past somebody, there is always a strictly better one, and the proof names a short list in which it can be found: serve the skipped customer x just before the customer b who was preferred, or serve the first few customers of the other side just before b.

**The proof** ([proof.md](proof.md), about two pages) takes a weighted mean of these changes, cuts the street at every point, and shows that on every cut the mean change is at most 0, and below 0 between x and b. The weights are built from 1/κ, where κ is the expected number of calls on b's side before a given customer of the other side.

**What it does not give.** A fast exact method does not follow at once. The obvious dynamic program, which remembers only how many customers on each side are done, is wrong: with customers at -1, -2, -5, 2 and chances 1/10, 1/2, 9/10, 1/10 it returns 801/125 instead of the best value 32/5. The proof file has an exact method without a good bound on its running time, and an approximation scheme with a proof. Whether the exact problem can be solved in polynomial time stays open here.

**The unit weights matter.** If whole groups at one point are always active together, skipping can be right: groups of 100, 20 and 1 at 10, -10, 9 with chances 1/5, 1, 1 cost 513 with a skip and at least 777 without.

## Checks
- **Checked by computer in full** ([lean](lean), Lean 4 with Mathlib): for any number of customers at any places and all chances in (0,1], an order with a skip is never optimal, and an optimal order exists. The cost is defined there directly as the mean over all sets of customers who need a visit. Also checked: the values 32/5 and 801/125 of the example. A second AI model read the statements and repeated the whole check from a clean copy. Lean uses a somewhat different argument for the main step, so it confirms the theorem and not every line of the paper proof; the approximation scheme is not in Lean.
- A second reader followed the proof line by line and found no error.
- `check_inequality.py`: that reader's own program. It computes all costs from the definition, in exact fractions, and tests the key inequality in 186,757 orders with up to 6 customers: it always holds, with equality in 73,951.
- `check_orders.py`: all orders for 29,453 random streets with 4 or 5 customers; the best order never skips.
- `programs`: the finder's. Among them is a search through all orders for 3 to 7 customers that uses nothing from the proof (18 million random draws, many repeated for 3 customers).
- [second-agent.md](second-agent.md): a second AI agent worked on the question without seeing this proof. It proved the case of at most one customer on one side by another method, searched up to 9 customers without a counterexample, and could not settle the rest. Afterwards it went through the full proof as a hostile referee, with its own programs, and found no error; three brief places are filled in ([referee.md](referee.md)).

Found by Claude Opus 5.6, checked by another Claude Opus 5.6 and refereed by Claude Fable.

**Newness (23 December 2026).** No proof or counterexample found: 18 queries to the register of deposited papers, several web searches, two public lists of solved conjectures. The papers that cite the source were not gone through one by one. Not peer reviewed.
