# Searching boxes with booby traps: the best strategy can need uneven odds

**Game.** There are n boxes with rewards. A hider puts traps in k of them. A searcher opens a set of boxes and gets the sum of the rewards, or nothing if one of the boxes has a trap.

**Conjecture 15** (T. Lidbetter, K. Y. Lin, "A search game on a hypergraph with booby traps", Theoretical Computer Science 821 (2020), arXiv:1903.12231). The searcher has an optimal strategy of this form: choose a family of sets, and open each of them with a probability inversely proportional to its total reward.

**Counterexample.** 5 boxes with rewards 2, 1, 1, 1, 1 and 2 traps. Any set may be opened.

*Proof.*
1. The searcher can guarantee 3/4: open the box with reward 2 alone with probability 1/4, and each of the 6 pairs of small boxes with probability 1/8. If the traps are in the big box and a small one, 3 pairs are safe: 3 * 1/8 * 2 = 3/4. If they are in two small boxes, the big box and one pair are safe:
   1/4 * 2 + 1/8 * 2 = 3/4.
2. The hider can hold the searcher to 3/4: trap each pair of small boxes with probability 1/16 and each pair (big, small) with probability 5/32. Opening the big box alone gives 6/16 * 2 = 3/4, a pair of small boxes gives (1/16 + 2 * 5/32) * 2 = 3/4. All other sets give less: big + 1 small 9/16, big + 2 small 1/4,
   1 small 21/32, 3 small 15/32, the rest 0. So the value is 3/4.
3. Every optimal searcher strategy uses only sets that earn 3/4 against this hider: the big box and the 6 small pairs. All 7 have total reward 2. So a strategy of the conjectured form opens t of them with equal probability 1/t, and it guarantees 2m/t, where m is the smallest number of safe sets.
   From 2m/t = 3/4 it follows that 8m = 3t, so t is a multiple of 8. But t <= 7. QED

The best strategy of the conjectured form guarantees 9/13 (all ten pairs), according to the agent's full enumeration.
Five boxes is the smallest case for 2 traps when every set may be opened: the authors prove the conjecture for 4 boxes and 2 traps.

## Status
- **Newness:** no proof, disproof or correction found by 23 December 2026 (web, arXiv, five citing papers, two of them searched in full text and three seen only as titles). The authors' 2024 follow-up "A Booby Trap Game" (arXiv:2412.01688) does not return to it. A small result: the conjecture is about the form of the solution.
- **Checked:** by hand and with `python check.py` (exact fractions). Found by an AI agent (Claude Fable), checked by a second model (Claude Opus). Not peer reviewed.
