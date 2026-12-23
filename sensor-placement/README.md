# Where to put 9 sensors: a 2011 conjecture that fails

**Source.** W. Malik, N. C. Martins and A. Swami, "Optimal Sensor Placement for Intruder Detection", arXiv:1109.5466 (2011), Conjecture 5.1.

**Setting.** An intruder is at one of N places, each equally likely. You have M sensors and may put several at the same place. A sensor at the intruder's place raises an alarm with probability PD, any other
sensor with probability PF, all independently. You then name the most likely place. A placement is written as a list such as (3,2,1): three sensors at one place, two at another, one at a third.

One placement is *more concentrated* than another if its largest groups add up to at least as much, for the first 1, 2, 3, ... groups (majorization). Some pairs cannot be compared.

**Conjecture.** For every M and N the best placements for the different values of PD and PF can be chosen so that any two of them can be compared.

**Counterexample: M = N = 9.**

| PD | PF | Only best placement | Chance to be right |
|---|---|---|---|
| 1/3 | 1/5 | (3,2,1,1,1,1) | 85473353/474609375, about 0.18009 |
| 79/80 | 5/16 | (2,2,2,2,1) | 3844850713127/7730941132800, about 0.49733 |

The largest groups add up to 3, 5, 6, 7 in the first and 2, 4, 6, 8 in the second. The first is ahead at the start and behind at the end, so the two cannot be compared. Each is strictly better than all other 29
placements at its values, so every choice of best placements contains both.

**Checks.** `check.py` and `check_brute_force.py` (run it as `check_brute_force.py 9 9 1/3 1/5`) are separate programs with exact fractions. The first uses the distribution of the best score, the second goes through all 512 alarm patterns.

**Status.** Found by an AI agent (Claude Fable) and recomputed by a second model (Claude Opus). No earlier report found by 23 December 2026 (web search,
pages citing the paper, public collections by keyword; no journal version or later paper found). A small result: the paper has few citations. Number searches
(floating point) found no failure for M up to 8. Not peer reviewed.
