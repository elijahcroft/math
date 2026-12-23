# Fair lotteries use at least half of the units that could be used: a computer-checked proof

**Result.** Conjecture 13 of D. Kurokawa, A. D. Procaccia and N. Shah, "Leximin allocations in the real world"
(ACM Transactions on Economics and Computation 6, 2018, Article 11), is true. The authors proved it with "a quarter" in place of
"half". The proof here is checked by the program Lean 4, in a slightly stronger form.

## What it says, in plain words
Schools (the *agents*) ask for classrooms in public buildings (the *facilities*). Each school needs a certain number of rooms,
all in one building, and names the buildings it would accept. Each building has a limited number of rooms. Usually not everybody
can be served, so one draws lots: a *lottery* gives a probability to each possible allocation.

The *leximin* lottery is the fairest one in this sense: make the smallest chance of being served as large as possible; then,
without giving that up, the second smallest chance; then the third smallest; and so on.

Fairness has a price. Some draws may leave many rooms empty. The question is how many rooms are used on average, compared with the
largest number D that could be used if one did not care about fairness. The conjecture says: at least D/2. Proved here: at
least (D + 1)/2.

Example (Example 1 in the paper, checked in Lean): one building with 4 rooms, two schools that need 3 and 2 rooms. They cannot both be served, so
the fair lottery tosses a coin. On average 2.5 rooms are used; the maximum is 3; the theorem promises at least 2.

## What is proved
All definitions and statements are in `Leximin/Statement.lean`; read this file first. The proofs are collected in `Leximin/Main.lean`.

| Name | Statement |
|---|---|
| `conjecture_13` | Every leximin-optimal lottery uses on average at least half of the largest possible number of units. |
| `half_plus_bound` | The stronger form: for every allocation with D >= 1 units, the average is at least (D + 1)/2. |
| `leximin_exists` | A leximin-optimal lottery always exists. So the two theorems above are not empty. |
| `leximin_unique` | All leximin-optimal lotteries give every agent the same chance (Theorem 8 of the paper) and use the same average number of units. |
| `half_plus_sharp` | (D + 1)/2 cannot be improved for any odd D: some instances come as close to it as one likes. |
| `factor_sharp` | "Half" cannot be replaced by any larger share. (The authors knew this.) |

What the definitions say: demands are positive whole numbers, capacities are whole numbers; an allocation puts each agent at a facility it
accepts or nowhere, and no facility is overfull; a lottery is a list of probabilities (real numbers, at least 0, sum 1) for the allocations;
the chances of the agents are sorted from small to large, and leximin-optimal means that no lottery has a sorted list that comes later in
dictionary order.

The paper assumes that every agent accepts some facility that is large enough for it. The proof does not need this, so it is not assumed.

`Leximin/Examples.lean` checks the definitions: the sorted list is the right one, the order is the dictionary order of the library, and in
Example 2 of the paper (two facilities, four agents) the leximin chances are 3/4, 3/4, 1/2, 1/2, as the paper says; a lottery with these chances is
written down and proved to be leximin-optimal.

## What is not covered
- Demands that are not whole numbers. (The written proof gives "more than D/2" for them; not checked in Lean.)
- Lotteries that sometimes put an agent at a facility it does not accept. The paper excludes them "without loss of generality", and the
  definition here excludes them from the start.
- How to compute the leximin lottery, and the other results of the paper.
- Whether the result is new. That is a matter of searching the literature, not of Lean.

## The idea of the proof
1. **Exchange.** Suppose a draw B of the leximin lottery leaves out agent i. Then no allocation can serve i together with all agents of B whose chance is
   at most that of i. Otherwise one could move a little probability from B to that allocation: i gains, nobody with a small chance
   loses, and the lottery would be fairer. This is all we need to know about leximin.
2. Agents with a chance above 1/2 pay for themselves: on average each uses more than half of its demand. So look only at the *low* agents, those with
   a chance of at most 1/2.
3. Take the allocation A with D units and call the place of an agent in A its home. In every draw, move the low agents that are served so that as many
   as possible are at home. Then every low agent that is not at home, served elsewhere or not at all, finds no room at home.
4. Look at one facility with c units, and let x be the smallest number of units that low agents use there in any draw. If some draw uses less than
   the low agents need who have their home there, then some low agent sits there who needs at most x units. In at least half of the draws it is missing,
   and then more than c - x units are used. The average of x and c + 1 - x is (c + 1)/2.
5. Add up over the facilities. If A serves no low agent at all, a short separate argument gives the extra 1/2.

The Lean proof follows the written proof step by step (its Step 1 is point 1, Steps 2 and 3 are points 3 and 4, Step 4 is points 2 and 5). No gap was found in it.
Existence and uniqueness are not part of the written proof and were added here.

| File | Content |
|---|---|
| `Statement.lean` | definitions and statements |
| `Sorting.lean` | sorted lists described by counting; raising one agent makes the list larger |
| `Exchange.lean` | point 1 |
| `Half.lean` | points 2 to 5 |
| `Existence.lean` | leximin-optimal lotteries exist and agree in all chances |
| `Sharp.lean` | instances in which only one agent can be served at a time; the instances that show sharpness |
| `Main.lean` | the theorems |
| `Examples.lean`, `Audit.lean` | checks of the definitions, two examples of the paper, list of axioms |

## How to check it again

    powershell -ExecutionPolicy Bypass -File check.ps1

This compiles one file at a time with Lean 4.37.1 and an already built Mathlib v4.37.1 (path in the script), looks for forbidden shortcuts, lists the
axioms, and then runs `leanchecker` on every file. The saved output is `check_output.txt`. No `sorry`, no `native_decide`, no extra axioms. It needs about 1 GB of memory.
