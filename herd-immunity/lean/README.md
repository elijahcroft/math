# Herd immunity in households: a computer-checked proof of a 2023 conjecture

**Result.** Conjecture 4.12 of F. Ball, L. Critcher, P. Neal and D. Sirl, "The impact of household structure on
disease-induced herd immunity", J. Math. Biol. 87 (2023) 83, is true. The proof is checked by the program Lean 4.

## What it says, in plain words
A population lives in households that all have the same size n (2 or more). There are two ways to reach herd immunity:
1. **Vaccination.** Immunise people chosen at random. The share needed is called h_C.
2. **An epidemic.** Let a first epidemic run under restrictions on contacts outside the home, just mild enough that
   no second epidemic can start once the restrictions end. The share infected by then is called h̃_D.

The conjecture: h̃_D is always the larger number. Infection leaves the immune people bunched together in the same households,
so it protects less well than random vaccination of the same number of people. The authors proved it for n = 2 and 3.

Example (checked in `Herd/Examples.lean`): households of 2, everyone infectious for one time unit, chance 1/2 of infecting the
other member, R_* = 3. Then h_C = 2 - √2 = 58.6 % and h̃_D = 5/8 = 62.5 %.

## What is proved
Statements in `Herd/Statement.lean` (definitions and statements only; read this file first), proofs in `Herd/Main.lean`:
- `core_theorem`: for n >= 2, local rate > 0 and any escape probability strictly between 0 and 1,
  sum over v of (1 - v/n) (P^D_v - P^U_v) μ_(n-v) > 0.
- `conjecture_4_12`: if R_* > 1 and the local rate is positive, then h_C exists and is unique, h̃_D exists and is unique, and h̃_D > h_C.
- `kappa_theorem`: the recipe that defines h̃_D works as the paper describes: every reduced global rate above the critical one gives exactly one
  epidemic size, and there is one smallest rate factor κ̂, between 1/R_* and 1, that prevents a second epidemic.

These three are for an infectious period with finitely many possible values. `Herd/General.lean` proves the same for every infectious
period described by its averages (`GeneralLaw`), and checks in Lean that every law with countably many values and finite positive mean fits.

Checks that the definitions are the right ones (`Herd/Checks.lean`): the probabilities add up to 1; the mean outbreak size does not depend on who
is infected first; P^D satisfies the paper's equation (2.5) and μ_n its formula (2.2).

## What is not covered
- Continuous infectious periods, such as the exponential one: `GeneralLaw` covers them, because integrals have the listed properties, but that last
  link is standard mathematics and not checked in Lean (the part of the library with integrals was not available here).
- Infinite mean infectious period, local rate 0 (the two levels are then equal), infinite local rate (the paper's Theorem 4.1).
- Different household sizes (there the order can reverse), and h_D itself (epidemic stopped half-way); the conjecture is not about these.
- That the formulas describe a large random population in the limit. That is earlier work, cited in the paper; the theorem is about the paper's formulas.

## The idea of the proof
For one person, Ann, look at everyone in the household who could have passed the infection to her, directly or through others.
After an epidemic that Ann escaped, all of them escaped too. After random vaccination each is removed by chance. The probabilities of the possible sets
are compared in the two situations: the ratio depends only on the size of the set and crosses the value 1 only once,
from below to above. So the sets are larger after an epidemic, and a second epidemic has more room. The Lean proof follows the second of two written proofs;
existence and uniqueness of h̃_D follow the first.

| File | Content |
|---|---|
| `Statement.lean` | definitions and statements |
| `Analysis.lean` | the elementary inequality behind the single crossing |
| `Moments.lean` | averages over the infectious period, independence |
| `Graph.lean` | chains of contacts, possible infectors |
| `Relabel.lean` | a part of a household behaves like a smaller household |
| `Core.lean` | both sides as sums over possible infectors, and their comparison |
| `Levels.lean`, `Bridge.lean` | existence, uniqueness and order of the two levels |
| `General.lean`, `Main.lean` | the theorems |
| `Checks.lean`, `Examples.lean`, `Audit.lean` | checks of the definitions, numbers, list of axioms |

## How to check it again
`check.ps1` checks one file at a time with Lean 4.37.1 and an already built Mathlib v4.37.1 (path in the script), with a memory cap of 3 GB (it needs about 1 GB), then runs
`leanchecker` on every file. The saved output is `check_output.txt`. No `sorry`, no `native_decide`, no extra axioms.
`check_numbers.py` recomputes the example and small cases from the definitions by listing all contact patterns, without Lean.
