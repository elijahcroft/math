# More contacts at home during restrictions: a computer-checked proof of a 2025 conjecture

**Result.** Conjecture 6.2 of L. Critcher's PhD thesis (University of Nottingham, 2025, Section 6.2) is true.
The proof is checked by the program Lean 4.

## What it says, in plain words
A population lives in households that all have the same size n (2 or more). A first epidemic runs while contacts outside the
home are restricted, just mildly enough that no second epidemic can start once life is back to normal. The share of people
infected by then is a "herd immunity level". There are two versions:
1. **h̃_D**: only the contacts outside the home are reduced; contacts at home stay as they were.
2. **ĥ_D**: people make up for it at home. The contacts lost outside are made at home instead, so that everybody's
   average number of contacts stays the same.

The conjecture: ĥ_D is always the larger number. If people shift their contacts into the home, more of them have to go through
the infection before the population is protected. The thesis proves it for households of 2 and shows pictures for n up to 5.

Example (households of 2, everyone infectious for one time unit, chance 1/2 of infecting the other member, global rate 2):
h̃_D = 5/8 = 62.5 %. This value is checked in Lean. ĥ_D is about 65.3 % (computed by `check_numbers.py`, not in Lean); that it exists
and is larger than 62.5 % is checked in Lean.

## What is proved
Statements in `Herd/Statement.lean` (definitions and statements only; read this file first), proofs collected in `Herd/Main.lean`:
- `conjecture_6_2`: if R_* > 1 and the local rate is positive, then h̃_D exists and is unique, ĥ_D exists, and ĥ_D > h̃_D.
  The inequality holds for every ĥ_D that fits the definition, so it does not matter whether there is only one.
- `core_theorem`: compare two first epidemics that infect the same share of people, with local rates gam1 < gam2, both at
  least the normal local rate. The second epidemic is stronger after the one with the larger local rate. (The conjecture needs only the
  case where gam1 is the normal rate.)

These are for an infectious period with finitely many possible values. `GeneralLaw.core` and `GeneralLaw.conjecture_6_2` prove the same
for every infectious period described by its averages (`GeneralLaw` in `Herd/Law.lean`); Lean also checks that every law with countably many values and
finite positive mean fits. The thesis takes the mean infectious period as the unit of time (E[T] = 1); here it can be any positive number.

Checks that the definitions are the right ones (`Herd/Checks.lean`): the probabilities add up to 1; the mean outbreak size does not depend on
who is infected first; the final sizes satisfy the known equations; a first epidemic has at most one size; the total number of contacts stays fixed.

## What is not covered
- That there is only one ĥ_D. The thesis remarks only that a suitable κ exists; the result holds for every ĥ_D that fits the definition.
- Continuous infectious periods, such as the exponential one: `GeneralLaw` covers them, because integrals have the listed properties, but that last
  link is standard mathematics and not checked in Lean.
- Local rate 0 or infinite (according to the thesis the two levels are then equal), households of different sizes (the thesis shows that the order can reverse), and h_D
  (an epidemic stopped half-way).
- That the formulas describe a large random population in the limit. That is earlier work; the theorem is about the thesis's formulas.

## The idea of the proof
Pick one person, Ann, who escaped the first epidemic. The second epidemic is measured by how many people at home could still pass an
infection to her, directly or through others: her "group", b people with Ann included.
Compare two first epidemics that infect the same share of people, the second with more contacts at home and fewer outside. For a group of size b,
let r(b) be the chance that the whole group escapes in the second case, divided by the same chance in the first case.
1. r(b) is the average of Y^b, where Y is larger when fewer people outside the group fall ill, for a shorter time.
2. A larger group leaves fewer people outside it, and they were infectious for a shorter time (otherwise they would have reached the group). So Y tends to grow
   with b. Together with (b + 1) Y^b <= b Y^(b+1) + 1 this gives: if r(b) >= 1 then r(b+1) >= 1.
3. So the change makes small groups rarer and large groups more frequent, while the total share of people who escape is the same. Hence the groups are larger
   on average, and the second epidemic is stronger.

This is shorter than the two proofs on paper, which it is based on: no derivatives, and for the conjecture itself no lemma about the
two contact networks together. That lemma is needed only for `core_theorem` with gam1 above the normal rate (`Herd/Infectors.lean`), and there polynomials
replace the volumes and the correlation inequality of the second proof on paper.

| File | Content |
|---|---|
| `Statement.lean` | definitions and statements |
| `Moments.lean`, `Graph.lean`, `Relabel.lean`, `Core.lean`, `Levels.lean`, `Bridge.lean`, `Triangular.lean` | the household model, h̃_D; taken from the earlier project `herd_lean` and shortened |
| `Explore.lean`, `Crossing.lean` | steps 1 and 2: the epidemic followed person by person, and the single crossing |
| `Law.lean` | infectious periods |
| `Compare.lean` | step 3: the core inequality when gam1 is the normal rate |
| `Infectors.lean` | the core inequality for larger gam1 |
| `Continuity.lean`, `Levels62.lean` | ĥ_D exists and is larger than h̃_D |
| `General.lean`, `Main.lean` | the theorems |
| `Checks.lean`, `Examples.lean`, `Audit.lean` | checks of the definitions, numbers, list of axioms |

## How to check it again
`check.ps1` checks one file at a time with Lean 4.37.1 and an already built Mathlib v4.37.1 (path in the script), with a memory cap of 3 GB (it needs about 1.1 GB), then runs
`leanchecker` on every file. The saved output is `check_output.txt`. No `sorry`, no `native_decide`, no extra axioms.
`check_numbers.py` recomputes the examples from the definitions by listing all contact patterns, without Lean, and compares both levels for n = 2 and 3.
