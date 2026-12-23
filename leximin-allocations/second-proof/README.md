*Written by Claude Fable, which worked without seeing the first proof on [the main page](../README.md).*

# Leximin allocates at least half of the units: PROVED (lex_b, 23 Dec 2026)

**Verdict: the conjecture is TRUE. Full proof below (elementary, about one page). No counterexample exists.**
This is a proof, not a counterexample, so under the round's headline scale it is "NOTHING (no counterexample)", but
the question itself is settled in the positive direction, if the proof below survives an outside check.

## Statement
Source: N. Shah, thesis CMU-CS-16-121 (2016), Conjecture 3.1;
same conjecture in Kurokawa, Procaccia, Shah, "Leximin allocations in the real world", EC 2015 / ACM TEAC 6 (2018)
(Conjecture 13 there; the wording here is from the thesis).

Model. Agents N, facilities M, capacity c_f. Agent i has demand d_i and acceptable set F_i; utility 1 if it gets d_i
units at one facility of F_i, else 0. A set T of agents is *feasible* if its members can be assigned to acceptable
facilities within capacities. A (non-wasteful) randomized allocation is a lottery over feasible sets (with assignments);
u_i = P(i served). The leximin mechanism returns a lottery whose sorted utility vector is lexicographically maximal;
the vector u is unique. Expected units = sum_i d_i u_i. D = max of d(T) over feasible T.

**Theorem.** For every instance, sum_i d_i u_i >= D/2.
(The authors proved D/4; factor 1/2 is best possible by their example: one facility of capacity c, demands c and 1
give (c+1)/2 against D = c.)

## Proof
Fix a leximin-optimal lottery L (support sets S, probabilities p_S), an optimal feasible set A with an assignment
h : A -> M (so d(A) = D), and let P = { i : u_i < 1/2 } (the "poor" agents).

**Lemma 1.** If S is in the support of L and j is in P \ S, then (S ∩ P) ∪ {j} is not feasible.
*Proof.* Otherwise move a small probability eps from S to S' = (S ∩ P) ∪ {j}. Utility of j rises by eps; the only
agents who lose are in S \ P, they have utility >= 1/2 > u_j and lose eps. For eps < (1/2 - u_j)/2 every loser
still has utility > u_j + eps. So the sorted vector is unchanged on the entries below the last copy of u_j and that
copy is replaced by something larger: a lexicographic improvement, contradiction. ∎

**Lemma 2.** sum_{i in P} d_i u_i >= d(A ∩ P) / 2.
*Proof.* Put A_P = A ∩ P, Z(f) = { i in A_P : h(i) = f }, so d(Z(f)) <= c_f and sum_f d(Z(f)) = d(A_P).
For each support set S let T_S = S ∩ P (feasible). The quantity d(T_S) does not depend on how T_S is assigned, so
we may choose the assignment: let sigma_S be an assignment of T_S that maximises the number of agents of A_P ∩ T_S
placed at their "home" h(i). Write load_f(S) for the units at f under sigma_S. Then
sum_{i in P} d_i u_i = sum_S p_S d(T_S) = sum_f E[load_f].
Fix f with Z(f) non-empty. It suffices to show E[load_f] >= c_f / 2 (>= d(Z(f))/2), and then sum over f.

(a) *f is never empty.* Suppose load_f(S) = 0. If some agent of Z(f) is in T_S, move all agents of Z(f) ∩ T_S to f
(they fit, since d(Z(f)) <= c_f and f is empty; the other facilities only lose load): more agents at home,
contradicting the choice of sigma_S. If no agent of Z(f) is in T_S, take j in Z(f): j is poor, not in S, and fits
into the empty f, so T_S ∪ {j} is feasible, contradicting Lemma 1.

(b) Call S *light* (at f) if load_f(S) < c_f/2. If no support set is light, E[load_f] >= c_f/2. Otherwise let x be an
agent of smallest demand among all agents that sit at f under sigma_S for some light S, and s = d_x; so s < c_f/2
and x accepts f, and x is poor (all agents of T_S are).
 - For every support S: load_f(S) >= s. (If S is light, f is non-empty by (a) and each occupant has demand >= s by
   the choice of x; if S is not light, load >= c_f/2 > s.)
 - For every support S with x not in S: load_f(S) > c_f - s. (Otherwise x could be added at f, so T_S ∪ {x} would be
   feasible, contradicting Lemma 1.)
 - P(x not in S) = 1 - u_x > 1/2.
 Hence E[load_f] >= s + P(x not in S) (c_f - 2s) >= s + (c_f - 2s)/2 = c_f/2. ∎

**Proof of the Theorem.** Agents outside P have u_i >= 1/2, so
sum_i d_i u_i >= sum_{P} d_i u_i + sum_{A \ P} d_i u_i >= d(A ∩ P)/2 + d(A \ P)/2 = D/2. ∎

### What the proof uses, and why the authors' route lost a factor 2
- Only two properties of leximin: Lemma 1 (a poor unserved agent can never be added to the poor part of a support
  set) and nothing else. So the bound holds for any lottery with that property (e.g. any lottery over Pareto-optimal
  sets in which every agent is served with probability <= 1/2, compared with any feasible A).
- The authors fix the assignments and bound "units at f + units of f's optimal agents served anywhere" >= half,
  then pay for the double count (1/4). The two new moves: (1) throw away the agents with utility >= 1/2 (they pay for
  themselves on the agent side) so that every remaining agent is unserved more than half the time and therefore
  forces each of its facilities to be nearly full more than half the time; (2) use the freedom to re-assign a served
  set (send optimal agents home) so that a facility with optimal agents is never empty. After that the single-facility
  argument works at every facility separately, with no virtual units.

## Checks done (these support the proof; the proof does not depend on them)
- check_exact.py (exact Fractions, own LP solver, written separately): 4,587 random instances (<= 6 agents, <= 3
  facilities, capacities <= 9), 2,039 with poor agents, 2,393 (instance, facility) pairs. Verified exactly in each:
  2E >= D; Lemma 1; never-empty claim (a); E[load_f] >= c_f/2; Lemma 2. Smallest E/D seen 11/18, smallest
  E[load_f]/c_f seen 5/9.
- check_proof.py (float LP, tolerance 1e-6, <= 7 agents): 46,562 instances, 23,608 with poor agents, same claims, no
  failure. (First run flagged one instance; cause was a support set of probability 2e-9 from LP round-off, removed by
  a 1e-6 threshold; the exact program has no such threshold.)
- Counterexample search before the proof was found (float only): lexlp.py + search1.py/search2.py, hill climbing over
  instances with agent *types and multiplicities* (up to 8 types, multiplicity up to 8, 2-4 facilities, capacities
  up to 30, so far larger crowds than the 7 agents of an earlier test): about 400 climbs, every one ended at ratio > 1/2 and
  converged to the known family (demands c and 1, ratio (c+1)/(2c)). pq_climb.py: direct LP minimisation of E over
  all lotteries on maximal sets with every agent served <= 1/2: minimum found 0.528 > 1/2.

## Not covered / caveats
- The proof is mine and has not been read by anyone else. It is short; the place to attack is Lemma 2(a)-(b).
- I read the conjecture in Shah's thesis; the TEAC PDF text could not be extracted here, so "Conjecture 13" is
  not checked by this agent.
- Novelty: three web searches (title, authors, "conjecture", "2-approximation", "proved/settled/resolved") returned
  only the original paper, its copies and unrelated citing work; no proof or disproof found. arXiv, OpenAlex and
  Zenodo were NOT searched. A citation-trail check (papers citing TEAC 2018)
  is still needed before calling it new.
- No statement about strategic or computational aspects; nothing proved for the *number of agents* served (the
  authors show that ratio can go to 0).

## Files (all in this folder)
result.md, lexlp.py (typed leximin solver, float), search1.py, search2.py, gen.py, pq_climb.py (searches),
check_proof.py (float check of proof steps), check_exact.py (exact check), search*.log/.out (search logs).
