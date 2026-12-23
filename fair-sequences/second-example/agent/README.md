# Fair timetables with no cap on the length: the order of copies can still be forced the wrong way

Verdict: **DISPROVED** (the statement "some best circular timetable has m_1 >= ... >= m_n" fails even when the
length may be anything). Proof = a short hand argument plus a finite computation done by two separately written
programs, a checkable certificate, and a third, older enumeration program that agrees on the lengths it can reach.

## In plain words
Eleven tasks share a round-robin timetable; task i must never wait more than d_i slots between two turns.
For the limits below such timetables exist, but in every one of them, of any length, the task that is allowed to wait
20 slots gets more turns than each of the three tasks that are allowed to wait only 18. Read as a weighted problem
(weight 5040/d_i), this means every best timetable gives a less important task more turns than a more important one.

## The example
Limits d = (4, 6, 6, 12, 18, 18, 18, 20, 24, 28, 48), symbols 1..11.   sum 1/d_i = 0.9815.

Weights c_i = 5040/d_i = (1260, 840, 840, 420, 280, 280, 280, 252, 210, 180, 105), non-increasing.

One timetable (circular, length 144):

2 1 3 4 5 1 2 8 3 1 6 10 2 1 3 4 7 1 2 9 3 1 5 8 2 1 3 4 6 1 2 10 3 1 7 8 2 1 3 4 5 1 2 9 3 1 6 11
2 1 3 4 7 1 2 8 3 1 5 10 2 1 3 4 6 1 2 9 3 1 7 8 2 1 3 4 5 1 2 10 3 1 6 8 2 1 3 4 7 1 2 9 3 1 5 11
2 1 3 4 6 1 2 8 3 1 7 10 2 1 3 4 5 1 2 9 3 1 6 8 2 1 3 4 7 1 2 10 3 1 5 8 2 1 3 4 6 1 2 9 3 1 7 11

Copies m = (36, 24, 24, 12, 8, 8, 8, **9**, 6, 6, 3). Largest gaps D = d exactly. Value max c_i D_i = 5040.
Symbol 8 (limit 20, weight 252) has 9 copies; symbols 5, 6, 7 (limit 18, weight 280) have 8 each.
Its gaps are 16, 12, 20 repeated: average 16, below 18, but the gap of 20 is why an 18-symbol cannot take its place.

## What is proved
**Theorem.** Let W be any circular word, of any length T, in which every symbol i occurs and all circular gaps of
symbol i are at most d_i. Then
   3 m_8 - (m_5 + m_6 + m_7) >= T/48 > 0,
so m_8 > min(m_5, m_6, m_7): no such word has m_5, m_6, m_7 >= m_8, whichever way the three symbols of limit 18 are named.
In fact T is a multiple of 144 and m = (T/144)(36, 24, 24, 12, 8, 8, 8, 9, 6, 6, 3).

**Corollary (weighted fair sequences, minimise max c_i D_i).** For the weights c above, and any cap Tmax >= 144 or no
cap at all, the best value is 5040 and every best sequence has m_8 > m_5 = m_6 = m_7. So Conjecture 1 of
Pessoa, Aloise, Cabral (as quoted in (working folder): "for c_i >= c_{i+1} there is an optimal solution with
m_i >= m_{i+1}") fails for every Tmax >= 144, not only in a window of caps.

### Proof
1. (By hand) In a circular word of length T, m_i D_i >= T, so sum 1/D_i <= 1.
2. (By hand) Value below 5040 would need D_i <= d_i - 1 for all i, and
   sum 1/(d_i - 1) = 598946417/518507055 = 1.155 > 1. So the best value is 5040 (the word above reaches it) and the best
   words are exactly the circular words with D_i <= d_i. (`verify_witness.py` redoes this with fractions.)
3. (By hand) State = for every symbol, time since its last copy (less than d_i). A move plays one symbol; it is allowed if
   no other symbol is at d_i - 1. A circular word with D_i <= d_i, repeated for ever and read from any place, is an
   infinite walk from the state "all zero" (which only allows more than a real start does), and from step 48 on the
   state is fixed by the last 48 letters, so the walk has period T: it runs round a closed walk of length T.
   Symbols of the same limit are not told apart (their ages are kept sorted); a closed walk stays a closed walk and the
   number of copies per limit does not change.
4. (By hand) A state can be thrown away if for some L the symbols need more than L plays in the next L steps
   (symbol k with r_k steps left needs a play by r_k, r_k + d_k, ...). Such a state has no infinite continuation, so no
   infinite walk visits it.
5. (Computation, both programs) From "all zero", with rule 4 for L <= 196: 1 574 979 states, 2 063 482 moves.
6. (Certificate, checked by the second program) There is an integer phi on these states with
   phi(v) <= phi(u) + 48 w(u->v) - 1 on every one of the 2 063 482 moves, where w = +3 if the move plays the symbol of
   limit 20, -1 if it plays a symbol of limit 18, 0 otherwise. Adding up round a closed walk of length T:
   0 <= 48 (3 m_8 - m_5 - m_6 - m_7) - T. This is the Theorem.
7. (Computation, both programs; not needed for the Theorem) After deleting states with no infinite continuation
   (288 511 remain) and then states on no closed walk, exactly 288 states remain: six disjoint cycles of length 48, each
   with copies per limit 4:12, 6:16, 12:4, 18:8, 20:3, 24:2, 28:2, 48:1. So 48 | T, m_8 = T/16 and
   m_5 + m_6 + m_7 = T/6; as each of these three has all gaps <= 18, all their gaps are exactly 18, so 18 | T and 144 | T.

## Programs (all integer arithmetic; no floating-point decisions)
- `progA.js` (node; uses `lib.js`, `lib3.js`): builds the graph, removes dead states, finds strongly connected parts
  (Tarjan), writes the six timetables and the potential (queue Bellman-Ford with weights 48w - 1).
  Run: `node --max-old-space-size=900 progA.js 4,6,6,12,18,18,18,20,24,28,48 18 20 48 cert`  (5 s). Output `progA_out.txt`.
  Certificate: `cert_keys.f64` (state numbers), `cert_phi.i32` (phi), `cert_words.json` (the six timetables).
- `progB.py` (Python + numpy, written separately: states kept as time left instead of age, breadth-first by layers,
  no Tarjan and no shortest paths: it only trims states with no move out, then with no move in, checks that what is left
  has one move in and one out per state, walks the cycles and counts; and it checks the certificate on every move).
  Run: `python progB.py 4,6,6,12,18,18,18,20,24,28,48 18 20 48 cert`  (75 s). Output `progB_out.txt`:
  same 1 574 979 states and 2 063 482 moves, "CERTIFICATE ACCEPTED", 288 511 alive, six cycles of length 48, 3*[20] - [18] = 1 on each.
- `verify_witness.py`: checks the six timetables from the definition (gaps, copies, value 5040, density of d - 1). Output `witness_out.txt`.
- `crosscheck.js`: the reduced graph of `lib3.js` (equal limits merged, rule 4) against the plain graph of `lib.js`
  (nothing merged, nothing thrown away early) on 400 random small limit vectors: 321 feasible, 511 forced pairs seen, 0 disagreements.
- Third check, of a different kind: `check2_from_capped_round.js` is the enumeration program of the earlier capped round
  (copied unchanged from (working folder), not written by me). It lists all circular words of one fixed length and uses
  no state graph. Results `enum_*.txt`: no word of value <= 5040 for any length below 144 (only 72, 108, 120, 138, 140,
  143 pass the counting test; all give 0), exactly 72 words at length 144, all with copies
  (36,24,24,12,8,8,8,9,6,6,3), and none at 156 or 160. I predicted the 72 beforehand from the six cycles
  (rotations with symbol 1 first, equal limits not told apart).

## Why it works (explanation, not part of the proof)
In all six timetables: symbol 1 sits on one class mod 4. The class two further on is a track of its own, holding
symbols 4, 8, 9, 10, 11, whose limits are 4 x (3, 5, 6, 7, 12). The other parity holds the two 6s and the three 18s,
each exactly periodic.
The small problem (3, 5, 6, 7, 12) is the heart: its limits add up to only 0.926, yet it has exactly two schedules,
mirror images of period 12 (A B D A C B A D B A C E and its reverse), in which the symbol of limit 5 comes 3 times in 12 slots, with gaps
4, 3, 5. So that symbol is forced to the rate 1/4 of a limit-4 symbol, although (3, 4, 6, 7, 12) itself has no schedule at all.
On a track that uses every fourth slot this is rate 1/16 with gaps 16, 12, 20. A symbol of limit 18 lies strictly
between: its own rate 1/18 is lower than 1/16, and it cannot do the job because of the gap of 20 (on the track it
would count as limit 4). Limit 18 = 2 x 9 fits the other parity, which is what lets everything lock.
The capped example of the earlier round failed without a cap because its loose symbol could go periodic on its
track; here the track problem has no other schedule.

How it was found: (1) for small limit vectors, compute the least long-run rate of each symbol exactly (minimum cycle mean, `minrate.js`);
(2) keep those where a symbol is forced a whole unit above its limit while lowering its limit by one is infeasible (`delta.js`:
(3,5,6,7,12), (3,5,7,8,8), (3,5,7,7,9), (4,4,5,7,12)); (3) put that block on every fourth slot and choose the
tight symbol with limit 4e - 2. The first vector tried this way worked.

## Not covered / honest limits
- The Theorem rests on the computation in steps 5-6. There is no proof by hand of the rigidity.
- Both of my programs use the same two reductions (equal limits merged; rule 4), each coded separately. The plain
  graph without them was too large to build here (more than 12 million states). Their soundness is argued by hand above and
  tested by `crosscheck.js` on small cases; the enumeration program of the other round, which uses neither, agrees
  up to length 160 only.
- The conjecture's wording was taken from (working folder) (Mousinho 2025, Conjectura 1); I did not read the sources again. The 2018 paper was not read in that round either.
- Not minimal. No forced inversion exists in any strongly connected part for: 5 symbols, limits <= 30, density >= 0.85; 6 symbols, limits <= 16,
  density >= 0.9; 7 symbols, limits <= 14, density >= 0.93, and limits <= 20, density >= 0.96; 8 symbols, limits <= 12, density >= 0.95
  (`scan3.js`, `scan4.js`; single runs of one program, not double-checked). Whether fewer than 11 symbols can do it is open.
- The 14-symbol lead (4,8,10,10,10,10,16,30,40,48,48,48,50,80) was not settled: its graph exceeded 6 million states. Not needed any more.
- Other candidates tried and not rigid (one program only): (6,6,10,10,10,10,10,12,18), (4,6,6,8,16,18,18,18,20), (4,8,10,10,10,10,10,11);
  the capped example (4,6,6,8,16,16,18,30,30,60,60) has no forced pair without a cap, as the earlier round found.
- Novelty: two web searches on 23 December 2026 (arXiv, Zenodo and GitHub left out, as instructed) found no disproof; they found only that
  Sinnl (2022) calls the inequality unproven. This is a thin check.
- Process notes: `progB.py` takes 75 s and the enumeration 55-80 s per length, a little over the one-minute guide. An early scan of mine ran
  10 minutes in the background before I stopped it. Nothing is left running.
