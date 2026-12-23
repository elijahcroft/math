# Research log

What was tried and how it turned out, 22 to 23 December 2026. The work was done by AI models (Claude) working at Elijah Croft's request.
"Settled by others" means a proof or disproof was already public when we checked; those outside proofs were mostly read only as abstracts or descriptions.

| Problem | Outcome |
|---|---|
| Sun, sandwiches of the second kind | Counterexample at n = 159: [sandwich-n159](sandwich-n159) |
| Sun, Conjecture 4.30(iii) | Fails at m = 1, n = 2: [sun-conjecture-4-30-iii](sun-conjecture-4-30-iii) |
| Simplices, "exactly one exists" (Integers 24 (2024), #A60) | "At most one" settled by others; "at least one" fails too: [simplex-no-solution](simplex-no-solution) |
| Laplacian energy, arXiv:2611.03879v2, row 40 | Settled by others on 11 December; smaller example here: [laplacian-energy](laplacian-energy) |
| Gupta-Osogami moment conjecture for queues | False: [queue-moments](queue-moments) |
| Interpolation, arXiv:2508.13554v2, Section 6 | Conjecture 6.1 is false for odd derivatives: [interpolation-errors](interpolation-errors). **Disproved first by others** (trureturing, 1 October 2026, n = 2). Even derivatives open. An AI agent also has a computer-assisted proof of Conjecture 6.3 for k = n-1, not rechecked here |
| Maximum parsimony, arXiv:2403.01282, Conjecture 1 | Proved for n >= 6k-3 (k >= 3), also in Lean, and settled for k = 3: [maximum-parsimony](maximum-parsimony). Open for k >= 4 and 4k+1 <= n <= 6k-4 |
| Persistence time with Erlang infectious periods, Clancy 2018 | False: [persistence-times](persistence-times) |
| Order-up-to level with advance capacity information, Jaksic 2016, Conj. 2.1 | False, but **already known** (Wang, Dong, arXiv:2611.38771, November 2026, who also prove Conj. 2.2) |
| Lattice-dependent policies with Rule of Thumb 1, Nadar, Akan, Scheller-Wolf 2016 | False (small): [supply-planning](supply-planning) |
| Repair expediting, Arts, Basten, van Houtum 2016, Theorems 2 and 3 | False for two stages and a changing failure rate: [supply-planning](supply-planning) |
| Importance of places in a consecutive-k line, Chang, Chen, Hwang 2002, Conj. 1, 2, 3 | 1 false, 2 and 3 true: [reliable-lines](reliable-lines) |
| Pipeline orders with uncertain capacity, Jaksic 2016, Theorems 3.1, 3.2(3), Conj. 3.1(1) | False: [pipeline-orders](pipeline-orders). Conj. 3.1(2) survived 531,488 exact comparisons |
| Two qualities of stock, Hekimoglu 2015, Conj. 1 | True: [two-quality-stock](two-quality-stock) |
| Never switch off a server while jobs wait, for every cost function, Maccio 2017 | Not settled. It seems to follow from his theorem if policies may be mixed at random |
| Two facilities, optional wishes, Li, Lu, Yao, Zhang 2020 | Exact factor found: [two-facilities](two-facilities). The conjecture on the line was already proved by the authors |
| Affiliate matching, Knittel, Dooley, Dickerson 2022, remark in Section 4 | False: [affiliate-matching](affiliate-matching) |
| Bin packing games need only a constant subsidy, Woeginger (in Faigle, Kern 1998) | Seems false as a consequence of I. Doron-Arad, arXiv:2611.09447 (November 2026), not checked; the credit is theirs |
| 3/4 of the maximin share on a cycle, Lonc, Truszczynski 2020 | Survived short searches with 4 to 7 agents |
| Tax rate 1/7 for bin packing games, Kern, Qiu 2012 | Survived; largest ratio found 1.159, below 7/6 |
| Complete and EF1 reviewer assignments, Payan, Zick 2022, Conj. 3.1 | No example in 1.95 million small random cases; open |
| Gene histories and species trees, Chauve, Ponty, Wallner 2020, Conj. 4.5 | True, but proved first by A. Romman (27 November 2026): [species-trees](species-trees) |
| Edit-distance buckets, Chen, Shao 2023, Conj. 1 | False: [word-buckets](word-buckets) |
| Speed of a tumour front, Colson and co-authors 2021, Conj. 3.17 | True, proved first by A. Okpechi Calderón (13 December 2026); our range is wider: [tumour-front](tumour-front) |
| Patch shares with degenerate noise, Hening, Nguyen, Yin 2018, Remark 2.7 | True for connected patches, by an argument known since 2004: [patch-shares](patch-shares) |
| Gene noise without self-regulation, Wang, He 2023, Conj. 1 | True as intended, but in substance already in Dattani, Barahona 2017; false as literally worded |
| Gene noise in networks with cycles, Wang, He 2023, Conj. 2 | Already settled by others (arXiv:2512.20887, arXiv:2605.15401) |
| Two sign changes in a cost of incentives, Duong, Durbac, Han 2023 | Survived exact tests: up to 40 players, and eight sizes up to 200 |
| Splitting votes, Gafni, Lavi, Tennenholtz 2021, Conj. 1 | Proved by others (alvinhhh/solved-conjectures, 11 December 2026); we had three cases: [vote-splitting](vote-splitting) |
| Bold play with inflation, Chen, Shepp, Zame 2004, Conj. 1 and 2 | Both false, and settled completely: one number decides when bold play is optimal, proved in Lean, [bold-play](bold-play) |
| Shepp's urn with a forced stop at fortune 0, Chen, Grigorescu, Kang 2014, Remark 2 and Section 4 | Critical fortune is unbounded (conjecture false); k₂ = m true: [shepps-urn](shepps-urn) |
| A priori repairman on a line, van Ee, Sitters 2018 | True: [repairman-on-a-line](repairman-on-a-line). One of two agents proved it, the other had a special case |
| Difference index at most sum index, Haslegrave 2023, Conj. 5.3 | False: [sums-and-differences](sums-and-differences) |
| Fewest matchings with one crossing, Aichholzer and co-authors 2024, Open Problem 2 | Open; no better point set found for 10 to 14 points: [notes](small-remarks/open-attempts.md) |
| Normal networks from rooted triples, Francis, Semple 2025, Conj. 1.4 | Open; true for up to 10 leaves by computer: [notes](small-remarks/open-attempts.md) |
| Two groups of sites, Voorhees, Bergerud 2015 | Condition (6.7) decides for every fitness; for r > 1 this follows from T. Correia (16 December 2026): [small remark 11](small-remarks/two-groups.md) |
| Hopf points of a delay model, Perera and co-authors 2026, Conj. 1 | Counterexample under one reading, unchecked: [small remark 12](small-remarks/hopf-points.md) |
| Accessible medians of permutations, Jamshidpey, Jamshidpey, Sankoff 2014, Conj. 1 | Open; true for up to 8 genes by computer: [notes](small-remarks/open-attempts.md) |
| Tolls and queue limits, Simonovits 1976, Conj. I | True: [queue-limits](queue-limits) |
| Best queue limit and arrival rate, Simonovits 1976, Conj. II | False: [queue-limits](queue-limits) |
| Accumulating priority, Haviv, Ravner 2016, Conj. 5.6 | True: [buying-priority](buying-priority) |
| Weights at price t^a, a < 1, Wu, Bui, Johari 2012 | No equilibrium for some loads: [buying-priority](buying-priority) |
| Reneging in a feedback queue, Taylor, Wang 2025 | In part: [queues-with-choices](queues-with-choices/reneging.md) |
| First come first served against random order, Hassin 2009 | Open; no failure at 14 loads (numbers only) |
| When to finish one side first, Alpern, Lidbetter 2020 (Theorem 7); van Ee 2017 (6.10) | Theorem false in one direction; conjecture half true: [search-without-turning](search-without-turning) |
| Repairman and walking customers, Golak and co-authors 2025 | True without service times, false with them: [walking-clients](walking-clients) |
| Five questions from Japanese journals (Miyake 2003, Baston and Kikuta 2002, Sato 1996 and 1997, Sakaguchi 2004) | Settled, one part open: [small-remarks](small-remarks), item 13 |
| Uniformed patroller, Alpern, Katsikas 2019 | False with a limit on the delay, open without: [small-remarks](small-remarks), item 14 |
| Shortest jobs first with one resource per job, Janssen and co-authors 2018 | Open; no failure in 40,395 exact cases |
| Cyclic patrols are best, Afshani and co-authors 2022 | Open; no failure on all networks with up to 8 places and 3 to 5 robots (whole-number times) |
| Random start against temperature start for mutants with r < 1 (our question, after Correia 2026) | False for every r < 1 in some network, true for 3 places: [weaker-mutants](weaker-mutants) |
| Order of tests, Rostami and co-authors 2019 (Theorem 2) | Not correct as stated, repaired: [test-orders](test-orders) |
| Cold spare parts, Kuiti, Hazra, Finkelstein 2020 (Theorem 2.2) | Not correct for k < n: [small-remarks](small-remarks), item 15 |
| Best-or-worst with a random number of candidates, Bayón and co-authors 2019 | Small values corrected: [small-remarks](small-remarks), item 16 |
| About 35 more printed theorems from 11 papers on search, scheduling, reliability and stopping, tested on small random cases | No failure found |
| Secretary problem with refusals, Tamaki, Ohno 2000 | True: [hiring-with-refusals](hiring-with-refusals) |
| Keep-or-Exchange, Sakaguchi 2004 | True for every number of players: [keep-or-exchange](keep-or-exchange) |
| Balls from urns, Burden and co-authors 2024, conj. 5.1 and 4.1 | 5.1 true, 4.1 half proved: [small-remarks](small-remarks), item 7 |
| Showcase Showdown, Bayón and co-authors 2025, Remark 6 | Notes only, two papers of Z. He not read: [small-remarks](small-remarks), item 10 |
| Normalized spacings, Kochar, Korwar 1996 | Tested only, no failure; a paper of S. Schubr (20 December 2026) treats it |
| Equal servers, Hassin, Shaki, Yovel 2015, conj. 3.5 and 3.6 | False for 4 or more servers: [queues-with-choices](queues-with-choices) |
| Channel selection, Wang, Nazarathy, Taimre 2022, two conjectures | True: [queues-with-choices](queues-with-choices) |
| Service differentiation, Benelli, Hassin 2019, conj. 8 and 16 | True: [queues-with-choices](queues-with-choices) |
| Feedback queue, Fackrell, Taylor, Wang 2021 | False from m = 3, tiny effect: [queues-with-choices](queues-with-choices) |
| Feldman bandit, Nouiehed, Ross 2018 | True for any number of machines: [feldman-bandit](feldman-bandit) |
| Choosing the k-th best candidate, Lin, Hsiau, Yao 2019, Remark 3.1 (three inequalities are strict) | The first two are not always strict (p(1,2) = p(1,3) = 1/2); the third is, by a short proof of one agent, not checked |
| Stopping a random walk near its top, Allaart 2010, Conj. 2.1 | Settled by Islas, arXiv:2610.26670 (October 2026) |
| Shops on a street with crowds, Feldotto and co-authors 2019, Conj. 1 and 2 | True, except Conj. 2 for odd n = 11, 15, 19, ...: [shops-on-a-street](shops-on-a-street) |
| Equilibrium exactly for an even number of firms, Peters, Schröder and Vermeulen 2018 (Kohlberg's model) | True for large congestion weight, false for even n at small weight: [even-number-of-firms](even-number-of-firms); exact lower limit proved, its sharpness only computed |
| Clumsy packing of the 3x6 rectangle, Miller, O'Connor, Shank 2022, Question 4.1 | 6, not 8: [clumsy-packing](clumsy-packing) |
| Influence number of the minimum spanning tree at most 8, Biniaz, Maheshwari, Smid | Survived about 10 minutes of annealing with 10 to 18 points |
| Spanning trees of degree at most 3 or 4 in the plane, Fekete and co-authors 1997, Conj. 7 | Survived for 5 to 8 points; the conjectured ratios are reached |
| Rectilinear crossings of regular graphs, Alpert, Feder, Harborth 2009, Conj. 3.3 | Survived; exact for 8 points in convex position and degree 4 |
| Tatami tilings, Erickson, Ruskey, Schurch, Woodcock 2011, Conj. 1 and 2 | Hold up to height 16 (the authors had 11); degrees for 12 to 16 modulo a large prime |
| Leximin allocates at least half of the units, Kurokawa, Procaccia, Shah 2015/2018, Conjecture 13 | Proved: [leximin-allocations](leximin-allocations) |
| Equalising vaccination strategy, Ball, Mollison, Scalia-Tomba 1997 | Proved for households of up to 11, open beyond: [equalising-strategy](equalising-strategy) |
| Growth-rate number against vaccination number, arXiv:1410.4469, Appendix F | Proved: [reproduction-numbers](reproduction-numbers) |
| Individual reproduction number with test and trace, Zhang and Britton 2022, Remark 2 | Proved: [reproduction-numbers](reproduction-numbers) |
| Strong least core inside extended core, Meir 2013, Conjecture 3.16 | False for four players: [cost-of-stability](cost-of-stability) |
| Cost of stability of superadditive weighted voting games, Bachrach et al. 2018 | Conjectured maximum is exceeded: [cost-of-stability](cost-of-stability) |
| Partition mechanisms for auctions, Guo, thesis 2010, Conjecture 2 | No exception for up to 80 bidders (exact); not proved |
| Auction payments rise no faster than bids, arXiv:1209.2131 | False, disproved first by K. Huang's project (13 December 2026); our exact limit goes further: [auction-payments](auction-payments). About 850,000 earlier test evaluations had missed it, and we had first guessed it was true |
| Bursty arrivals (MMPP), arXiv:1905.01736, Conjectures 4.1 and 4.2 | The first is true and the second is false, but **both were settled by others first** (He 2021; Shmalo, November 2026): [bursty-arrivals](bursty-arrivals) |
| Sensor placement, arXiv:1109.5466, Conjecture 5.1 | False for 9 sensors and 9 places: [sensor-placement](sensor-placement) |
| Logistic growth in connected patches, arXiv:2103.13144v3, Conjecture 4.4 | **Proved:** [patch-populations](patch-populations) |
| Household epidemics, R_0 >= R_2, arXiv:1410.4469, Remark 1 | **Proved:** [household-epidemics](household-epidemics) |
| Household epidemics, herd immunity (Ball et al., J. Math. Biol. 87, Conj. 4.12) | **Proved for all household sizes:** [herd-immunity](herd-immunity); K. Anand had sizes up to seven (12 November 2026) |
| Household epidemics, contacts moved into the household (Critcher's thesis, 2025, Conj. 6.2) | **Proved**, also in Lean 4: [shifted-contacts](herd-immunity/shifted-contacts) |
| Best uniform restriction of a first wave, several types without proportionate mixing (Critcher's thesis, 2025, end of Chapter 6) | **Not always the critical one:** [two-waves](two-waves) |
| Tree shapes with simultaneous branching, arXiv:2511.16799 and 2602.07426 | Open. Held in larger exhaustive tests |
| Neural circuits from partial recordings, arXiv:2603.18497v2, Conjecture 9 | **False:** [neural-circuits](neural-circuits) |
| Compartment models, arXiv:2412.05283v3, Conjecture 4.6 | False in a boundary case: [compartment-models](compartment-models). **Found first by others** (October 2026) |
| Kuramoto oscillators with rank-one coupling, arXiv:1705.06568, Conjecture 4.14 | False: 14 equilibria for 4 oscillators instead of 10. **Already known** (a 2026 Zenodo record, seen only as a search summary) |
| Removing a dividing edge (arXiv:2102.04417, Conjecture 2.20); edge multiplicities (arXiv:1709.10013, Conjectures 5.5 and 5.9) | Open. Held in tests beyond the authors' range |
| Circulant networks without competing attractors (arXiv:1906.10627) | Open. Held in simulations with 16 to 1,024 oscillators |
| Local-global conjecture for weighted completion times to a power below 1 (arXiv:1304.6188) | Open. Held in 232,463 random cases (floating point) |
| Smallest variance first for appointments with exponential service times | Open for 3 or more patients. Held in small tests |
| Search game with booby traps, arXiv:1903.12231, Conjecture 15 | **False:** [booby-traps](booby-traps) |
| Partition strategy for one booby trap on stars and trees (arXiv:2412.01688) | Open. Held in about 750 floating point cases |
| Best pure sequence for searching two boxes (arXiv:2306.10908, Conjecture 21) | Open. An AI agent has a short proof for m = 3, not checked. Held numerically for m up to 8 |
| Berry's Conjecture B on two-armed bandits (1972) | Open. Held in about 1,900 floating point cases |
| Tensegrity stability (Volokh 2003): one strut per node and tight cables always give a stable structure | False by a flat six-node example found by an AI agent, checked by hand. Probably known in substance to engineers (Zhang, Guest, Ohsaki 2009, not read in full), so not listed as a result |
| Barbell graphs have the largest Kemeny constant (arXiv:2108.01061) | Open. No better graph found by local search up to 26 vertices |
| Density gap for disks on a triangular torus (Connelly, Dickinson, arXiv:1201.5965) | Open. Held in a light numerical test |
| Voting power against voting weight, arXiv:1808.03197 Conjecture 2 | False, but Kurz showed it first (7 December 2026). The exact order sqrt(D/min(q,1-q)) was proved first by alvinhhh/solved-conjectures (12 December 2026); second proof: [voting-power](voting-power). (Conjecture 6 of arXiv:1405.0823 was refuted by others first) |
| Best and worst format of a knockout tournament for the strongest player (arXiv:1612.04448) | Open. Held in about 4,100 floating point cases with 4 to 12 players |
| Alternating picks are best for convex scoring (arXiv:1304.5892) | Open. Held for up to 11 items |
| Best responses in routing games (Brun, Prabhu, Seregina 2013) | Open. The matrices alone do not force convergence (12 players, 3 links), but no real game showing this was found |
| Balanced edge decompositions of bipartite graphs (Correa, Goemans) | Open. Held for about 320,000 small multigraphs |
| Multirate Clos networks (Ngo, Vu 2003) | Open as far as seen. Held for about 1.2 million small cases |
| Feldman bandit with three or more arms (Nouiehed and Ross, J. Appl. Probab. 55, 2018) | Open. Held for 3 to 5 arms and short horizons |
| Consensus is fastest on the complete graph (arXiv:1511.05435) | Open. Held on all graphs with up to 6 vertices |
| Beamforming, arXiv:1212.3624v1, Conjecture 1 | An AI agent found that it fails for diagonal matrices, not rechecked here. Not counted as a result: the abstract of the journal version no longer makes the claim |
| Strongest column with point masses, arXiv:2008.09551 | Open. Numerical runs for 2 to 4 masses agree with the conjecture |
| Processor sharing, convex order (Cheung, PhD thesis, Twente 2007) | The bound in Section 4.6 is true. We found a short proof, but **M. and A. Brandt proved more in 2011** (ZIB-Report 11-28, Theorem 4.3). Remark 4.16 and a convex-order version of Theorem 4.19 look open; being worked on |
| First Lee-Yang zeros of graph covers, arXiv:2612.02542 | Open in general. **Proved for wheels and similar graphs:** [lee-yang-covers](lee-yang-covers); others posted on wheels too (E. Badalov, 4 December 2026) |
| Three voters, arXiv:2612.15764 | Open. No counterexample for up to 19 options in our computer check. An older check of an equivalent case (arXiv:1707.03928) appears to cover 20; partial proofs were published by others on 22 December (Zenodo 25508086) |
| Total distance at diameter 5, arXiv:2611.41641 | Fails at n = 15; settled by others: Zenodo 24804308. The main conjecture there is not affected |
| Recovering trees from partitions, arXiv:2612.18870 | Open, lightly tested |
| Pool testing in nested groups, arXiv:2005.13650 | Dropped: others report a computer-checked proof (seen in search results only) |
| Series-parallel slowdown 4/3, arXiv:0904.4512 | Dropped: others report a Lean disproof of 21 December (seen in search results only) |
| Dyck path involution, arXiv:2612.37690 | Open. Second half reduced to the first half, using three quoted theorems; no failure in the classes tested. The author has announced a proof |
| Spectral gap of the Dyck path chain, arXiv:2612.13484 | Settled by others: arXiv:2612.20487 |
| Weighted graph burning, arXiv:2612.02839 | Settled by others: 20-vertex counterexample, Zenodo, December |
| Girth-8 well-ve-covered graphs, arXiv:2612.08962, Conjecture 5.5 | Settled by others: Zenodo 24965549 |
| Min-entropy, arXiv:2612.24304, Conjecture 22 | Proof claimed by others: Zenodo 25547838, not checked here |
| Weighted fair sequences (Pessoa, Aloise, Cabral 2018) | False, with and without a length cap: [fair-sequences](fair-sequences) |
| Service times for impatient tasks (Glazebrook, Punton 2008) | False in the queue length and in the arrival rate: [service-times](service-times). The parts on loss rate and work stay open |
| Honest forecasts for more than 6 users (Zonderland, thesis, Prop. 6.3.4) | True: [truth-telling](truth-telling) |
| Triage with hidden job types (Z. Sun, thesis, UNC 2014, Section 5.2) | An AI agent has a short argument that the best policy does not depend on the number of class-2 jobs, not checked. The threshold form held in 33 floating point cases |
| Greedy assignment for weighted completion times (S. Jaeger, thesis, TU Berlin 2021, Section 3.5) | Open. Worst ratio found 1.197, conjectured bound 1.207 |
| Threshold rule for three kinds of customers, Zayas-Cabán, Lewis 2020 | False: [admission-rules](admission-rules) |
| Order of thresholds in a two-stage loss system, Ku, Jordan 2002 | False: [admission-rules](admission-rules) |
| Best policies in abandonment, repair and staffing models: Chong, Henderson, Lewis 2018; Kaufman, Lewis 2007; Kaufman, Ahn, Lewis 2005; Zayas-Cabán, Xie, Green, Lewis 2016; Ouyang, Argon, Ziya 2020 | Survived random tests, from about 3,600 to 360,000 cases each |
| Priority rule for three classes with abandonment, Down, Koole, Lewis 2011 | Survived 14,482 random systems |
| Upstream convexity with constant arrival rate, Arts 2013, property (4.19) | False for general convex costs, a tiny effect: [supply-planning](supply-planning); open for the cost used in the thesis |
| Mean-field Ising model settles more slowly with stronger pull, Kargin 2011, Theorem 1 | False with an outside field: [ising-field](ising-field). The wider conjecture was refuted first by Yan Ru Pei (9 December 2026) |
| k walks hit a target at most k times faster, Efremenko, Reingold 2009, Open Problem 3.4 | True: [many-walks](many-walks) |
| Slowest start for covering is one common place, same paper, Open Problem 6.1 | False with weighted edges, open for ordinary graphs: [many-walks](many-walks) |
| Two walks on a cycle, Ivašković, Kosowski, Pająk, Sauerwald 2017 | The speed-up tends to 2: [many-walks](many-walks) |
| One critical breeding delay, Schreiber 2025 | False in general, true for equal death rates: [breeding-delay](breeding-delay) |
| Caterpillar trees and transfer support, Dávila Felipe and co-authors 2019, conj. 2 | True for even n: [caterpillar-trees](caterpillar-trees); odd n open, no failure up to 13 |
| Fixing taxon traceability, Fischer, Pott 2025, conj. 1 | True, but settled first by M. Nowicki (22 December 2026) |
| Bailey, Claridge 2026; Reis, Kromer, Klipp 2018; Ganesh, Hauert, Valla 2025 | Answers of a few lines: [small-remarks](small-remarks) |
| Effective deficiency of reaction networks, Langary, Küken, Nikoloski 2023, conj. 6.4 | An agent's proof under one reading; it adds nothing to the classical theorems |
| k walks cover at most O(k) times faster, Alon and co-authors 2008, Conjecture 10 | True, posted first by L. Eriksson (19 December 2026); our second proof: [cover-time](cover-time) |
| Guards in polycubes, Pinciu 2015, Conjecture 1 | No counterexample up to 55 cubes (d = 3) and up to 12d + 6 cubes (d ≥ 3); open beyond: [polycube-guards](polycube-guards) |
| Share of heads, Nagaraja, Sanders 2020, "Theorem 3 (Conjecture)" | True; two lines from a theorem of Jogdeo and Samuels (1968): [small-remarks](small-remarks) |
| Left-loaded binomial variables, Fokkink and co-authors 2022, Conjecture 4.1 | True, settled first by Y. Zhang and V. Jandhyala (November 2026): [small-remarks](small-remarks) |
| Remoteness and distance eigenvalue, Jia, Song 2018, Conjecture 3.8 | Not attempted: counterexamples were posted by J. J. Gebendorfer (22 August 2026) and D. Martin Venti (8 September 2026) |

**Lesson so far:** conjectures posted in the last few weeks are often settled within days. Older, practical ones in quiet fields have been the better place to look.
