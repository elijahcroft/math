# Bursty arrivals: one conjecture has a short proof, the stronger one is false

> **Not new. Both answers were published first by others.** We found that out after writing this page, on 23 December 2026.
> - Conjecture 4.1 (c^2 >= 1): Qi-Ming He, "Bounds on the mean and squared coefficient of variation of phase-type distributions", J. Appl. Probab. 58 (2021) 880-889,
>   [doi:10.1017/jpr.2021.18](https://doi.org/10.1017/jpr.2021.18). We read the abstract only.
> - Conjecture 4.2: Yitzchak Shmalo, [yspennstate/mmpp-stationary-order](https://github.com/yspennstate/mmpp-stationary-order), November 2026, with a 12-phase counterexample, smaller than ours, and a failure for
>   Poisson processes with periodic rates. A separate Lean disproof with 15 phases is listed in [open-math-agents issue 182459](https://github.com/lefttosolve2/open-math-agents/issues/182459).
>
> The page stays as an independent check with a short proof. We do not know whether the short proof is written down elsewhere.

**Source.** A. Asanjarani and Y. Nazarathy, "Stationary Markovian Arrival Processes: Results and Open Problems", arXiv:1905.01736 (2019), ANZIAM J. 64 (2022).

**Setting.** Arrivals (calls, customers, data packets) come at random, at a rate that itself switches at random between levels. If the switching is a Markov chain with finitely many phases, this is a
*Markov-modulated Poisson process* (MMPP), a standard model for bursty traffic. Let A be the time between two arrivals in the long run, and T the wait for the next arrival seen by somebody who starts
watching at a random moment.

| Statement in the paper | Answer |
|---|---|
| Conjecture 4.1: c^2 >= 1, where c^2 = Var(A)/E[A]^2 | **True**, for every stationary Poisson process with a random rate. Proof below |
| "We believe that all MMPPs with c^2 = 1 are Poisson", and then all rates are equal | **True**, same proof |
| Conjecture 4.2: T is stochastically larger than A, that is P(T > t) >= P(A > t) for all t | **False** |

## Proof that c^2 >= 1
Let R(t) be the total rate collected up to time t from a random (stationary) start, and r the average rate, so E[R(t)] = rt. Given the rate, the number of arrivals is Poisson, so P(T > t) = E[exp(-R(t))].
By Jensen's inequality this is **at least exp(-rt)**. Adding up over t gives E[T] >= 1/r. For every stationary arrival process E[A] = 1/r and E[T] = E[A^2]/(2E[A]), so c^2 + 1 = 2r E[T] >= 2. QED

*When is it equal?* Then E[exp(-R(t))] = exp(-rt) for every t, by continuity. Jensen's inequality is strict unless R(t) is constant, so R(t) = rt for every t and the arrivals are Poisson. In an irreducible
MMPP every phase is visited, so all rates are equal.

## Counterexample to Conjecture 4.2
Picture a phone line that is open 8 hours a day. Take 24 phases in a ring, each lasting one hour on average. Calls come only in the first 8 phases, at a rate of 1/5 per hour.

- Start watching at a random moment: the chance of no call in the next 17 hours is **38.77%**.
- Start right after a call: the chance of no call in the next 17 hours is **41.58%**.

The conjecture says the first number is never smaller. `check_all.py` proves the strict inequality with exact fractions and a bound for the terms left out.

**Why it happens.** Right after a call you are somewhere inside a busy period, with part of it already used up, and then a long quiet stretch follows. Somebody who starts at a random moment and waits almost a
full cycle nearly always sees a whole busy period. If the busy periods come like clockwork, the second person has the better chance. Random tests miss this: the authors tried millions of random cases with at most
6 phases, and clockwork needs more. In rings where the rate is either 0 or one fixed value and all phases last equally long, our search first found it at 13 phases.

**A proof without numbers.** Let busy periods of length 1 and quiet gaps of length L >= 1 alternate like a perfect clock, with rate a while busy. For t = L:
- after an arrival, a uniformly random part of the busy period is left, and the next one has not begun, so P(A > L) = (1-e^(-a))/a;
- from a random start, P(T > L) = [2(1-e^(-a))/a + (L-1)e^(-a)]/(L+1), which tends to e^(-a) as L grows, and e^(-a) < (1-e^(-a))/a.

A ring of phases that each last 1/m on average, m of them busy and mL quiet, approaches this clock as m grows, and both chances converge. So the conjecture fails for large L and m. With a = 1 and L = 5 the limits are
0.456 and 0.632, so the gap can be large.

The authors also believed that both statements hold for general random rates. The first does and the second does not.

## Status
- **Checked:** the example was found by an AI agent (Claude Fable), with two programs and a simulation. A second model (Claude Opus) recomputed it with separate code, and found the short proof and the clock argument.
- Not peer reviewed.
