# Two conjectures of 1976 on limits for a queue: proofs

Marks: [P] proved here, [X] computed exactly, [N] seen in floating point only, [S] taken from a source.

## 1. Simonovits, Conjecture I
**Source.** A. Simonovits, Self- and social optimization in queues, Studia Sci. Math. Hungar. 11 (1976) 131-138; open scan real-j.mtak.hu/5461 (whole volume; pages 131-138 read, scan deleted). Conjecture I is on p. 136, after Prop. III, which is the M/M/1 case.
**Note.** Hassin and Haviv (2003, p. 32) say "general service distribution". The original has general INTERARRIVAL times and exponential service, c servers: GI/M/c.
**Model.** Service mean 1 (time unit), reward R, cost 1 per unit time in system (the paper sets h(w)=w from p. 135 on). Threshold n: join iff fewer than n present. p(n) = fraction joining, w(n) = mean time in system of those who join. W_i = expected time of one who sees i: 1 for i<c, (i+1)/c for i>=c. Toll t. Individuals use the largest n with W_{n-1} <= R-t. An organised group uses the n maximising p(n)(R-t-w(n)). The collector picks t to maximise toll income. Claim: resulting threshold for the group <= that for individuals.
**Proof.**
1. Let m_n = (p(n)w(n)-p(n-1)w(n-1))/(p(n)-p(n-1)). Run threshold n so that a customer arriving when n-1 "ordinary" customers are present and no "polite" one is present becomes polite: served only when a server is free of ordinary customers, pre-empted otherwise. (Simonovits's own device, p. 132; exponential service, so the number in system keeps its law.) The ordinary customers form the threshold n-1 system. By Little's law m_n is the mean time in system of a polite customer, who starts just after an arrival instant with n-1 ordinary customers present, where ordinary customers are capped at n-1.
2. For n<=c the polite customer is served at once and never interrupted: m_n=1=W_{n-1}.
3. For n>=c: m_{n+1} - m_n > 1/c. Couple system I (cap n-1, start n-1) and system II (cap n, start n) with the same arrivals and departures; the free places are equal until I has c-1 ordinary ones. Then I has c-1 ordinary + P (being served); II has c ordinary + P' (waiting). Call one of the c in II "P" and give it priority over P' but below the others. While P is present the others in II behave exactly as in I, so P leaves at the time the polite customer of I leaves. So m_{n+1}-m_n = E[T'-T], T and T' the leaving times of P and P'.
   (a) While the others number c-1 and both are present, P is served and P' waits. The total time spent there before the first departure is exponential with rate c (arrivals only interrupt it, the state returns), mean 1/c. P leaves from it at rate 1 and then P' needs mean time >=1, strictly more because an arrival can interrupt it. Contribution > 1/c.
   (b) If the first of the two leaves while both are in service, P and P' are equally likely. If P leaves first, P' remains with the others capped at n; if P' leaves first, P remains with the others capped at n-1. Fewer others means no longer wait, so the contribution is >=0.
   (c) Any other time with only P in service contributes >=0.
4. Put E_n = m_n - W_{n-1}. By 2, 3 and W_n-W_{n-1}=1/c for n>=c: E_n=0 for n<=c and E_n is strictly increasing from n=c on. p(n) is strictly increasing (Lemma, p. 132), so p(n)E_n is non-decreasing, strictly from c on.
5. m_n is non-decreasing, so the group picks the largest n with m_n <= R-t, and the highest toll giving n is R-m_n. For individuals it is R-W_{n-1}. Incomes per arrival: G(n)=p(n)(R-m_n) = S(n)-p(n)E_n with S(n)=p(n)(R-W_{n-1}). Both kinds of customer choose n>=c. If n* maximises S and n>n*, then G(n)=S(n)-p(n)E_n < S(n*)-p(n*)E_{n*}=G(n*). So every maximiser for the group is <= every maximiser for individuals. QED
**Checks.** Step 2, step 3 and p increasing: 1000 exact differences, c=1..4, mixtures of Erlang laws, smallest c(m_{n+1}-m_n)=1.0000056 [X] (`programs/simo2.py`). Brute force over all tolls, continuous-time chain, exact, 33 games: 29 equal, 4 smaller, 0 larger [X] (`programs/simo1_second.js`). For c=1 step 3 is also log-concavity of 1/(blocking probability).
**Limit.** Linear waiting cost only; the paper's general h is not covered.

## 2. Simonovits, Conjecture II
**Statement** (p. 137): for interarrival law A(lambda x), the group's optimal threshold (no toll) is a non-increasing function of lambda. True for M/M/1 [S].
**Reason it fails.** One server: m_2 = 1 + 1/(1 - s f'(s)/f(s)), f(s)=1-E e^{-sX}, s=1/lambda. s f'/f is not monotone when gaps come on two very different scales (bursts).
**Example A** [X]. Service rate 1, c=1, R=31/10 (individual threshold 3, R>3 as the paper assumes). Gaps: with probability 9/10 exponential of rate 100u, with probability 1/10 exponential of rate u.
- u=1/25: gain per arrival 7539/13000=0.57992 (n=1), 435521/758100=0.57449 (n=2), 0.42316 (n=3): best threshold **1**. m_2=68379/21709=3.1498>3.1.
- u=1/4 (6.25 times the intensity): 3129/13000=0.24069 (n=1), 4205099/16067100=0.26172 (n=2), 0.19842 (n=3): best threshold **2**. m_2=30411/11041=2.7544<3.1.
**Example B** [X]. 99/100 rate 10000u, 1/100 rate u, R=32/5: u=1/1000 best 1; u=1/16 (62.5 times) best **5**.
**Checks.** `programs/simo4.py` (embedded chain) and `programs/simo_second.js` (continuous-time chain with phases, BigInt, no marginal quantities) give the same optima; 0.57992 x arrival rate = 0.2128158 as in the second program.
**Meaning.** Under bursty arrivals a planner may have to allow a LONGER queue when traffic grows: at high intensity the bursts are mostly lost anyway while the long gaps still empty the queue.
