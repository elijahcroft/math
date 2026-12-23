# When the right to leave makes everybody worse off

**Status: written by one Claude Opus 5.6 on 23 December 2026 and not read by a second one.** For the linear payoff it completes a remark of Fackrell, Taylor and Wang (2021); for the discounted payoff the conjecture of Taylor and Wang (2025) is proved only for m = 1 and 2. Programs: `reneging-programs`.

Marks: [P] proved here, [X] computed exactly, [N] seen in floating point only, [S] taken from a source.

## 5. Reneging paradox in the feedback queue
**Sources.** 2021: arXiv:2102.07644v2, pp. 22-23, remark that the paradox appears in every example (they prove the case x_e=m). 2025: arXiv:2507.11263, p. 18, conjecture for the discounted payoff when both thresholds are in (m,m+1).
**Set-up.** Service rate 1, success q, e=1-q, th>=0 discount (th=0: linear payoff). Family r in [1,r0], r0=1/(q+ep): at m arrivals join at rate a=lambda p r; at m+1 a completed service of another customer removes him with probability rq. r=1: no reneging, threshold m+p. r=r0: reneging, threshold m+p0, p0=p r0. The stationary law pi is the same for all r. phi(i,j) = value of the customer at place i of j; X = d phi/dr.
**Steps.**
1. phi(i,j) decreases in j and phi(i+1,j+1)<=phi(i,j) (induction on events; with one more ahead, wait for the first completion). So d_i=phi(i,m)-phi(i,m+1)>0, and the reneging value falls when p rises.
2. X from a start = sum_i d_i e_i, e_i=q O(i+1,m+1)-lambda p O(i,m), O = occupation measure.
3. *Lemma G* (starts k<=m weighted by pi_{k-1}): with h=1-O/pi (normalised) and D_i(j)=h_{i+1}(j+1)-h_i(j), D=MD+s with M,s>=0:
   i<j<m: (1+th+lambda)D_i(j)=q D_i(j-1)+e D_{i+1}(j)+lambda_{j+1}D_{i+1}(j+1); i<j=m: (1+th+a)D_i(m)=q D_i(m-1)+(1-rq)D_{i+1}(m); i=j: (1+th+lambda_i)D_i(i)=lambda_{i+1}D_{i+1}(i+1)+e g_i+[i=m]q, with (1+th)g_i=(1-q_{i+1})D_1(i)+lambda_{i+1}D_1(i+1)+th(1-h_1(i)).
   Positive test function of j: f(m)=1, f(m-1)=(a+rq)/q, q f(j-1)=(q+lambda)f(j)-lambda_{j+1}f(j+1). Then q f(j)-lambda_{j+1}f(j+1)=rq for j<m, which gives Mf<=f, strict on diagonal rows; every state reaches a diagonal row. So D>=0, D_m(m)>0 and sum_{k<=m} pi_{k-1}X_k<0.
4. *Claim T:* X from the top place m+1 is >=0. For th=0 it follows from Lemma G, because sum_{k<=m}pi_{k-1}X_k + pi_m p X_{m+1}=0 (mean waits, Little).
5. T gives p^>=p0. Then V^(x^) <= sum_{k<=m}pi_{k-1}(phi_k at r0 - v) < V(x): pi^ and phi^ fall in p^, all terms are >=0.
**Status.** Linear payoff: PROVED for all m whenever x_e and x^e are both in (m,m+1). Not covered: x^e>=m+1 (did not occur in 400 random games). Discounted payoff: steps 1-3 hold for all m, T is proved for m=1,2 (symbolic positivity, `tsym2.py`). m=3: the symbolic run was stopped by its 560 s limit without result. **Missing step: T for m>=3, th>0.**
**Checks.** Every equation, the test function, signs and the identity in step 4: exact, m=1..5, 680 random cases [X] (`lemG.py`). T: about 64,800 floating cases and 1300 exact ones, no failure (`tw6,7,11`). V>V^: 0 failures in 80,000+ discounted cases [N] (`tw1.py`) and 400 linear games in a second program [N] (`second_ftw.js`). m>=3 with q near 1, the place suggested in the brief, shows nothing beyond rounding noise.
**Dead ends for T.** D_i(i)>=0 fails for m>=8; monotonicity of g_1 in j fails for th>0; e_i<=0 for single starts fails; summing over all starts gives the opposite sign.
