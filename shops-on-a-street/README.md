# Shops on a street: which one gains most by moving?

**In plain words.** Shops stand on a street with customers spread evenly along it. A customer weighs the distance to a shop against the crowd in it; α between 0 and 1 is the weight of the crowd. How far is a placement from being stable, that is, how much can one shop gain by moving alone? M. Feldotto, P. Lenzner, L. Molitor and A. Skopalik ("From Hotelling to load balancing: approximation and the principle of minimum differentiation", AAMAS 2019, [arXiv:1903.04265](https://arxiv.org/abs/1903.04265)) study two placements: shops evenly spread, and shops in pairs. Their main theorems for any number n of shops (Theorems 4 and 6) rest on two conjectures, which they prove for n ≤ 10 and support by simulation: the shops at the end gain most, by moving in to the new border of their area.

**Results.**
- **Conjecture 1** (evenly spread): true for every n ≥ 2 and every α.
- **Conjecture 2** (pairs), n even: true for every even n ≥ 4 and every α. So Theorems 4 and 6 hold without any assumption, and the paired placement is within a factor 1.0789 of being stable for every even n ≥ 4.
- **Conjecture 2, n odd: false as worded** for n = 11, 15, 19, ... at every α. One shop has no partner and stands right of the middle; this helps the right end pair more than the left one, and the conjecture names only the left pair. At n = 11 and α = 1/2 the left pair can gain a factor 1.0779, the right pair 1.0834.
- With "one of the four outermost shops" instead, the odd case is open; a scan up to n = 60 found no violation.

The error in the odd case is one of wording and does not touch Theorems 4 and 6.

**Newness (23 December 2026):** no earlier proof or disproof found. The arXiv version is unchanged since 2019, and a later paper of the same group (arXiv:2211.14016) still says that the result needs a technical assumption. L. Molitor's thesis could not be found.

**Checks.** `check.py` works from the model alone, solves for the customers' choice in exact fractions and verifies it customer by customer; it confirms the example for n = 11, and a grid of all places for all 11 shops shows no better move for the left pair. `eq1.py`, `scan.py`, `lemmas.py`, `litfail.py`, `scan.js` and the separate `second.js` are programs of the finder. Found and proved by one Claude Opus 5.6; the proofs of Theorems 1 and 2 were read step by step by another, the claim for all n = 4m+3 was not. Not peer reviewed.

## Set-up
Stretch the market to [0,M]; loads and factors scale. Write a = alpha, 0<a<1, B = (1-a)/a. For sorted facilities s_1<=...<=s_n with borders
0=b_0<=...<=b_n=M and loads l_j=b_j-b_{j-1}, the client equilibrium is the solution of

    a (l_j - l_{j+1}) = (1-a) g_j(b_j),   g_j(z) = |s_{j+1}-z| - |s_j-z|,   1<=j<=n-1.        (E)

g_j is non-increasing, g_j = 0 if s_j=s_{j+1}, and g_j(z)<=0 if z >= (s_j+s_{j+1})/2. (E) says that the gradient of a strictly convex function
of b vanishes, so the solution is unique; the same holds for the part of the market right (or left) of a fixed border.

*Uniform*: M=n, s_j=j-1/2. *Pairs*, n=2K: M=n, s_{2r-1}=s_{2r}=2r-1 =: y_r. In both cases **s_j+s_{j+1}=2j**, so b_j=j solves (E) and all loads are 1.
So the improvement factor of a move is just the mover's new load u. Call these positions "natural".

The mover has rank k at x; p=b_{k-1}, q=b_k, u=q-p. Let C (D) be the cost at p (at q) of using rank k-1 (rank k+1).

**Lemma 1.** C = (1-a)|x-p|+a u and D = (1-a)|x-q|+a u. Hence C>=au, D>=au, C+D>=(1+a)u. If x<=s_{k+1}<=q then u<=l_{k+1}; if p<=s_{k-1}<=x then u<=l_{k-1}.
*Proof.* Indifference at p and q; |x-p|+|x-q|>=q-p. If x<=s_{k+1}<=q, then (1-a)(q-x)+au=(1-a)(q-s_{k+1})+a l_{k+1}, so l_{k+1}-u=B(s_{k+1}-x)>=0. []

**Lemma 2.** Let M=n and s_j+s_{j+1}<=2j for k+1<=j<=n-1. If b_k>=k then l_{k+1}<=1.
Mirror: if s_j+s_{j+1}>=2j for 1<=j<=k-2 and b_{k-1}<=k-1 then l_{k-1}<=1.
*Proof.* Suppose l_{k+1}>1, so b_{k+1}>k+1. If l_j>1 and b_j>j (j<=n-1), then b_j is right of the midpoint of s_j,s_{j+1}, so g_j(b_j)<=0,
l_{j+1}>=l_j>1, b_{j+1}>j+1. At the end b_n>n, impossible. []

**Lemma 3 (uniform).** Right of border q=k+t, |t|<=1/2, let m=n-k>=1 facilities stand at natural positions. Then D=(1+a)/2 - S_m t with
S_1=1, S_{m+1}=1-a^2/(1+S_m). S_m decreases in m and S_m>=1-a^2.
*Proof.* Let the next border be k+1+e. Cost there from the left (1+a)/2+e-at, from the right (induction) (1+a)/2-S_m e, so e=at/(1+S_m), |e|<=|t|<=1/2
(so all absolute values have the assumed signs). D=(1-a)(1/2-t)+a(1+e-t)=(1+a)/2-t+ae. For m=1, e=0 (wall). []

**Theorem 1.** Uniform placement, n>=2. Every move of every facility gives u <= 1+(1-a)/(2(a+S_{n-1})). Equality: facility 1 at x = its new border
(and facility n by symmetry). Facilities 2..n-1 stay strictly below.
*Proof.* Put h=(1-a)/2, w=u-1. By reflection the mover i gets rank k<=i. Ranks <k and >i are natural, ranks k<j<=i sit at s_j-1, so sums s_j+s_{j+1}<=2j.
Write p=k-1+s, q=k+t (s=0 if k=1, t=0 if k=n), w=t-s. Assume w>0.
1. *t<=0.* Then s<0, k>1. If p<s_{k-1} (<=x), Lemmas 1 and 2 give u<=l_{k-1}<=1, impossible. So -1/2<=s<0 and by Lemma 3 mirrored C=(1+a)/2-S_{k-1}|s|.
   C>=a(1+w) gives aw<=h-S_{k-1}|s|, and w<=|s|, so w<=h/(a+S_{k-1})<=h/(a+S_{n-1}); strict unless k=n (then i=n).
2. *t>0 and (k<i or q>s_{k+1}).* If k<i then s_{k+1}=k-1/2<q. So x<=s_{k+1}<=q, and Lemmas 1, 2 give u<=1, impossible.
3. *t>0, k=i, q<=s_{k+1}.* So 0<t<=1/2 and D=(1+a)/2-S_{n-i}t. If s<0: as in 1, s>=-1/2, and C+D=1+a-S_{i-1}|s|-S_{n-i}t<1+a contradicts C+D>=(1+a)u.
   So s>=0, w<=t, and D>=a(1+w) gives w<=h/(a+S_{n-i})<=h/(a+S_{n-1}); strict unless i=1.
Equality: i=1, t=h/(a+S_{n-1}), x=q=1+t. As a+S_{n-1}>=1+a-a^2>=1, t<=h<1/2, so x lies between facility 2's position and the wall, (E) holds, and by uniqueness this is the equilibrium. []

**Lemma 4 (pairs).** T_1=1-a/2, T_{m+1}=f(T_m), f(T)=1-a/2-(a^2/4)/(1-a/2+T). T_m decreases, T_m>1-a.
(i) If m natural pairs stand right of q=2j+t, |t|<=1 (first pair at 2j+1), then D=1-T_m t.
(ii) If a single stands at y, then m natural pairs, then the wall, and q=y-S, 0<=S<=1, then D=a+W_m S, with W_0=1, W_m=1-a^2/(1+T_m).
*Proof.* (i) Next border between pairs 2j+2+e; the two loads of a pair are equal, 1+(e-t)/2. Equal costs: 1+(1-a/2)e-at/2=1-T_m e, so e=(a/2)t/(1-a/2+T_m), |e|<=|t|.
D=(1-a)(1-t)+a(1+(e-t)/2). (ii) Border y+1+e: 1+e+aS=1-T_m e, e=-aS/(1+T_m), D=(1-a)S+a(1+S+e). f is increasing and f(T)>=(1-a)/(1-a/2)>1-a for T>0. []

**Theorem 2.** Pairs, n=2K>=4. Every move of every facility gives u <= 1+(1-a)(1-T)/(a+2T), T=T_{K-1}. Equality: facility 1 or 2 at x = its new border b_2
(and n-1 or n by symmetry). All other pairs stay strictly below.
*Proof.* Let H(W,T)=(1-a)(W-T)/(T+aW+TW). For 0<T<W it is strictly increasing in W (derivative has the sign of T(1+a+T)) and strictly decreasing in T.
A member of pair r moves; by reflection x<=y_r. Say x in [y_a',y_{a'+1}] with 0<=a'<=r-1, y_0:=0. Its rank is k=2a'+1 and s_{k+1}=y_{a'+1}=k. Ranks <k natural;
ranks k<j<=2r hold old facility j-1 (position <= natural); the rest natural. Write p=2a'-P, q=k-S, w=u-1=P-S; assume w>0.
1. *S<=0.* x<=s_{k+1}<=q, so u<=l_{k+1}<=1 by Lemmas 1, 2. Impossible.
2. *S>0.* Then P>0, so a'>=1. If P>1 then p<s_{k-1}<=x and u<=l_{k-1}<=1, impossible. So 0<S<P<=1 and C=1-T_{a'}P (Lemma 4(i) mirrored).
3. *Claim: D<=a+W_{K-a'-1}S.* If a'=r-1 this is Lemma 4(ii). If a'<r-1, compare with system II, where pair a'+1 is the broken one (single at y_{a'+1}, all ranks >=k+1 natural), same q.
   By Lemma 4 its borders are b_j=j+e_j with -S<=e_j<=0. Let primes denote the true system. If l'_{k+1}>l_{k+1}, then b'_j>b_j and l'_j>l_j for all j>=k+1 by induction,
   because g'_j(b'_j)<=g'_j(b_j)<=g_j(b_j); this contradicts b'_n=b_n. The last inequality: j>=2r: g'_j=g_j. j even, j<2r: ranks j,j+1 are a true pair, g'_j=0, while
   g_j(b_j)=-2e_j>=0. j odd, j<2r: g_j=0, ranks j,j+1 stand at j-2 and j, so g'_j(b_j)=-2-2e_j<=0. So l'_{k+1}<=l_{k+1}, D<=D_II.
4. With T=T_{a'}, W=W_{K-a'-1}: C>=a(1+w) gives aw<=1-a-TP. C+D>=(1+a)(1+w) gives WS-TP>=(1+a)w, i.e. (W-T)P>=(1+a+W)w. So W>T, and eliminating P,
   w<=H(W,T)<=H(1,T_{K-1}), as W<=1 and a'<=K-1. Equality needs W=1, i.e. a'=K-1, r=K: the end pair.
Equality for facility 2 (mirror picture): P=(1-a)/(T+a(1-T)/(2+a)) <1 since T>1-a, w=P(1-T)/(2+a), S=P-w>=0, x=q=2+P, p=1+S. All equations (E) hold, so this is the equilibrium. []

**Closed forms** (solutions of the two recurrences; one characteristic root each, as expected).
Uniform, cosh(mu)=1/a:  factor = 1+(1-a)/(2(a+sqrt(1-a^2) coth((n-1)mu))), increasing in n, limit 1+(1-a)/(2(a+sqrt(1-a^2))) < 3/2.
Pairs, z=((1+c)/(1-c))^2, c=sqrt(1-a): T_m=c(z^m+1)/(z^m-1), factor = 1+(1-a)(1-T_{K-1})/(a+2T_{K-1}), increasing in n,
limit 1+c^2(1-c)/(1+2c-c^2), whose maximum over a is 1.078842 at a=0.594649 (c root of c^3-4c^2-c+2). So **the paired placement is a 1.0789-approximate equilibrium for every even n>=4 and every alpha**.
The continued-fraction formulas printed in Theorems 4 and 6 equal these exactly in all cases tried (paperform.py, n=4..20).

## Odd n: the counterexample
Paper's placement for n=2k-1: s_{2i-1}=s_{2i}=(2i-1)/(2k), facility s_{k+1} left out (their Figure 3, n=7: single at 5/8). For n=11 (k=6), in twelfths:
1,1,3,3,5,5,**7**,9,9,11,11. The single is right of the centre: three pairs left of it, two right of it. A single loosens the clients near it, and this helps the nearer end pair more.
Exact values (each facility at its own new border):

| alpha | facility 2 moves to | factor | facility 10 moves to | factor |
|---|---|---|---|---|
| 1/2 | 10447/47080 | 14253769/13223595 = 1.0779042 | 109519/141432 | 58278295/53791304 = **1.0834148** |
| 9/10 | 78727/413896 | 251573478571/240200145955 = 1.0473494 | 101578653/126471560 | 63734584614391/60781346435080 = **1.0485879** |
| 1/100 | | 1.0024812654 | | **1.0024874219** |
| 99/100 | | 1.0074308903 | | **1.0074545785** |

So facilities 1 and 2 do not have the highest improvement factor. For n<=10 the conjecture is proved in the paper (and held in the scan), so n=11 is smallest.

**Every n=4m+3 with m>=2 and every alpha.** End pair, then e pairs, the single, m' pairs. Right of the end pair D=1+K_e-t_e t for 0<=t<=1, with t_0=W_{m'}, K_0=a+W_{m'}-1,
t_{j+1}=f(t_j), K_{j+1}=(a/2)K_j/(1-a/2+t_j) (same computation as Lemma 4). By induction 0<=K_j<=t_j-(1-a), so the new border 2+t, t=(2+2K-a-a^2)/(a+2t_e), has t<=1 and is valid.
New load (1+t+a)/2, old load 1+K/(2-a+2t_e). Left end: e=m, m'=m. Right end: e=m-1, m'=m+1. With z as above and Y=z^m, the difference (right factor minus left factor) is a
quotient of polynomials in z, Y; after z=1+u, Y=z^2(1+v) every factor has coefficients of one sign, and the overall sign is plus (litfail.py, sympy; output in litfail_out.txt).
So right > left for all z>1, Y>=z^2, i.e. all m>=2. For m=1 (n=7) the left end wins, which is why n<=10 did not show it. The gap shrinks quickly with n.

**Consequence.** None for Theorems 4 and 6. For odd n one must take the better of the two ends. At n=11 the worst case over alpha is then about 1.0866 (alpha near 0.60), not 1.0810 from facility 2. The paper's "about 1.08" for n>=10 still stands.
