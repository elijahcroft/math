# exact check 2, written separately: brute force over all 2^M observation vectors, directly from the model.
# Sensor k sits at location u[k]. P(Y_k=1 | X=u[k]) = PD, P(Y_k=1 | X != u[k]) = PF, sensors independent given X.
# Intruder uniform on N locations; MAP decision; P(correct) = (1/N) sum_y max_x P(y | X=x).
from fractions import Fraction
import sys
def all_partitions(m, cap):
    out=[]
    def rec(rem, mx, cur):
        if rem==0: out.append(list(cur)); return
        for part in range(1, min(rem,mx)+1):
            cur.append(part); rec(rem-part, part, cur); cur.pop()
    rec(m, cap, []); return out
def p_correct(counts, N, PD, PF):
    u=[]
    for loc,c in enumerate(counts): u += [loc]*c
    M=len(u); total=Fraction(0)
    for bits in range(1<<M):
        y=[(bits>>k)&1 for k in range(M)]
        best=Fraction(0)
        for x in range(N):
            pr=Fraction(1)
            for k in range(M):
                q = PD if u[k]==x else PF
                pr *= q if y[k]==1 else (1-q)
            if pr>best: best=pr
        total+=best
    return total/N
def majorizes(a,b):
    L=max(len(a),len(b)); a=sorted(a,reverse=True)+[0]*L; b=sorted(b,reverse=True)+[0]*L
    return all(sum(a[:i])>=sum(b[:i]) for i in range(1,L+1))
if __name__=="__main__":
    M=int(sys.argv[1]); N=int(sys.argv[2]); PD=Fraction(sys.argv[3]); PF=Fraction(sys.argv[4])
    res=[]
    for c in all_partitions(M,M):
        if len(c)<=N: res.append((p_correct(c,N,PD,PF),c))
    res.sort(reverse=True)
    print("M",M,"N",N,"PD",PD,"PF",PF)
    for pc,c in res[:3]: print("  placement",c,"P(correct)=",pc,"~",float(pc),"P(error)~",float(1-pc))
    print("  winner beats runner-up by",res[0][0]-res[1][0],">0:",res[0][0]>res[1][0])
