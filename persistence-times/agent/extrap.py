import json,glob,numpy as np
from mpmath import mp,mpf,matrix,lu_solve,log
mp.dps=30
ref={(1,3):0.285994652067,(2,3):0.281268447552,(1,10):1.045418760286,(2,10):1.019488085554}
D={}
for fn in glob.glob('q_*.txt'):
    for ln in open(fn):
        r=json.loads(ln)
        if r['converged']: D.setdefault((r['m'],int(r['beta'])),{})[r['N']]=mpf(r['lnTau'])
for key,d in sorted(D.items()):
    Ns=sorted(d); print('m,beta=',key,'N up to',Ns[-1],' WKB/formula:',ref[key], ' formula A for this beta:',ref[(1,key[1])])
    two=[N for N in Ns if N%10==0]
    print('  raw slope of ln tau (last two N): %.6f'%float((d[Ns[-1]]-d[Ns[-2]])/(Ns[-1]-Ns[-2])),
          ' with +0.5 ln N: %.6f'%float((d[Ns[-1]]-d[Ns[-2]]+(log(Ns[-1])-log(Ns[-2]))/2)/(Ns[-1]-Ns[-2])))
    for k in (3,4,5,6):
        for off in (0,1):
            P=Ns[len(Ns)-k-off:len(Ns)-off]
            M=matrix(k,k);b=matrix(k,1)
            for i,N in enumerate(P):
                for j in range(k): M[i,j]=mpf(N)**(1-j)
                b[i]=d[N]+log(N)/2
            s=lu_solve(M,b); print('   %d-term fit, N=%s..%s: slope %.8f'%(k,P[0],P[-1],float(s[0])))
    # free log exponent
    P=Ns[-5:];M=matrix(5,5);b=matrix(5,1)
    for i,N in enumerate(P):
        for j,v in enumerate((mpf(N),mpf(1),log(N),1/mpf(N),1/mpf(N)**2)): M[i,j]=v
        b[i]=d[N]
    s=lu_solve(M,b); print('   free log power: slope %.6f, power of N %.4f'%(float(s[0]),float(s[2])))
