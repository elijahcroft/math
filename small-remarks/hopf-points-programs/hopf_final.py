import numpy as np
from hopf_full import *
al,K,G,B,kap,be,xi=0.04,150,375,0.015,1e4,1e-5,0.17
BG=B*G/kap; KoG=K/(G*kap)
print('BG/kappa',BG,'K/(G kappa)',KoG)
def table():
  for m in (1e-9,1e-8,1e-7,1e-6,1e-5,5e-5,1e-4,2e-4,3e-4,4e-4,5e-4,6e-4,1e-3,2e-3,3e-3,3.5e-3,4e-3,6e-3):
      p=gparams(al,K,BG,KoG,be,xi,m); c=count(p,m); print('mu %.2g'%m,'N',c[0],'e*,Fmin,Fmax',[(float('%.4g'%i[1]),i[3],i[4]) for i in c[1]],'e_crit %.4f'%c[1][0][1] if 0 else 'e_crit %.4f'%ecrit(p))
# reading V1: gammas frozen at a reference value while mu (in exp(-mu tau)) varies
import itertools
rng=np.random.default_rng(5); worst=0
from hopf_core import params
def hump(p):
    I,ec=intervals(p,1200); bad=[]
    if len(I)!=1: return ('intervals',len(I))
    b=I[0][1]; u=np.linspace(0,1,1201)[1:-1]; e=np.unique(np.concatenate([b*10**(-9*(1-u)),b*(1-(1-u)**2)])); two,w1,w2,tau,F=branch(e,p,1.0); 
    e=e[two]; L=-np.log1p(-e); w=np.concatenate([w1[two],w2[two][::-1]]); l=np.concatenate([L,L[::-1]]); th=np.concatenate([2*np.pi*(F[0][two])-w1[two]*tau[two],(2*np.pi*(F[1][two])-w2[two]*tau[two])[::-1]])
    r=[]
    for j in (0,1,2,10**6):
        g=w*l/(2*np.pi*j-th); k=int(np.argmax(g)); up=np.maximum.accumulate(g[:k+1]); dn=np.maximum.accumulate(g[::-1][:len(g)-k]); 
        r.append(max((1-g[:k+1]/up).max(),(1-g[::-1][:len(g)-k]/dn).max()))
    return max(r)
if __name__=='__main__':
    table(); print('gammas frozen:')
    for mref in (0,1e-5,1e-4,1e-3): print('  mref',mref,'largest relative dip',hump(gparams(al,K,BG,KoG,be,xi,mref)))
