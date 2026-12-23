import json
from ato4 import M
ex={'E5':([[3,2,1],[1,1,1]],[3,3],[10.,2.],[20.,5.,80.],[5.,5.],[2.,.2,.2],[9,7]),
'E6':([[2,1],[5,2]],[2,3],[1.,10.],[5.,20.],[.2,5.],[1.,2.],[12,10]),
'E7_BD':([[1,1],[2,3]],[2,2],[3.,5.],[80.,40.],[.2,1.],[.1,1.],[10,10]),
'E8_ABC':([[1,1,2],[1,2,1]],[4,2],[3.,5.],[100.,40.,20.],[.2,5.],[.1,.5,.1],[10,10]),
'E9_noDelta':([[2,1,3]],[2],[5.],[80.,5.,60.],[1.],[1.,2.,1.],[30])}
out={}
for k,v in ex.items():
    P=M(*v); a,V,g,D=P.solve(set(),set()); R=P.rec(a); out[k]=[[bool(z) for z in r] for r in a]; g0,gl,_,st=P.best(P.deltas(),400)
    print(k,g,'LBLR',gl,st,'gap%% %.4f'%(100*(gl/g0-1)),'rec',len(R),'max',[max(P.S[z][i] for z in R) for i in range(P.m)])
json.dump(out,open('start.json','w'))
