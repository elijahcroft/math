from check import *
# firm m hops just left of firm m-1: scan the places near there finely
for n,gs in ((4,(F(80,10),F(840,100),F(847,100),F(848,100),F(9))),(6,(F(298,10),F(2988,100),F(2989,100),F(30))),(8,(F(677,10),F(6777,100),F(68)))):
    m=n//2
    for g in gs:
        xs=cand(n,g); base=shares(xs,g)[m-1]; rest=xs[:m-1]+xs[m:]; c=xs[m-2]; w=(F(-9),0)
        lo,hi=max(F(0),c-F(1,n)),c
        for _ in range(5):
            step=(hi-lo)/60; pts=[lo+step*i for i in range(61)]
            v=max((share_of(rest,y,g)-base,y) for y in pts); w=max(w,v); lo,hi=max(F(0),v[1]-step),min(c,v[1]+step)
        print('n',n,'g',float(g),'best gain just left of the next shop %.3e'%float(w[0]))
