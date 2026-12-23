"""Direct check from the definition: lengths, gaps, counts, value; and the density argument for optimality. No search."""
from fractions import Fraction as F
from math import lcm
def look(name,word,d,c):
    T=len(word); n=len(d); m=[]; D=[]
    for i in range(1,n+1):
        p=[t for t,x in enumerate(word) if x==i]; m.append(len(p)); D.append(max((p[(k+1)%len(p)]-p[k]-1)%T+1 for k in range(len(p))))
    assert sum(m)==T and all(x<=y for x,y in zip(D,d))
    print(name,'length',T,'\n copies',m,'\n largest gaps',D,'\n weights',c,'value',max(a*b for a,b in zip(c,D)))
    print(' weights non-increasing',all(c[i]>=c[i+1] for i in range(n-1)),' sum 1/(d-1) =',sum(F(1,x-1) for x in d),'>1:',sum(F(1,x-1) for x in d)>1)
    print(' word:',' '.join(map(str,word)))
def weave(A,B):
    L=lcm(len(A),len(B)); w=[]
    for t in range(L): w+= [A[t%len(A)],B[t%len(B)]]
    return w
# example 1: limits 6 6 8 8 12 12 14 16 18 32 ; even slots 1 2 5 1 2 6 ; odd slots 3 4 7 8 3 4 9 7 3 4 10 8 3 4 7 9
d=[6,6,8,8,12,12,14,16,18,32]; w=weave([1,2,5,1,2,6],[3,4,7,8,3,4,9,7,3,4,10,8,3,4,7,9])
L=lcm(*d); look('Example 1',w,d,[L//x for x in d]); look('Example 1, small weights',w,d,[21,21,16,16,10,10,9,8,7,4])
# example 2: limits 4 8 8 10 12 12 12 14 46 46
B=[2,3,4,8,2,3,9,4,2,3,8,2,4,3,8,2,3,4,10,2,3,8,4]
d=[4,8,8,10,12,12,12,14,46,46]; w=weave([1,5,1,6,1,7],B); L=lcm(*d); look('Example 2',w,d,[L//x for x in d]); look('Example 2, small weights',w,d,[35,17,17,14,11,11,11,10,3,3])
