# cp_fix(L_{a,b}) on the n x n board, n=a+b+1, exact (fixed orientation: no rotation), versus Conjecture 4.2 of Miller-O'Connor-Shank
from math import floor, ceil
def cpfix(a,b):
    n=a+b+1
    base=[(i,0) for i in range(a+1)]+[(0,j) for j in range(1,b+1)]   # horizontal leg a+1 cells, vertical leg b+1 cells
    P=[]
    for dx in range(n-a):
        for dy in range(n-b):
            m=0
            for x,y in base: m|=1<<((x+dx)*n+(y+dy))
            P.append(m)
    best=[len(P)+1]
    def rec(occ,cnt):
        if cnt>=best[0]: return
        free=[p for p in P if p&occ==0]
        if not free: best[0]=cnt; return
        # some chosen piece must intersect free[0] (or be it)
        f=min(free,key=lambda p: sum(1 for q in free if q&p))
        for q in free:
            if q&f: rec(occ|q,cnt+1)
    rec(0,0)
    return best[0]
def conj(a,b,d1):
    n=a+b+1
    return (n//d1)*(a+1)+ceil((n-(n//((a+1)**2+a))*((a+1)**2)-a)/(a+1))
print('a b n | exact cp_fix | Conj 4.2 as printed [(a+2)^2+a] | variant with (a+1)^2+a in both')
bad=[]
for a in range(1,5):
    for b in range(a+1,13-a):
        e=cpfix(a,b); c1=conj(a,b,(a+2)**2+a); c2=conj(a,b,(a+1)**2+a)
        flag='  <-- exceeds printed bound' if e>c1 else ''
        if e>c1: bad.append((a,b,e,c1))
        print(a,b,a+b+1,'|',e,'|',c1,'|',c2,flag+('  (exceeds variant too)' if e>c2 else ''))
print('violations of the printed bound:',bad)
