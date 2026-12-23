import csv,math,glob,sys
al=0.8399236756923727
rows=[]
for f in glob.glob('out_*.csv'):
    rows+=list(csv.DictReader(open(f)))
rows=[r for r in rows if r['p'].isdigit()]
seen={}
for r in rows: seen[int(r['p'])]=r
ps=sorted(seen)
print('p range',ps[0],ps[-1],'count',len(ps),'missing',[p for p in range(ps[0],ps[-1]+1) if p not in seen][:5])
print('beta not certified:',[p for p in ps if seen[p]['betaCertified']!='1'][:10],' unresolved calls:',[p for p in ps if seen[p]['unresolvedCalls']!='0'][:10])
best=0
print('records of k/sqrt(2p):  p, m, V, k, k/sqrt(2p), b=(k-(m-p))/sqrt(m+p), lhs=2b^2+2al*b-2ln b, ln(1/V), lhs-ln(1/V)')
for p in ps:
    r=seen[p]; m=int(r['m=beta(p)']); k=int(r['k']); V=float(r['Vlo']); c=k/math.sqrt(2*p)
    if c>best+1e-12:
        best=c; N=m+p; b=(k-(m-p))/math.sqrt(N); lhs=2*b*b+2*al*b-2*math.log(b)
        print(p,m,'%.3e'%V,k,'%.4f'%c,'%.4f'%b,'%.3f'%lhs,'%.3f'%math.log(1/V),'%.3f'%(lhs-math.log(1/V)))
# the law: for all p, compare lhs with ln(1/V)
import statistics
diffs=[]; 
for p in ps:
    if p<50: continue
    r=seen[p]; m=int(r['m=beta(p)']); k=int(r['k']); V=float(r['Vlo']); N=m+p; b=(k-(m-p))/math.sqrt(N)
    diffs.append((2*b*b+2*al*b-2*math.log(b)-math.log(1/V),p,V,b))
d=[x[0] for x in diffs]
print('law 2b^2+2al b-2ln b = ln(1/V)+c : c mean %.3f sd %.3f min %.3f max %.3f'%(statistics.mean(d),statistics.pstdev(d),min(d),max(d)))
# by decade of V
import collections
bins=collections.defaultdict(list)
for x in diffs: bins[int(math.floor(-math.log10(x[2])))].append(x)
for kx in sorted(bins):
    xs=bins[kx]; print(' V in 1e-%d..1e-%d: n=%d  mean c=%.3f  mean b=%.3f  min b=%.3f max b=%.3f'%(kx+1,kx,len(xs),statistics.mean(x[0] for x in xs),statistics.mean(x[3] for x in xs),min(x[3] for x in xs),max(x[3] for x in xs)))
# running max of k/sqrt(2p) and of typical (median) in blocks
blk=collections.defaultdict(list)
for p in ps:
    if p<16: continue
    blk[int(math.log2(p))].append(int(seen[p]['k'])/math.sqrt(2*p))
for kx in sorted(blk): xs=sorted(blk[kx]); print(' p in [2^%d,2^%d): n=%d min %.3f median %.3f max %.3f'%(kx,kx+1,len(xs),xs[0],xs[len(xs)//2],xs[-1]))
