# Checks the two sequences directly from the definition (no search).
import re
c=[180,120,120,90,45,45,40,24,24,12,12]
def show(name,w):
    T=len(w); D=[]
    for i in range(11):
        p=[t for t in range(T) if w[t]==i]; D.append(max(((p[(j+1)%len(p)]-p[j])%T or T) for j in range(len(p))))
    print(name,"T",T,"copies",[w.count(i) for i in range(11)],"D",D,"value",max(a*b for a,b in zip(c,D)))
nums=lambda s:[int(x) for x in re.findall(r'\d+',s.split('[')[-1].split(']')[0])]
show("optimal     ",nums([l for l in open('r11.txt') if l.startswith('non') and 'YES' in l][0]))
show("best monotone",nums(open('w765.txt').read()))
