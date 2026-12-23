import sys; sys.path.insert(0,'code')
from tum1 import run
for mb,K in ((0.1,20),(0.1,30),(.5,4.5),(.5,5),(.5,8),(.75,4),(.75,8),(.9,20)):
    kap=K*(1-mb)/mb; lo,hi=mb,1-1e-9
    if run(mb,kap,mb)[0]>0: print(mb,K,'pulled: no pushed orbit'); continue
    for _ in range(26):
        mid=(lo+hi)/2
        if run(mb,kap,mid)[0]>0: hi=mid
        else: lo=mid
    print(mb,K,'end value of m on the pushed orbit %.6f'%lo)
