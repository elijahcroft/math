# last cross-check of the Main Theorem as stated, exact fractions: known examples from the earlier reports
from fractions import Fraction as F
from exact2_thr import thr
for r,a,w,known in [(F(4,5),F(1,50),F(5,9),'not optimal'),(F(4,5),F(1,50),F(111,200),'not optimal'),(F(9,10),F(1,20),F(10,19),'not optimal'),
  (F(9,10),F(18,125),F(199,380),'not optimal'),(F(2),F(1,20),F(1,3),'not optimal'),(F(2),F(1,20),F(33,100),'not optimal'),(F(2),F(9,50),F(3,10),'not optimal'),
  (F(1),F(1,10),F(1,2),'optimal (Chen 1978)'),(F(1,2),F(1,10),F(1,2),'optimal (2005)')]:
    l,h,x=thr(r,a,w,300); print(r,a,w,'W(1/r) in [%.6f,%.6f]'%(l,h),'w/q=%.6f'%x,'test says','optimal' if l>=x else ('not optimal' if h<x else 'undecided'),'| known:',known)
