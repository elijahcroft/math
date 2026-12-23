# attempts at "several scales add up": nested lattices, each lower class weighs less than one voter of the class above
from allq import report
for cl,li in [([(16,4096),(16,128),(16,4),(3,1)],[1,2,3]),
              ([(40,6400),(40,80),(79,1)],[1,2]),
              ([(30,9000),(60,100),(99,1)],[1,2]),
              ([(24,5000),(24,5001),(48,50),(49,1)],[2,3]),
              ([(20,8000),(10,4000),(10,2000),(10,1000),(10,500),(100,3),(100,1)],[5,6]),
              ([(12,20000),(24,600),(48,10),(9,1)],[1,2,3])]:
    report(str(cl),cl,li,qs=(0.25,0.5),win=cl[0][1])
