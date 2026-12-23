# positive control: the same search must find the known labelling of the smaller ball B_3 (47 vertices) with differences 1,5,10,13
import verify, time
V,E=verify.ball(3); verify.V,verify.E,verify.n=V,E,len(V); A=[[] for _ in V]
for a,b in E: A[a].append(b); A[b].append(a)
verify.A=A
for D in [(1,5,10,13),(1,2,7,14),(1,2,3,14)]: print(D,verify.search(list(D),time.time()+40))
