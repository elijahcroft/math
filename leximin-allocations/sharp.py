from check import *
for h in (2,3,5):
    for K in (1,2,4,6):
        c=2*h-1; d=[h]*K+[c]; E,D,_,_=check(d,[[0]]*(K+1),[c]); print("c",c,"K",K,"E",E,"D",D,"E/D",float(E/D),"formula",Fr(K*h+c,K+1))
