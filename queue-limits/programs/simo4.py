from fractions import Fraction as F
from simo2 import ms
def run(name,w2,ratio,R,rates,N=9):
    print(name,'R =',R,' selfish threshold',int(R))
    for l in rates:
        m,S=ms(N,1,[(1-w2,1,ratio*l),(w2,1,l)])
        f=[R*S[n][0]-S[n][1] for n in range(N+1)];b=max(f);no=[n for n in range(N+1) if f[n]==b]
        print('  long-gap rate',l,'best threshold',no,'gain per arrival',[str(f[n]) if n<3 and name=='A' else round(float(f[n]),6) for n in range(1,int(R)+1)],'m2 =',m[2] if name=='A' else float(m[2]))
run('A',F(1,10),100,F(31,10),[F(1,25),F(1,4)])
run('B',F(1,100),10000,F(32,5),[F(1,1000),F(1,16)])
