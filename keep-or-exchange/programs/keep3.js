// independent check from the definition: payoff of player 1 with threshold t against symmetric a*, by counting on a grid-free formula:
// each final score has density f_t(x)= t + (x>=t). Win prob = int f_t(x) prod F_a(x) dx, with F_a(x)=int_0^x f_a. Composite Gauss-Legendre (exact for these degrees)
const gx=[-0.9739065285171717,-0.8650633666889845,-0.6794095682990244,-0.4333953941292472,-0.14887433898163122,0.14887433898163122,0.4333953941292472,0.6794095682990244,0.8650633666889845,0.9739065285171717],gw=[0.0666713443086881,0.1494513491505806,0.219086362515982,0.2692667193099963,0.2955242247147529,0.2955242247147529,0.2692667193099963,0.219086362515982,0.1494513491505806,0.0666713443086881];
const Fa=(a,x)=>a*x+Math.max(x-a,0);
function W(t,oth){const c=[0,1,t,...oth].sort((x,y)=>x-y);let s=0;for(let i=0;i+1<c.length;i++){const l=c[i],h=c[i+1];if(h-l<1e-15)continue;for(let k=0;k<10;k++){const x=(l+h)/2+(h-l)/2*gx[k];let v=t+(x>=t?1:0);for(const a of oth)v*=Fa(a,x);s+=v*gw[k]*(h-l)/2}}return s}
const root=n=>{let l=0,h=1;for(let i=0;i<200;i++){const m=(l+h)/2;(n-1)*m**(2*n-2)*(1+m)+m**(2*n-2)<1?l=m:h=m}return l};
for(const n of[2,3,4,5,8]){const a=root(n),o=Array(n-1).fill(a);let best=-1,bt=0;for(let i=0;i<=20000;i++){const w=W(i/20000,o);if(w>best){best=w;bt=i/20000}}
 let alt=0;for(let k=0;k<=2*n-3;k++)alt+=(-a)**k;console.log(n,'a*',a.toFixed(6),'value',W(a,o).toFixed(9),'1/n',(1/n).toFixed(9),'grid best reply',bt,'(n-1)a^(2n-2)-sum(-a)^k',((n-1)*a**(2*n-2)-alt).toExponential(1))}
// asymmetric search: iterate best replies from many random starts, report limits different from symmetric
let odd=0,tot=0;for(let q=0;q<300;q++){const n=2+q%5,a=root(n);let v=Array.from({length:n},()=>Math.random());
 for(let it=0;it<60;it++)for(let i=0;i<n;i++){const o=v.filter((_,j)=>j!==i);let l=0,h=1;const I=W(0,o)===0?0:0;/*int G*/let G=x=>o.reduce((p,b)=>p*Fa(b,x),1);const mean=W(1,o);for(let k=0;k<45;k++){const m=(l+h)/2;G(m)<mean?l=m:h=m}v[i]=l}
 tot++;if(v.some(x=>Math.abs(x-a)>1e-6))odd++}
console.log('random starts',tot,'ending elsewhere',odd);
