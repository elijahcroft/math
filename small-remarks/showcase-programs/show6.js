const {Fu,integ,G,D}=require('./show1.js');const p=u=>1-Math.exp(u)*(1-u);
// (1) every line of the uniqueness proofs, random thresholds b<a and random others
let c=0,bad=0;for(let q=0;q<20000;q++){const n=2+q%6;let [b,a]=[Math.random(),Math.random()].sort((x,y)=>x-y);if(a-b<1e-3||b<1e-3||a>0.999)continue;const o=Array.from({length:n-2},()=>0.02+0.96*Math.random());c++;
 const P=x=>G(o,x),e=1e-10;
 const IB=integ(x=>Fu(b,x)*P(x),a,o),IA=integ(x=>Fu(a,x)*P(x),a,o),M=integ(P,b,[a,...o])-integ(P,a,o);
 if(IA/p(a)<IB/Fu(b,a)-e)bad++;                                   // ratio lemma
 if(M<(a-b)*P(b)-e)bad++;
 // identities for D of the two players (games 1,2)
 const dB1=D[1]([a,...o],b,n),dA1=D[1]([b,...o],a,n);
 if(Math.abs(dB1-(p(a)*P(b)-p(a)*M-IA))>1e-9||Math.abs(dA1-(Fu(b,a)*P(a)-IB))>1e-9)bad++;
 // conclusion: D_B/p(a) <= D_A/F_b(a) - (P(a)-P(b)) - M  (game 1), strictly smaller
 if(dB1/p(a)>dA1/Fu(b,a)-(P(a)-P(b))-M+1e-9)bad++;
 const dB2=D[2]([a,...o],b,n),dA2=D[2]([b,...o],a,n);
 if(dB2/p(a)>dA2/Fu(b,a)-(P(a)-P(b))-(a-b)*(1-1/n)*P(0)+1e-9)bad++;
 // game 3: advantage player has the LOWER threshold b, a normal player the higher a  -> excluded
 const dAdv=D[3]([a,...o],b,n,0),dN=D[1]([b,...o],a,n);
 if(dAdv/p(a)>dN/Fu(b,a)-(P(a)-P(b))-M-b*P(0)+1e-9)bad++;}
console.log('uniqueness steps: instances',c,'violations',bad);
// (2) Conjecture 1: alpha_n, beta_n of Game II.3
const lg=Math.log;function sol(n){// solve by nested bisection: for given y (normal), x=adv from (b); then sign of (a). use logs scaled by p(y)^(n-1)
 const Fr=(y,x)=>(1-Math.exp(y)*(1-x))/p(y);
 const adv=y=>{let l=y,h=1;for(let k=0;k<70;k++){const x=(l+h)/2;const r=Fr(y,x);// F^{n-1} - e^-y(1-F^n)/n - x p^{n-1}, divided by F^{n-1}
   const F=1-Math.exp(y)*(1-x);const v=1-Math.exp(-y)*(Math.exp(-(n-1)*lg(F))-F)/n-x*Math.exp(-(n-1)*lg(r));v<0?l=x:h=x}return (l+h)/2};
 const g=y=>{const x=adv(y);// (a): p(x)p(y)^{n-2} - int_y^1 F_x F_y^{n-2}; integral = p(x)*A + int_x^1 (1-e^x s)(1-e^y s)^{n-2}
   const ey=Math.exp(y),ex=Math.exp(x),Fx=1-ey*(1-x),py=p(y),L=n-2;const q=Math.exp(-L*lg(py));// everything / p(y)^{L}
   const I0=(l,h)=>(Math.exp((L+1)*lg(h)+(-L*lg(py)))-Math.exp((L+1)*lg(l)-L*lg(py)))/((L+1)*ey);
   // int_x^1 F_x F_y^L dt, with w=F_y: 1-ex*s, s=(1-w)/ey
   const c1=1-ex/ey,c2=ex/ey;const J=(k,l,h)=>(Math.exp((L+k)*lg(h)-L*lg(py))-Math.exp((L+k)*lg(l)-L*lg(py)))/((L+k)*ey);
   return p(x)-p(x)*J(1,py,Fx)-(c1*J(1,Fx,1)+c2*J(2,Fx,1))};
 let l=0.3,h=0.99999999;for(let k=0;k<70;k++){const y=(l+h)/2;{const w=g(y);(w<0||!Number.isFinite(w))?l=y:h=y}}const y=(l+h)/2;return [adv(y),y]}
let pa=0,pb=0,viol=0;const show=[];for(let n=2;n<=3000;n++){const [a,b]=sol(n);if(!(a>pa&&b>pb&&b>0.31&&a<0.9999999)){viol++;if(viol<4)console.log('check',n,a,b)}pa=a;pb=b;if([2,3,4,10,100,1000,3000].includes(n))show.push([n,a.toFixed(5),b.toFixed(5)])}
console.log('Conjecture 1, n=2..3000 (floating point): violations',viol,JSON.stringify(show));
