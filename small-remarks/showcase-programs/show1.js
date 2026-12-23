// No-information Showcase Showdown, unlimited spins (Bayon et al. 2504.08822). F_u(x)=1-e^u(1-max(x,u)); score 0 prob p(u)=1-e^u(1-u)
const gx=[-0.9739065285171717,-0.8650633666889845,-0.6794095682990244,-0.4333953941292472,-0.14887433898163122,0.14887433898163122,0.4333953941292472,0.6794095682990244,0.8650633666889845,0.9739065285171717],gw=[0.0666713443086881,0.1494513491505806,0.219086362515982,0.2692667193099963,0.2955242247147529,0.2955242247147529,0.2692667193099963,0.219086362515982,0.1494513491505806,0.0666713443086881];
const Fu=(u,x)=>1-Math.exp(u)*(1-Math.max(x,u));
function integ(f,l,cuts){const c=[l,1,...cuts.filter(t=>t>l&&t<1)].sort((x,y)=>x-y);let s=0;for(let i=0;i+1<c.length;i++){const a=c[i],b=c[i+1];if(b-a<1e-15)continue;for(let k=0;k<10;k++)s+=f((a+b)/2+(b-a)/2*gx[k])*gw[k]*(b-a)/2}return s}
const G=(o,x)=>o.reduce((p,t)=>p*Fu(t,x),1);
// D(u): value of stopping at u minus one more spin
const D={1:(o,u,n)=>G(o,u)-integ(x=>G(o,x),u,o),2:(o,u,n)=>G(o,u)-integ(x=>G(o,x),u,o)-u/n*G(o,0)};
D[3]=(o,u,n,i)=>i===0?G(o,u)-integ(x=>G(o,x),u,o)-u*G(o,0):D[1](o,u,n);
const br=(g,o,n,i)=>{let l=0,h=1;for(let k=0;k<50;k++){const m=(l+h)/2;D[g](o,m,n,i)<0?l=m:h=m}return l};
if(require.main===module){
for(const g of[1,2,3]){const row=[];let odd=0,tot=0;for(let n=2;n<=6;n++){let ref=null;for(let q=0;q<60;q++){let v=Array.from({length:n},()=>Math.random());for(let it=0;it<80;it++)for(let i=0;i<n;i++)v[i]=br(g,v.filter((_,j)=>j!==i),n,i);if(!ref){ref=v;row.push(v.map(x=>x.toFixed(4)).join('/'))}tot++;if(v.some((x,i)=>Math.abs(x-ref[i])>1e-7))odd++}}
 console.log('Game II.'+g,row.join('  '),'| starts',tot,'other limits',odd)}
}
module.exports={Fu,integ,G,D,br};
