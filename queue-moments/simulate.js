// own simulation: two servers, first come first served, same arrivals and same random number for both service times
const [,,ld,N,seed,which]=process.argv; const P={C:[[[3,200/399],[5,180/361],[24,1/7581]],[[0,5/171],[4,18/19],[9,4/171]]],E:[[[3,3/8],[5,9/16],[9,1/16]],[[0,1/64],[4,27/32],[8,9/64]]]}[which];
let s0=(+seed*2654435761)>>>0||1,s1=0x9e3779b9^s0,s2=0x243f6a88,s3=0xb7e15162;
function r(){const t=Math.imul(s1,5);let x=Math.imul((t<<7)|(t>>>25),9)>>>0;const q=s1<<9;s2^=s0;s3^=s1;s1^=s2;s0^=s3;s2^=q;s3=(s3<<11)|(s3>>>21);return (x+0.5)/4294967296;}
for(let i=0;i<100;i++)r();
const m=P[0].reduce((a,[x,w])=>a+x*w,0),lam=2*ld/m;const [A,B]=P,a0=A[0][1],a1=a0+A[1][1],b0=B[0][1],b1=b0+B[1][1];
let u1=0,u2=0,v1=0,v2=0;const K=100,L=Math.floor(N/K);const wa=[],wb=[];
for(let k=0;k<K;k++){let sa=0,sb=0;for(let i=0;i<L;i++){const t=-Math.log(r())/lam,u=r();
 u1-=t;if(u1<0)u1=0;u2-=t;if(u2<0)u2=0;v1-=t;if(v1<0)v1=0;v2-=t;if(v2<0)v2=0;sa+=u2;sb+=v2;
 const x=u<a0?A[0][0]:u<a1?A[1][0]:A[2][0],y=u<b0?B[0][0]:u<b1?B[1][0]:B[2][0];
 u2+=x;if(u2>u1){const c=u1;u1=u2;u2=c}v2+=y;if(v2>v1){const c=v1;v1=v2;v2=c}}wa.push(sa/L);wb.push(sb/L);}
const mean=a=>a.reduce((x,y)=>x+y,0)/a.length;const d=wa.map((x,i)=>x-wb[i]),md=mean(d),se=Math.sqrt(d.reduce((x,y)=>x+(y-md)**2,0)/(K-1)/K),b=mean(wb);
console.log(JSON.stringify({which,ld:+ld,seed:+seed,F:mean(wa),D:b,pct:100*md/b,se:100*se/b}));
