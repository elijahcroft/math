// Wide float scan (all movers, all target gaps, exact event tracing inside each gap in double precision).
const EPS=1e-11;
function tri(m,D,a,r0,r1){const c=new Float64Array(m),x0=new Float64Array(m),x1=new Float64Array(m);
 for(let j=0;j<m;j++){const den=D[j]-(j?a*c[j-1]:0);c[j]=a/den;x0[j]=(r0[j]+(j?a*x0[j-1]:0))/den;x1[j]=(r1[j]+(j?a*x1[j-1]:0))/den;}
 for(let j=m-2;j>=0;j--){x0[j]+=c[j]*x0[j+1];x1[j]+=c[j]*x1[j+1];}return [x0,x1];}
function lin(P,X,st,a,M){const n=P.length,m=n-1,D=new Float64Array(m),r0=new Float64Array(m),r1=new Float64Array(m);
 for(let j=0;j<m;j++){if(st[j]===0){D[j]=2;r0[j]=(1-a)*(P[j]+P[j+1]);r1[j]=(1-a)*(X[j]+X[j+1]);}
  else{D[j]=2*a;const s=st[j]===-1?1:-1;r0[j]=s*(1-a)*(P[j+1]-P[j]);r1[j]=s*(1-a)*(X[j+1]-X[j]);}
  if(j===m-1)r0[j]+=a*M;}
 return tri(m,D,a,r0,r1);}
function equil(s,a,M,X0){const n=s.length,X=X0||new Array(n).fill(0),Z=new Array(n).fill(0);let st=[];
 for(let j=0;j<n-1;j++)st.push(s[j+1]-s[j]<1e-14?-1:0);
 for(let it=0;it<3000;it++){const b=lin(s,Z,st,a,M)[0];let ch=[];
  for(let j=0;j<n-1;j++){if(s[j+1]-s[j]<1e-14)continue;
   let w=st[j];if(st[j]===0){if(b[j]<s[j]-EPS)w=-1;else if(b[j]>s[j+1]+EPS)w=1;}
   else if(st[j]===-1){if(b[j]>s[j]+EPS)w=0;}else if(b[j]<s[j+1]-EPS)w=0;
   if(w!==st[j])ch.push([j,w]);}
  if(!ch.length)return [b,st];
  if(it>25)ch=ch.slice(0,1);for(const [j,w] of ch)st[j]=w;}
 throw 'noconv';}
function gapMax(o,k,a,M){const n=o.length+1,lo=k?o[k-1]:0,hi=k<n-1?o[k]:M;if(hi-lo<1e-13)return null;
 const mid=(lo+hi)/2,P=o.slice(0,k).concat([0],o.slice(k)),X=new Array(n).fill(0);X[k]=1;
 const s=o.slice(0,k).concat([mid],o.slice(k));const st0=equil(s,a,M)[1];let best=[-1,0];
 for(const dir of [1,-1]){let x=mid,st=st0.slice(),g=0;
  for(;;){if(++g>300)throw 'trace';const [b0,b1]=lin(P,X,st,a,M);let end=dir>0?hi:lo,ev=null;
   for(let j=0;j<n-1;j++){if(Math.abs(P[j]-P[j+1])<1e-14&&X[j]===X[j+1])continue;
    const cons=st[j]===0?[[b0[j]-P[j],b1[j]-X[j],-1],[P[j+1]-b0[j],X[j+1]-b1[j],1]]:st[j]===-1?[[P[j]-b0[j],X[j]-b1[j],0]]:[[b0[j]-P[j+1],b1[j]-X[j+1],0]];
    for(const [c0,c1,to] of cons)if(c1*dir<-1e-13){const xe=-c0/c1;if((xe-end)*dir<0){end=xe;ev=[j,to];}}}
   if((end-x)*dir<0)end=x;
   for(const y of [x,end]){const u=(k<n-1?b0[k]+b1[k]*y:M)-(k?b0[k-1]+b1[k-1]*y:0);if(u>best[0])best=[u,y];}
   x=end;if(!ev)break;st[ev[0]]=ev[1];}}
 return best;}
function loads(b,M){const n=b.length+1,L=[];for(let i=0;i<n;i++)L.push((i<n-1?b[i]:M)-(i?b[i-1]:0));return L;}
function unif(n){return [Array.from({length:n},(_,i)=>i+0.5),n];}
function pairs(n){const N=n%2?n+1:n,k=N/2,s=[];for(let j=1;j<=N;j++)s.push(2*Math.ceil(j/2)-1);if(n%2)s.splice(k,1);return [s,N];}
function table(s,M,a){const n=s.length,L=loads(equil(s,a,M)[0],M),T=[];
 for(let i=0;i<n;i++){if(i&&s[i]===s[i-1]){T.push(T[i-1]);continue;}
  const o=s.slice(0,i).concat(s.slice(i+1));let b=[-1];
  for(let k=0;k<n;k++){const r=gapMax(o,k,a,M);if(r&&r[0]/L[i]>b[0])b=[r[0]/L[i],k,r[1],r[0],L[i]];}T.push(b);}
 return T;}
module.exports={equil,gapMax,loads,unif,pairs,table};
if(require.main===module){
 const n0=+process.argv[2],n1=+process.argv[3],al=[1e-3,1e-2,.05,.1,.2,.3,.4,.5,.6,.7,.8,.9,.95,.98,.99,.997,.999,.9999];
 for(let n=n0;n<=n1;n++){let out=[];
  for(const a of al){let [s,M]=unif(n);const mu=arccosh(1/a),S=Math.sqrt(1-a*a);
   let T=table(s,M,a),mx=Math.max(...T.map(t=>t[0])),end=T[0][0],oth=Math.max(...T.slice(1,n-1).map(t=>t[0]));
   const cf=1+(1-a)/(2*(a+S/Math.tanh((n-1)*mu)));
   if(mx>end+1e-11||Math.abs(end-cf)>1e-9)out.push(`C1? a=${a} max-end=${mx-end} end-formula=${end-cf}`);
   [s,M]=pairs(n);T=table(s,M,a);mx=Math.max(...T.map(t=>t[0]));
   const left=Math.max(T[0][0],T[1][0]),right=Math.max(T[n-1][0],T[n-2][0]);
   if(mx>Math.max(left,right)+1e-11)out.push(`REPAIRED C2 FAILS a=${a} ${mx} ${left} ${right}`);
   if(mx>left+1e-11)out.push(`lit a=${a} right-left=${(right-left).toExponential(2)}`);
   if(n%2===0){const sg=Math.sqrt(1-a),c=(2-a)/(2*sg),nu=.5*Math.log((c+1)/(c-1)),tau=sg/Math.tanh((n/2-1)*nu),cf2=1+(1-a)*(1-tau)/(a+2*tau);
    if(Math.abs(cf2-left)>1e-9)out.push(`formula2 a=${a} ${cf2} ${left}`);}
  }
  console.log(n,out.length?out.join(' | '):'both hold');}
}
function arccosh(x){return Math.log(x+Math.sqrt(x*x-1));}
