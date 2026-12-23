// Test of lemma (L'): root 0, b=1 sure. W order of clients: u in (0,1), l <0, r >=1.
// v = min( [F(U sorted, W\U) - F(W)]/sum p_u ,  min_{j>=1} [F(W with sure b at slot j) - F(b W)] ). Lemma says v<=0 always. search for v>0.
// usage: node lp1.js m seconds seed [slotmode any|adj]
const m=+process.argv[2],T=(+process.argv[3]||20)*1000;let sd=+process.argv[4]||1;const sm=process.argv[5]||'any';
function R(){sd=(sd+0x6D2B79F5)|0;let t=Math.imul(sd^(sd>>>15),1|sd);t=(t+Math.imul(t^(t>>>7),61|t))^t;return((t^(t>>>14))>>>0)/4294967296;}
function cost(X,Q){const n=X.length;let c=0,S=0;for(let j=n-1;j>=0;j--){const W=Q[j]*(1+S);let z=1;for(let i=j-1;i>=0&&z>0;i--){c+=W*z*Q[i]*Math.abs(X[i]-X[j]);z*=1-Q[i];}c+=W*z*Math.abs(X[j]);S+=Q[j];}return c;}
function val(s){const X=s.X,Q=s.Q;const I=[...Array(m).keys()];const U=I.filter(i=>X[i]>0&&X[i]<1);if(!U.length)return -9;
  const G=U.slice().sort((i,j)=>X[i]-X[j]).concat(I.filter(i=>!(X[i]>0&&X[i]<1)));let pu=0;for(const i of U)pu+=Q[i];
  let v=(cost(G.map(i=>X[i]),G.map(i=>Q[i]))-cost(X,Q))/pu;
  const ins=j=>{const A=X.slice(),B=Q.slice();A.splice(j,0,1);B.splice(j,0,1);return cost(A,B);};const c0=ins(0);
  let sl=[];if(sm=='adj'){const t=new Set();for(const u of U){if(u>0)t.add(u);t.add(u+1);}sl=[...t];}else for(let j=1;j<=m;j++)sl.push(j);
  for(const j of sl)v=Math.min(v,ins(j)-c0);return v;}
function rx(t){return t=='u'?R():t=='r'?1+(R()<.3?0:Math.exp(5*R()-3)):-Math.exp(7*R()-4);}
function gen(){const X=[],Q=[];let nu=0;for(let i=0;i<m;i++){const u=R(),t=u<.45?'u':u<.8?'l':'r';if(t=='u')nu++;X.push(rx(t));Q.push(R()<.25?1:R()<.5?R():Math.exp(-5*R()));}if(nu<2)return gen();return{X,Q};}
const t0=Date.now();let best=-9,rec,st=0,pos=0;
while(Date.now()-t0<T){st++;let s=gen(),g=val(s),h=.8;for(let k=0;k<600;k++){const t={X:s.X.slice(),Q:s.Q.slice()},i=Math.floor(R()*m),u=R();
  if(u<.5){const f=t.X[i];if(f>0&&f<1){const y=R()<.5?f*Math.exp(h*(R()-.5)):1-(1-f)*Math.exp(h*(R()-.5));if(y>0&&y<1)t.X[i]=y;}else if(f>=1)t.X[i]=1+(f-1)*Math.exp(h*(R()-.5));else t.X[i]=f*Math.exp(h*(R()-.5));}
  else if(u<.9)t.Q[i]=Math.max(1e-3,Math.min(1,R()<.5?t.Q[i]*Math.exp(h*(R()-.5)):1-(1-t.Q[i])*Math.exp(h*(R()-.5))));
  else{const j=Math.floor(R()*m);[t.X[i],t.X[j]]=[t.X[j],t.X[i]];[t.Q[i],t.Q[j]]=[t.Q[j],t.Q[i]];}
  const e=val(t);if(e>g){s=t;g=e;}if(k%150==149)h*=.5;}
  if(g>1e-9){pos++;console.log('POS',g,JSON.stringify(s));}
  if(g>best){best=g;rec=JSON.stringify({X:s.X.map(v=>+v.toFixed(4)),Q:s.Q.map(v=>+v.toFixed(4))});}}
console.log('m',m,sm,'starts',st,'positive',pos,'best',best,rec);
