// count perfect matchings with exactly 0,1 crossings; exact integer orientation; hill climbing to minimise pm1
function orient(p,q,r){return Math.sign((q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0]));}
function counts(P,cap=1){const n=P.length;const o=(a,b,c)=>orient(P[a],P[b],P[c]);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)if(o(a,b,c)===0)return null;
 const seg=[],id=[];for(let a=0;a<n;a++){id.push(new Array(n).fill(-1));}for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){id[a][b]=id[b][a]=seg.length;seg.push([a,b]);}
 const m=seg.length;const X=new Uint8Array(m*m);for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){const [a,b]=seg[i],[c,d]=seg[j];if(a===c||a===d||b===c||b===d)continue;if(o(a,b,c)!==o(a,b,d)&&o(c,d,a)!==o(c,d,b)){X[i*m+j]=X[j*m+i]=1;}}
 const res=new Array(cap+1).fill(0);const ch=[];const full=(1<<n)-1;
 function rec(mask,cr){if(mask===full){res[cr]++;return;}let a=0;while(mask>>a&1)a++;for(let b=a+1;b<n;b++)if(!(mask>>b&1)){const s=id[a][b];let c=cr;for(let k=0;k<ch.length&&c<=cap;k++)c+=X[s*m+ch[k]];if(c<=cap){ch.push(s);rec(mask|1<<a|1<<b,c);ch.pop();}}}
 rec(0,0);return res;}
module.exports={counts,orient};
if(require.main===module){const n=+process.argv[2],budget=+process.argv[3],seed=+process.argv[4];let s=seed;const rnd=()=>{s=(s*1103515245+12345)%2147483648;return s/2147483648;};
 const conv=[];for(let i=0;i<n;i++)conv.push([i*20,i*i*20]);const cc=counts(conv);console.log('convex',cc.join());
 const t0=Date.now();let best=1e9,ev=0,runs=0;const R=2000;while(Date.now()-t0<budget){runs++;let P;const mode=runs%3;if(mode===0)P=Array.from({length:n},()=>[Math.floor(rnd()*R),Math.floor(rnd()*R)]);else{P=[];for(let i=0;i<n;i++){const t=2*Math.PI*i/n+rnd()*0.3;const r=mode===1?1000:(i%3?400+300*rnd():1000);P.push([Math.round(1000+r*Math.cos(t)),Math.round(1000+r*Math.sin(t))]);}}
  let c=counts(P);if(!c||c[0]===cc[0]){continue;}let v=c[1],T=v*0.03,stale=0;let lb=v,lbP=P;while(stale<600&&Date.now()-t0<budget){const i=Math.floor(rnd()*n);const sc=[1000,300,80,20][Math.floor(rnd()*4)];const Q=P.map(p=>p.slice());Q[i][0]+=Math.round((rnd()-.5)*sc);Q[i][1]+=Math.round((rnd()-.5)*sc);const d=counts(Q);ev++;if(!d)continue;if(d[0]===cc[0])continue;const w=d[1];if(w<=v||rnd()<Math.exp((v-w)/T)){P=Q;v=w;c=d;}T*=0.997;if(v<lb){lb=v;lbP=P;stale=0;}else stale++;
   if(v<best){best=v;console.log('best',best,'pm0',c[0],'t',Date.now()-t0,JSON.stringify(P));}}}
 console.log('n',n,'best',best,'convex',cc[1],'evals',ev,'runs',runs);}
