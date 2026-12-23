// cone graph G_P for k generic sums: vertices v in Z^k, sum v =1, v = 1_P mod 2 (label x = v.t/2), v ~ 2e_i - v.
// ball radius r around the shortest odd cycle vertices |v|_1 = |P|. Embed in Cay(Z^n; gens).
function cone(k,P,r){const start=[];const m=P.length;
 // vertices with entries +-1 on P with sum 1
 const rec=(i,v)=>{if(i===m){if(v.reduce((a,b)=>a+b,0)===1)start.push(v.slice());return;}for(const s of [1,-1]){v[P[i]]=s;rec(i+1,v);}v[P[i]]=0;};
 rec(0,new Array(k).fill(0));
 const id=new Map(),V=[],dist=[];for(const v of start){id.set(v.join(),V.length);V.push(v);dist.push(0);}
 for(let q=0;q<V.length;q++){if(dist[q]===r)continue;for(let i=0;i<k;i++){const w=V[q].map(x=>-x);w[i]+=2;const key=w.join();if(key===V[q].join())continue;if(!id.has(key)){id.set(key,V.length);V.push(w);dist.push(dist[q]+1);}}}
 const adj=V.map(v=>{const a=[];for(let i=0;i<k;i++){const w=v.map(x=>-x);w[i]+=2;const j=id.get(w.join());if(j!==undefined&&w.join()!==v.join())a.push(j);}return a;});
 return {V,adj,dist,nstart:start.length};}
function embedZ(adj,gens,limit,maxTime){const B=64,n=gens[0].length;const enc=g=>g.reduce((a,x)=>a*4096+x,0);
 const s=[];for(const g of gens){const e=enc(g);s.push(e,-e);}const Sset=new Set(s);const N=adj.length;const pos=new Array(N).fill(null),used=new Set();let nodes=0;const t0=Date.now();let best=0;
 const cnt=new Array(N).fill(0);
 function cand(v){const as=[];for(const u of adj[v])if(pos[u]!==null)as.push(pos[u]);if(!as.length)return null;const r=[];for(const d of s){const p=as[0]+d;if(used.has(p))continue;let ok=true;for(let j=1;j<as.length;j++)if(!Sset.has(p-as[j])){ok=false;break;}if(ok)r.push(p);}return r;}
 let maxd=0;
 function rec(done){if(done===N)return 1;nodes++;if(nodes>limit||((nodes&1023)===0&&Date.now()-t0>maxTime))return -1;if(done>maxd)maxd=done;let b=null,bv=-1;
  for(let v=0;v<N;v++)if(pos[v]===null){const r=cand(v);if(r===null)continue;if(r.length===0)return 0;if(b===null||r.length<b.length){b=r;bv=v;if(r.length===1)break;}}
  for(const p of b){pos[bv]=p;used.add(p);const r=rec(done+1);if(r!==0)return r;pos[bv]=null;used.delete(p);}return 0;}
 pos[0]=0;used.add(0);const r=rec(1);return {r,nodes,maxd,N,ms:Date.now()-t0,pos:r===1?pos.map(p=>{const c=[];for(let i=0;i<n;i++){let m=((p%4096)+4096+2048)%4096-2048;c.push(m);p=(p-m)/4096;}return c.reverse();}):null};}
module.exports={cone,embedZ};
if(require.main===module){const k=+process.argv[2],P=process.argv[3].split(',').map(Number),r=+process.argv[4],typ=process.argv[5],T=+(process.argv[6]||50000);
 const n=k-1;const gens=[];for(let i=0;i<n;i++){const g=new Array(n).fill(0);g[i]=1;gens.push(g);}const g=new Array(n).fill(0);if(typ==='a')g[0]=2;else{g[0]=1;g[1]=1;}gens.push(g);
 const G=cone(k,P,r);const res=embedZ(G.adj,gens,1e9,T);console.log('k',k,'P',P.join(),'r',r,typ,'verts',res.N,'result',res.r,'nodes',res.nodes,'deepest',res.maxd,'ms',res.ms);
 if(res.r===1&&process.argv[7])G.V.forEach((v,i)=>console.log(v.join(),'->',res.pos[i].join()));}
