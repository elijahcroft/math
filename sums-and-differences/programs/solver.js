// Embedding solver: find injective pos: V->Z with pos[u]-pos[v] in {+-g : g in gens} for all edges. gens: distinct positive ints (or encoded vectors).
// Exhaustive backtracking, forward checking, smallest domain first. Returns {r:1 found,0 none,-1 limit}.
function solve(adj,gens,limit,start){
 const N=adj.length;const s=[];for(const g of gens){s.push(g,-g);}const L=s.length;const Sset=new Set(s);
 let mx=0;for(const g of gens)mx=Math.max(mx,Math.abs(g));
 const isS=mx<100000?(()=>{const a=new Uint8Array(2*mx+1);for(const x of s)a[x+mx]=1;return d=>d>=-mx&&d<=mx&&a[d+mx]===1;})():(d=>Sset.has(d));
 const pos=new Array(N).fill(null);const dom=new Array(N).fill(null);const front=[];let nodes=0;const used=new Set();
 let st=start;if(st===undefined){st=0;for(let i=0;i<N;i++)if(adj[i].length>adj[st].length)st=i;}
 function assign(v,p,trail){pos[v]=p;used.add(p);
  // filter frontier
  const A=adj[v];
  for(const u of A)if(pos[u]===null){const old=dom[u];let nd=[];if(old===null){for(const d of s){const q=p+d;if(!used.has(q))nd.push(q);}}else{for(const q of old)if(isS(q-p))nd.push(q);}
   trail.push(u,old);dom[u]=nd;if(nd.length===0)return false;}
  for(let u=0;u<N;u++){const d=dom[u];if(d!==null&&pos[u]===null){const i=d.indexOf(p);if(i>=0){if(d.length===1)return false;const nd=d.slice();nd.splice(i,1);trail.push(u,d);dom[u]=nd;}}}
  return true;}
 function undo(v,p,trail){for(let i=trail.length-2;i>=0;i-=2)dom[trail[i]]=trail[i+1];pos[v]=null;used.delete(p);}
 function rec(done){if(done===N)return 1;if(++nodes>limit)return -1;let bv=-1,bl=1e9;for(let u=0;u<N;u++)if(pos[u]===null&&dom[u]!==null&&dom[u].length<bl){bl=dom[u].length;bv=u;if(bl===1)break;}
  if(bv<0)throw new Error('disconnected');
  const D=dom[bv];for(const p of D){const tr=[];const ok=assign(bv,p,tr);if(ok){const r=rec(done+1);if(r!==0)return r;}undo(bv,p,tr);}return 0;}
 const tr=[];assign(st,0,tr);const r=rec(1);return {r,nodes,pos:r===1?pos.slice():null};}
module.exports={solve};
