// like solver.js but with forced initial positions; typed-array speedups
function solve2(adj,gens,limit,pre){
 const N=adj.length;const s=[];for(const g of gens){s.push(g,-g);}const M=Math.max(...gens);const isS=new Uint8Array(4*M*N>4e7?4e7:4*M*N+1);const OFF=(isS.length-1)>>1;for(const x of s)isS[x+OFF]=1;
 const used=new Uint8Array(2*M*N+3);const UO=M*N+1;
 const pos=new Int32Array(N),has=new Uint8Array(N);const dom=new Array(N).fill(null);let nodes=0;
 function assign(v,p,trail){pos[v]=p;has[v]=1;used[p+UO]=1;const A=adj[v];
  for(let k=0;k<A.length;k++){const u=A[k];if(has[u])continue;const old=dom[u];const nd=[];if(old===null){for(let i=0;i<s.length;i++){const q=p+s[i];if(!used[q+UO])nd.push(q);}}else for(let i=0;i<old.length;i++){if(isS[old[i]-p+OFF])nd.push(old[i]);}
   trail.push(u,old);dom[u]=nd;if(nd.length===0)return false;}
  for(let u=0;u<N;u++){const d=dom[u];if(d!==null&&!has[u]){for(let i=0;i<d.length;i++)if(d[i]===p){if(d.length===1)return false;const nd=d.slice();nd.splice(i,1);trail.push(u,d);dom[u]=nd;break;}}}
  return true;}
 function undo(v,p,trail){for(let i=trail.length-2;i>=0;i-=2)dom[trail[i]]=trail[i+1];has[v]=0;used[p+UO]=0;}
 function rec(done){if(done===N)return 1;if(++nodes>limit)return -1;let bv=-1,bl=1e9;for(let u=0;u<N;u++)if(!has[u]&&dom[u]!==null&&dom[u].length<bl){bl=dom[u].length;bv=u;if(bl===1)break;}
  const D=dom[bv];for(let i=0;i<D.length;i++){const p=D[i];const tr=[];if(assign(bv,p,tr)){const r=rec(done+1);if(r!==0)return r;}undo(bv,p,tr);}return 0;}
 for(const [v,p] of pre){if(dom[v]!==null&&!dom[v].includes(p))return {r:0,nodes:0};if(!assign(v,p,[]))return {r:0,nodes:0};}
 const r=rec(pre.length);return {r,nodes,pos:r===1?Array.from(pos):null};}
module.exports={solve2};
