// Independent check of Jaksic Conj 2.1: integers only (all probabilities as integer weights, no discounting), forward enumeration by explicit recursion on x.
// periods 0..T-1. D[t] = [[demand,weight],...] with common total W. cap[t] = known capacity (number) or [[cap,weight],...] random, seen at the start of period t.
// value scaled by the product of the weights of the remaining periods, so everything is an exact BigInt.
function model(h,b,D,cap){const T=D.length,tot=a=>a.reduce((s,z)=>s+BigInt(z[1]),0n);const m=new Map();
 const capW=t=>Array.isArray(cap[t])?tot(cap[t]):1n;
 const scale=t=>{let s=1n;for(let k=t;k<T;k++)s*=tot(D[k])*(k>t?capW(k):1n);return s};
 // J(t,y) scaled by scale(t)
 function J(t,y){const key=t+"|"+y;if(m.has(key))return m.get(key);let v=0n;const rest=t+1<T?scale(t+1)*capW(t+1):1n;
  for(const [d,w] of D[t]){const net=y-d;let c=BigInt(net>=0?h*net:-b*net)*rest;
   if(t+1<T){const cs=Array.isArray(cap[t+1])?cap[t+1]:[[cap[t+1],1]];for(const [q,u] of cs){let best=null;for(let z=0;z<=q;z++){const g=J(t+1,net+z);if(best===null||g<best)best=g}c+=BigInt(u)*best}}
   v+=BigInt(w)*c}
  m.set(key,v);return v}
 return {J,scale}}
function base(h,b,D,cap,hi){const M=model(h,b,D,cap);let best=null,arg=[];for(let y=-3;y<=hi;y++){const v=M.J(0,y);if(best===null||v<best){best=v;arg=[y]}else if(v===best)arg.push(y)}
 return {arg,val:best+"/"+M.scale(0)}}
module.exports={base,model};
if(require.main===module){
 const show=(name,h,b,D,mk,hi)=>{console.log(name);for(const q of mk.list){const r=base(h,b,D,[null,...q,...(mk.tail||[])],hi);console.log("  capacities",JSON.stringify(q),"minimisers",JSON.stringify(r.arg),"cost",r.val)}};
 show("W1 (hand-checkable)",1,2,[[[0,4],[10,1]],[[0,1]],[[2,1]]],{list:[[1,1],[0,1],[1,0]]},14);
 const D=[[6,8],[0,1],[2,4]]; show("W2 stationary demand",1,10,[D,D,D],{list:[[4,4],[2,4],[4,2]]},24);
}
