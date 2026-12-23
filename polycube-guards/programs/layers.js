// E[g] = polycubes with 3g+1 cubes that the rule cannot cover with g-1 guards; DD[g] = same with 3g+2.
// Reduction: cut T_h (h = grandparent of a deepest leaf of a spanning tree); one guard h covers T_h.
// |T_h|=3 -> same excess; |T_h|=3+s -> excess drops by s. Z[g] = 3g cubes needing g (Z[2]=3 shapes, Z[g>=3] empty).
const L=require('./lib.js'),fs=require('fs');
const key=v=>L.enc(...v);
function addPieces(Q,size,need,out){ // attach h to Q, then size-1 more cubes each within tree distance 2 of h; keep if need-1 guards fail
  const c=L.fromKey(Q).map(v=>[v[0]+0,v[1]+0,v[2]+0]);const n0=c.length;const seen=new Set();
  const has=new Set(c.map(key));
  function rec(cells,depth){ // cells beyond n0 with depth array
    if(cells.length===n0+size){
      const s=cells.slice(n0).map(key).sort((a,b)=>a-b).join();if(seen.has(s))return;seen.add(s);
      if(!L.canCover(cells,need-1))out.add(L.canon(cells));return;}
    for(let i=n0;i<cells.length;i++)if(depth[i-n0]<2)for(const d of L.D){const v=cells[i],w=[v[0]+d[0],v[1]+d[1],v[2]+d[2]],k=key(w);
      if(has.has(k))continue;has.add(k);cells.push(w);depth.push(depth[i-n0]+1);rec(cells,depth);cells.pop();depth.pop();has.delete(k);}
  }
  const hs=new Set();
  for(let i=0;i<n0;i++)for(const d of L.D){const v=c[i],w=[v[0]+d[0],v[1]+d[1],v[2]+d[2]],k=key(w);if(has.has(k)||hs.has(k))continue;hs.add(k);
    has.add(k);c.push(w);rec(c,[0]);c.pop();has.delete(k);}
}
module.exports={addPieces};
if(require.main===module){
 const t0=Date.now();
 let ks=new Set([L.canon([[0,0,0]])]);const full={};
 for(let m=2;m<=8;m++){ks=L.grow(ks);full[m]=ks;}
 const sel=(m,g)=>new Set([...full[m]].filter(k=>!L.canCover(L.fromKey(k),g-1)));
 const Z={2:sel(6,2)},E={2:sel(7,2)},DD={2:sel(8,2)};
 console.log('g=2 sizes',Z[2].size,E[2].size,DD[2].size);
 const step=(src,size,need,out)=>{for(const q of src)addPieces(q,size,need,out);};
 Z[3]=new Set();step(Z[2],3,3,Z[3]);console.log('Z3 (9 cubes, 3 guards):',Z[3].size);
 for(let g=3;g<=8;g++){E[g]=new Set();step(E[g-1],3,g,E[g]);if(g===3)step(Z[2],4,3,E[3]);
  console.log(`E${g}: ${3*g+1} cubes needing ${g}:`,E[g].size,(Date.now()-t0)/1000);fs.writeFileSync(`E${g}.json`,JSON.stringify([...E[g]].map(L.fromKey)));if(!E[g].size)break;}
 fs.writeFileSync('D2.json',JSON.stringify([...DD[2]].map(L.fromKey)));fs.writeFileSync('E2.json',JSON.stringify([...E[2]].map(L.fromKey)));fs.writeFileSync('Z2.json',JSON.stringify([...Z[2]].map(L.fromKey)));
}
