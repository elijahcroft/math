// Second, separately written exhaustive search (JavaScript): is there a maximal free packing of a x b rectangles
// (both orientations) on an n x n board using at most K pieces?  usage: node clumsy2.js a b n K
const [a,b,n,K]=process.argv.slice(2).map(Number);
const pl=[];
const dims=(a===b)?[[a,b]]:[[a,b],[b,a]];
for(const [w,h] of dims) for(let x=0;x+w<=n;x++) for(let y=0;y+h<=n;y++) pl.push({x,y,w,h});
const N=pl.length;
function overlap(p,q){return p.x<q.x+q.w&&q.x<p.x+p.w&&p.y<q.y+q.h&&q.y<p.y+p.h;}
// independent: no single placement can overlap both
function far(p,q){const gx=Math.max(q.x-(p.x+p.w),p.x-(q.x+q.w));const gy=Math.max(q.y-(p.y+p.h),p.y-(q.y+q.h));
  const L=Math.max(a,b); return gx>=L-1||gy>=L-1;}
const ov=[];for(let i=0;i<N;i++){ov.push([]);for(let j=0;j<N;j++) if(overlap(pl[i],pl[j])) ov[i].push(j);}
const order=[...Array(N).keys()].sort((i,j)=>ov[i].length-ov[j].length);
const blocked=new Int32Array(N); // number of chosen pieces overlapping placement i
let nodes=0,found=null;const chosen=[];
function rec(k){
  nodes++; if(found) return;
  // free slots
  let first=-1; const ind=[];
  for(const i of order){ if(blocked[i]===0){ if(first<0) first=i; let ok=true; for(const j of ind){ if(!far(pl[i],pl[j])){ok=false;break;} } if(ok) ind.push(i); } }
  if(first<0){found=chosen.slice();return;}
  if(ind.length>k) return;
  for(const q of ov[first]){ if(blocked[q]!==0) continue;
    for(const t of ov[q]) blocked[t]++; chosen.push(q);
    rec(k-1);
    chosen.pop(); for(const t of ov[q]) blocked[t]--;
    if(found) return; }
}
rec(K);
console.log(`a=${a} b=${b} board=${n} K=${K} placements=${N} nodes=${nodes} ->`, found?('FOUND '+JSON.stringify(found.map(i=>pl[i]))):'NO maximal packing with at most K pieces');
