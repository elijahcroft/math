// Every circular timetable of any length in which task i waits at most d_i is a closed walk in a finite graph.
// State: for every limit value the sorted list of remaining times r (the task must come within r steps, 1 <= r <= d).
// Start: all r = d (every valid circular word can be run from there; after one round the state is the periodic one).
// Kept: states that pass the counting test (within L steps the forced turns are at most L). Then states without
// successor or without predecessor are removed again and again; closed walks survive this.
const lim=[4,6,12,18,20,24,28,48],mult=[1,2,1,3,1,1,1,1];         // limits 4,6,6,12,18,18,18,20,24,28,48
const pos=[];lim.forEach((d,g)=>{for(let k=0;k<mult[g];k++)pos.push(g);});const n=pos.length;
const HB=23,HM=(1<<HB)-1,keyTab=new Float64Array(1<<HB).fill(-1),idTab=new Int32Array(1<<HB);
const enc=r=>{let k=0;for(let i=0;i<n;i++)k=k*lim[pos[i]]+(r[i]-1);return k;};
const dec=k=>{const r=new Int32Array(n);for(let i=n-1;i>=0;i--){const d=lim[pos[i]];r[i]=k%d+1;k=Math.floor(k/d);}return r;};
const slot=k=>{let h=(Math.imul(k%4294967296|0,0x9E3779B1)^Math.imul(Math.floor(k/4294967296)+77,0x85EBCA6B))>>>0;h=(h^(h>>>15))&HM;while(keyTab[h]!==-1&&keyTab[h]!==k)h=(h+1)&HM;return h;};
const cnt=new Int32Array(97);
const ok=r=>{cnt.fill(0);for(let i=0;i<n;i++)for(let x=r[i];x<=96;x+=lim[pos[i]])cnt[x]++;let s=0;for(let L=1;L<=96;L++){s+=cnt[L];if(s>L)return false;}return true;};
let cap=4e6,states=new Float64Array(cap),ns=0;const from=new Int32Array(8e6),to=new Int32Array(8e6),lab=new Uint8Array(8e6);let ne=0;
const id=k=>{const h=slot(k);if(keyTab[h]===k)return idTab[h];keyTab[h]=k;idTab[h]=ns;states[ns]=k;return ns++;};
id(enc(pos.map(g=>lim[g])));
for(let s=0;s<ns;s++){const r=dec(states[s]);
  for(let i=0;i<n;i++){if(i+1<n&&pos[i+1]===pos[i])continue;        // play the task of this limit... any of the equal ones:
    const first=i-mult[pos[i]]+1;
    for(let j=first;j<=i;j++){if(j>first&&r[j]===r[j-1])continue;
      const q=[];let dead=false;for(let t=0;t<n;t++){if(t===j)q.push(lim[pos[t]]);else{if(r[t]===1){dead=true;break;}q.push(r[t]-1);}}
      if(dead)continue;const seg=q.slice(first,i+1).sort((a,b)=>a-b);for(let t=0;t<seg.length;t++)q[first+t]=seg[t];
      if(!ok(q))continue;const v=id(enc(q));from[ne]=s;to[ne]=v;lab[ne]=pos[i];ne++;}}}
console.log('states',ns,'moves',ne);
const alive=new Uint8Array(ns).fill(1);let changed=true,rounds=0;
while(changed){changed=false;rounds++;const o=new Uint8Array(ns),p=new Uint8Array(ns);for(let e=0;e<ne;e++)if(alive[from[e]]&&alive[to[e]]){o[from[e]]=1;p[to[e]]=1;}
  for(let s=0;s<ns;s++)if(alive[s]&&!(o[s]&&p[s])){alive[s]=0;changed=true;}}
let left=0;for(const a of alive)left+=a;const nx=new Map(),deg=new Map();
for(let e=0;e<ne;e++)if(alive[from[e]]&&alive[to[e]]){deg.set(from[e],(deg.get(from[e])||0)+1);nx.set(from[e],e);}
console.log('states left',left,'after',rounds,'rounds; every one has exactly one move:',[...deg.values()].every(x=>x===1)&&deg.size===left);
const seen=new Set();for(const s of nx.keys()){if(seen.has(s))continue;const c=lim.map(()=>0);let v=s,L=0;while(!seen.has(v)){seen.add(v);const e=nx.get(v);c[lab[e]]++;L++;v=to[e];}
  console.log('closed walk of length',L,'closes',v===s,'turns by limit',lim.map((d,g)=>d+':'+c[g]).join(' '));}
