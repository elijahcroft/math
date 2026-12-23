// Independent check. usage: node check2.js Tlo Thi maxSolutionsPerT c1 c2 ... (integer weights) -- V = target value; limits: gap*c_i <= V
// Enumerates ALL circular words (up to rotation putting one copy of symbol 0 at position 0, and up to renaming equal-weight symbols)
// with c_i*gap <= V for all i, of each length T, and prints the set of count vectors.
// Method: go through positions; the only pruning is (1) a symbol whose deadline is now must be placed, no two deadlines collide (Hall on next deadlines),
// (2) waste budget: sum over all gaps of (V - c_i*gap) equals V*T - T*sum(c) for a full circular word, every term >= 0.
const a=process.argv.slice(2).map(Number); const [Tlo,Thi,V]=a; const c=a.slice(3); const n=c.length; const C=c.reduce((x,y)=>x+y,0);
const lim=c.map(x=>Math.floor(V/x));
let nodes=0;
function run(T){
  const budget=T*(V-C); const res=new Map(); let sols=0; const first=new Array(n).fill(-1), last=new Array(n).fill(-1), cnt=new Array(n).fill(0); const word=new Array(T); const need=new Int32Array(T);
  if(budget<0) return {sols,res};
  function place(i,t){ word[t]=i; }
  function rec(t,waste){
    nodes++;
    if(t===T){ let w=waste; for(let i=0;i<n;i++){ if(cnt[i]===0) return; const g=T+first[i]-last[i]; if(g>lim[i]) return; w+=V-c[i]*g; }
      if(w!==budget) throw new Error("budget identity broken");
      sols++; const k=cnt.join(","); if(!res.has(k)) res.set(k,[0,word.join(" ")]); res.get(k)[0]++; return; }
    // deadlines of next copies (absolute position); unseen symbols must be seen by lim-1 (gap from last copy before 0 is at most lim)
    const dl=[]; for(let i=0;i<n;i++) dl.push(cnt[i]?last[i]+lim[i]:lim[i]-1);
    // Hall: number of deadlines <= h must be <= h-t+1 (deadlines >= T that can be met by the wrap copy are ignored)
    const s=dl.filter(x=>x<T).sort((x,y)=>x-y); for(let j=0;j<s.length;j++) if(s[j]<t+j) return;
    // (3) Hall on ALL future deadlines: symbol i needs a copy by dl_i, dl_i+lim, dl_i+2lim, ...
    need.fill(0,t,T); for(let i=0;i<n;i++) for(let h=dl[i];h<T;h+=lim[i]) need[h]++; let acc=0; for(let h=t;h<T;h++){ acc+=need[h]; if(acc>h-t+1) return; }
    for(let i=0;i<n;i++){
      if(cnt[i]===0){ let twin=false; for(let j=0;j<i;j++) if(c[j]===c[i]&&cnt[j]===0){twin=true;break;} if(twin) continue; if(t>lim[i]-1) continue;
        first[i]=last[i]=t; cnt[i]=1; word[t]=i; rec(t+1,waste); cnt[i]=0; first[i]=last[i]=-1; }
      else { const g=t-last[i]; if(g>lim[i]) return; const w=waste+V-c[i]*g; if(w>budget) continue; const ol=last[i]; last[i]=t; cnt[i]++; word[t]=i; rec(t+1,w); last[i]=ol; cnt[i]--; }
    }
  }
  first[0]=last[0]=0; cnt[0]=1; word[0]=0; rec(1,0); return {sols,res};
}
const t0=Date.now();
for(let T=Tlo;T<=Thi;T++){ const need=lim.reduce((s,d)=>s+Math.ceil(T/d),0); if(need>T) { continue; }
  const b=nodes; const {sols,res}=run(T); console.log(`T=${T} min copies ${need} solutions=${sols} nodes=${nodes-b} ${((Date.now()-t0)/1000).toFixed(1)}s`);
  for(const [k,v] of res){ const m=k.split(",").map(Number); let mono=true; for(let i=1;i<n;i++) if(m[i]>m[i-1]&&c[i]<c[i-1]) mono=false; console.log(`   counts ${k}  x${v[0]}  ${mono?"monotone (after sorting equal weights?)":"NOT monotone"}  e.g. ${v[1].slice(0,400)}`); } }
console.log("done lengths",Tlo,"..",Thi);
