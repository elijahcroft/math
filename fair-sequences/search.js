// All circular words of length T in which every symbol i occurs and the distance between consecutive copies is at most d[i].
// Own search: slot by slot; prunes with (a) total copies = T, so sum(m_i - T/d_i) is known (waste budget), (b) a demand count over the next slots.
const d=JSON.parse(process.argv[2]), Tlo=+process.argv[3], Thi=+process.argv[4], n=d.length;
function lcm(a,b){let x=a,y=b;while(y){[x,y]=[y,x%y];}return a/x*b;}
const U=d.reduce(lcm,1), u=d.map(x=>U/x);                               // waste of a gap g of symbol i: U - g*u[i] (in units 1/U)
function search(T){
  let need=0; for(const x of d) need+=Math.ceil(T/x); if(need>T) return null;
  const budget0=T*U-u.reduce((a,x)=>a+x*T,0); if(budget0<0) return null;
  const last=new Int32Array(n).fill(-1), first=new Int32Array(n).fill(-1), cnt=new Int32Array(n), word=new Int32Array(T);
  let nodes=0, sols=0; const types=new Map(); let example=null;
  const H=2*Math.max(...d);
  const diff=new Int32Array(4*H+8);
  function demandOK(t){                                                // slots t, t+1, ...: copies due by t+h must fit into h+1 slots
    const hmax=Math.min(H, T-1-t);
    diff.fill(0,0,hmax+2);
    for(let i=0;i<n;i++){ let dl=(last[i]<0? d[i]-1 : last[i]+d[i])-t; if(dl<0) return false; for(;dl<=hmax;dl+=d[i]) diff[dl]++; }
    let s=0; for(let h=0;h<=hmax;h++){ s+=diff[h]; if(s>h+1) return false; }
    return true;
  }
  function rec(t,budget){
    nodes++;
    if(t===T){
      for(let i=0;i<n;i++){ if(first[i]<0) return; const g=T+first[i]-last[i]; if(g>d[i]) return; budget-=U-g*u[i]; }
      if(budget!==0) throw new Error('budget '+budget);
      sols++; const k=cnt.join(','); types.set(k,(types.get(k)||0)+1); if(!example) example=Array.from(word); return;
    }
    if(!demandOK(t)) return;
    let forced=-1; for(let i=0;i<n;i++){ const dl=last[i]<0? d[i]-1:last[i]+d[i]; if(dl===t){ if(forced>=0) return; forced=i; } }
    for(let i=0;i<n;i++){
      if(forced>=0&&i!==forced) continue;
      if(last[i]<0){ let skip=false; for(let j=0;j<i;j++) if(d[j]===d[i]&&first[j]<0) {skip=true;break;} if(skip) continue;      // equal limits: first copies in order
        first[i]=t; last[i]=t; cnt[i]++; word[t]=i; rec(t+1,budget); first[i]=-1; last[i]=-1; cnt[i]--; }
      else { const w=U-(t-last[i])*u[i]; if(w>budget) continue; const o=last[i]; last[i]=t; cnt[i]++; word[t]=i; rec(t+1,budget-w); last[i]=o; cnt[i]--; }
    }
  }
  first[0]=0; last[0]=0; cnt[0]=1; word[0]=0; rec(1,budget0);            // symbol 0 (alone with its limit) at position 0
  return {T,nodes,sols,types:[...types],example};
}
for(let T=Tlo;T<=Thi;T++){ const t0=Date.now(); const r=search(T); if(r) console.log('T',T,'nodes',r.nodes,'words',r.sols,JSON.stringify(r.types),((Date.now()-t0)/1000).toFixed(1)+'s', r.example&&Thi===Tlo?JSON.stringify(r.example):''); }
