// transfer support: exact E over all bicolorations with p of n leaves; all unrooted binary tree shapes
// phi = min over edges min(H, n-H); TS = 1 - phi/(p-1).  numbers: total phi as integers
const N=+process.argv[2]||12;
// rooted shapes canonical strings by size
const R=[null,['L']];
function rooted(n){ if(R[n])return R[n]; const o=[]; for(let i=1;i<=n>>1;i++){const A=rooted(i),B=rooted(n-i); if(i*2===n){for(let a=0;a<A.length;a++)for(let b=a;b<A.length;b++)o.push('('+A[a]+A[b]+')');} else for(const a of A)for(const b of B)o.push('('+a+b+')');} return R[n]=o;}
function parse(s){let p=0;function g(){if(s[p]==='L'){p++;return 'L';}p++;const a=g(),b=g();p++;return [a,b];}return g();}
function str(t){return t==='L'?'L':(()=>{let a=str(t[0]),b=str(t[1]);if(a.length>b.length||(a.length===b.length&&a>b))[a,b]=[b,a];return '('+a+b+')';})();}
// unrooted canonical: root at a leaf -> rooted tree with n-1 leaves; min string over all leaves
function reroots(t){ // returns canonical strings of tree seen from each leaf (t = subtree hanging off leaf 0)
  const out=[str(t)]; (function rec(s,up){ if(s==='L'){out.push(str(up));return;} rec(s[0],[s[1],up]); rec(s[1],[s[0],up]); })(t,'L'); return out;}
function unrooted(n){const seen=new Map();for(const s of rooted(n-1)){const t=parse(s);const c=reroots(t).sort()[0];if(!seen.has(c))seen.set(c,t);}return [...seen.entries()];}
function pc(x){x-=(x>>>1)&0x55555555;x=(x&0x33333333)+((x>>>2)&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
function clades(t){const c=[];let k=1;(function r(s){if(s==='L'){const m=1<<(k++);c.push(m);return m;}const m=r(s[0])|r(s[1]);c.push(m);return m;})(t);return c;} // leaf 0 = root leaf; clade of all others = pendant edge of leaf 0
for(let n=5;n<=N;n++){
  const T=unrooted(n), cat=reroots(parse((()=>{let s='(LL)';for(let i=3;i<n;i++)s='(L'+s+')';return s;})())).sort()[0];
  const pm=n>>1; let res=[]; let bad1=0,ex1=null;
  const cols=[]; for(let p=2;p<=pm;p++)cols[p]=[]; for(let m=0;m<(1<<n);m++){const q=pc(m); if(q>=2&&q<=pm)cols[q].push(m);}
  for(const [c,t] of T){const E=clades(t); const mean=[];
    for(let p=2;p<=pm;p++){let S=0;for(const m of cols[p]){let b=n;for(const e of E){const h=pc(m^e);if(h<b)b=h;if(n-h<b)b=n-h;if(!b)break;}S+=b;} mean[p]=1-S/cols[p].length/(p-1);}
    let mx=Math.max(...mean.slice(2)); if(mean[pm]<mx-1e-12){bad1++; if(!ex1)ex1=[c,mean.slice(2).map(x=>+x.toFixed(4)).join(' ')];}
    res.push([mean[pm],c]);}
  res.sort((a,b)=>b[0]-a[0]); const ci=res.findIndex(r=>r[1]===cat);
  console.log('n',n,'shapes',T.length,'| conj1 fails for',bad1,ex1?ex1.join('  '):'','| conj2: caterpillar rank',ci+1,'val',res[ci][0].toFixed(5),'top',res[0][0].toFixed(5),res[0][1],'low',res[res.length-1][0].toFixed(5));
}
