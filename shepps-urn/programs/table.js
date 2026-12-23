// Row DP in S=M-P for a floor at S=-b. b fixed gives G(m,p,k) for ALL states with k=S+b.  usage: node table.js P bmaxfactor out
const fs=require('fs');const P=+process.argv[2], fac=+process.argv[3]||3.2;
const top=Math.ceil(1.0*Math.sqrt(2*P)+6);
function run(b,mode,cb){ // mode 0: forced stop value 0 at S=-b ; mode 1: value b at S=-b (unrestricted game, truncated)
  const w=b+top+2; let a=new Float64Array(w); // index S+b, row P-1 -> updated in place: new[S] uses old[S+1] and new[S-1]
  for(let q=0;q<=P;q++){ // row P=q
    const s0=Math.max(-b,-q);
    if(q===0){a.fill(0); }
    else { let prev;
      if(s0===-b&&q>=b&&!(q===b&&false)){ a[0]=mode?b:0; prev=a[0]; }
      else { a[s0+b]= q; prev=q; } // M=0: V=q
      for(let S=s0+1;S<=top;S++){ const M=q+S,N=M+q; const x=(-S+q*a[S+b+1]+M*prev)/N; prev=x>0?x:0; a[S+b]=prev; if(x<=0){ for(let T=S+1;T<=top&&a[T+b]!==0;T++)a[T+b]=0; break;} }
    }
    if(q)cb(q,a);
  }}
// unrestricted
const beta=new Int32Array(P+1),v=new Float64Array(P+1),neg=new Float64Array(P+1);
let b0=Math.ceil(6*Math.sqrt(2*P));
let old=new Float64Array(b0+top+2);
run(b0,1,(q,a)=>{let S=0;while(a[S+b0]>0)S++; const d=S-1; if(d>=0){beta[q]=q+d; v[q]=a[d+b0];} else {beta[q]=q-1;v[q]=0;}
  // margin on the other side: (S,q): inner = (-S + q*V(S+1,q-1)+M*V(S-1,q))/N, V(S+1,q-1)=0 there
  const M=q+S; neg[q]=(-S+M*a[S-1+b0])/(M+q); });
const kst=new Int32Array(P+1); let left=0; for(let p=1;p<=P;p++) if(v[p]>0)left++;
const bmax=Math.ceil(fac*Math.sqrt(2*P)); const gmin=new Float64Array(P+1);
for(let b=1;b<=bmax&&left>0;b++){ run(b,0,(q,a)=>{ if(kst[q]||!(v[q]>0))return; const d=beta[q]-q; if(a[d+b]>0){kst[q]=d+b;gmin[q]=a[d+b];left--;} }); }
let out='p beta v neg k g\n'; for(let p=1;p<=P;p++)out+=[p,beta[p],v[p],neg[p],kst[p],gmin[p]].join(' ')+'\n'; fs.writeFileSync(process.argv[4]||'table.txt',out);
let mv=1e9,mn=1e9,mg=1e9; for(let p=2;p<=P;p++){if(v[p]>0)mv=Math.min(mv,v[p]);mn=Math.min(mn,-neg[p]);if(kst[p])mg=Math.min(mg,gmin[p]);}
console.log('left without k:',left,'smallest v',mv,'closest non-member margin',mn,'smallest positive G',mg);
let w=0;for(let p=2;p<=P;p++){const c=kst[p]/Math.sqrt(2*p);if(c>w){w=c;console.log('record p',p,'d',beta[p]-p,'v',v[p].toExponential(3),'k',kst[p],'k/sqrt(2p)',c.toFixed(4),'/sqrt(ln p)',(c/Math.sqrt(Math.log(p))).toFixed(3),'paper c(p)',Math.sqrt(1.4758+0.5*Math.log(p)).toFixed(3));}}
