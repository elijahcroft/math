// Households with fixed numbers of contacts. n+1 people, person v contacts a uniformly random d_v-subset of the other n.
// For every multiset d in {0..n}^(n+1): averaged second difference D(d) = R(V) - 2 avg R(V-a) + avg R(V-a-b),
// R(U) = expected number of ordered pairs (i,j) in U, i reaching j inside U (i = j included). Double precision, sums of positive terms.
const N=+process.argv[2]||10;
const C=[];for(let i=0;i<=40;i++){C.push(new Float64Array(41));C[i][0]=1;for(let j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);}
function run(n,brute){
  const t=n+1;                                     // types 0..n
  // multisets of size k stored by rank: count vectors -> index in a Map-free table (combinatorial number system)
  const off=[];let tot=0;for(let k=0;k<=n;k++){off.push(tot);tot+=C[k+t-1][k];}
  const rank=c=>{let k=0;for(let i=0;i<t;i++)k+=c[i];let r=0,left=k;for(let i=0;i<t-1&&left>0;i++){for(let x=0;x<c[i];x++)r+=C[left-x+t-2-i][left-x];left-=c[i];}return off[k]+r;};
  const each=(k,f)=>{const c=new Int32Array(t);(function go(i,l){if(i===t-1){c[i]=l;f(c);c[i]=0;return;}for(let x=0;x<=l;x++){c[i]=x;go(i+1,l-x);}c[i]=0;})(0,k);};
  const kap=[];for(let d=0;d<=n;d++){kap.push([]);for(let b=0;b<=n;b++)kap[d].push(n-b>=d?C[n-b][d]/C[n][d]:0);}
  const G=new Float64Array(tot),T=new Float64Array(tot),seen=new Uint8Array(tot);
  for(let k=0;k<=n;k++)each(k,c=>{                 // G(M): all of M reach an extra root; T(M): mean number of people reaching the root
    const id=rank(c);if(seen[id])throw 'rank';seen[id]=1;let s=0,m=0;const e=new Int32Array(t);
    const pw=new Array(k+1);
    (function go(i,size,w){                        // sub-multiset e, w = number of ways; the escape factor is applied at the end
      if(i===t){if(size===k)return;const b=size+1;let q=w;for(let d=0;d<t;d++)for(let x=e[d];x<c[d];x++)q*=kap[d][b];if(q>0){q*=G[rank(e)];s+=q;m+=q*b;}return;}
      for(let x=0;x<=c[i];x++){e[i]=x;go(i+1,size+x,w*C[c[i]][x]);}e[i]=0;})(0,0,1);
    G[id]=1-s;T[id]=m+(1-s)*(k+1);});
  const R=c=>{let s=0;for(let i=0;i<t;i++)if(c[i]){c[i]--;s+=(c[i]+1)*T[rank(c)];c[i]++;}return s;};
  let min=1e9,arg=null,cnt=0,neg=0,zero=null,minG=1;
  for(const g of G)minG=Math.min(minG,g);
  each(n+1,c=>{cnt++;let v=R(c);const M=n+1;
    for(let a=0;a<t;a++)if(c[a]){const ca=c[a];c[a]--;v-=2*ca/M*R(c);
      for(let b=0;b<t;b++)if(c[b]){const cb=c[b];c[b]--;v+=ca*cb/(M*(M-1))*R(c);c[b]++;}c[a]++;}
    if(c[0]===M){zero=v;return;}
    if(v<=0)neg++;if(v<min){min=v;arg=Array.from(c);}
    if(brute){const w=brute(Array.from(c).flatMap((x,d)=>Array(x).fill(d)));if(Math.abs(w-v)>1e-9)throw 'brute differs '+c+' '+w+' '+v;}});
  return {n,patterns:cnt,not_positive:neg,smallest:min,at:arg.join(' '),only_zero_pattern:zero,min_probability:minG};
}
function brute(ds){                                // all target sets, reachability inside every subset with at most two people removed
  const M=ds.length,sets=ds.map((d,v)=>{const o=[];for(let s=0;s<1<<M;s++){if(s>>v&1)continue;let k=0;for(let i=0;i<M;i++)k+=s>>i&1;if(k===d)o.push(s);}return o;});
  const full=(1<<M)-1;let sum=0,num=0;const pick=Array(M);
  const reach=U=>{let r=0;for(let i=0;i<M;i++)if(U>>i&1){let s=1<<i,p=0;while(s!==p){p=s;for(let v=0;v<M;v++)if(p>>v&1)s|=pick[v]&U;}for(let v=0;v<M;v++)r+=s>>v&1;}return r;};
  (function go(v){if(v===M){num++;let x=reach(full);for(let a=0;a<M;a++){x-=2/M*reach(full&~(1<<a));for(let b=0;b<M;b++)if(b!==a)x+=reach(full&~(1<<a)&~(1<<b))/(M*(M-1));}sum+=x;return;}
    for(const s of sets[v]){pick[v]=s;go(v+1);}})(0);return sum/num;}
for(let n=1;n<=3;n++)console.log('with brute force',JSON.stringify(run(n,brute)));
for(let n=4;n<=N;n++){const a=Date.now();const r=run(n);console.log(JSON.stringify(r),((Date.now()-a)/1000).toFixed(1)+'s');}
