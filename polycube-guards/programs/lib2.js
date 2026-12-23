// larger polycubes: masks as two 32-bit halves; optional "hidden leaves": a leaf of unknown position hanging on cube b,
// counted as covered only if a guard touches or equals b (true for every actual position of the leaf).
const L=require('./lib.js');
function build(cells,hidden){const n=cells.length,N=n+hidden.length;const set=new Set(cells.map(v=>L.enc(...v)));
 const of=[];const lo=[0,0,0],hi=[0,0,0];
 for(let x=0;x<n;x++){let a=0,b=0;const X=cells[x];
  for(let c=0;c<n;c++){const C=cells[c];
   for(let i=0;i<3;i++){const d=C[i]-X[i];if(d>=2){lo[i]=X[i]+1;hi[i]=C[i];}else if(d<=-2){lo[i]=C[i];hi[i]=X[i]-1;}else lo[i]=hi[i]=C[i];}
   let ok=true;for(let i=lo[0];ok&&i<=hi[0];i++)for(let j=lo[1];ok&&j<=hi[1];j++)for(let k=lo[2];k<=hi[2];k++)if(!set.has(L.enc(i,j,k))){ok=false;break;}
   if(ok){if(c<32)a|=1<<c;else b|=1<<(c-32);}}
  hidden.forEach((h,q)=>{if(Math.max(Math.abs(h[0]-X[0]),Math.abs(h[1]-X[1]),Math.abs(h[2]-X[2]))<=1){const c=n+q;if(c<32)a|=1<<c;else b|=1<<(c-32);}});
  of.push([a,b]);}
 return {n,N,of};}
const pop=v=>{v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return(((v+(v>>>4))&0xF0F0F0F)*0x1010101)>>>24;};
function cover(cells,hidden,k,budget){const {n,N,of}=build(cells,hidden);if(N>64)throw 'too big';
 // drop dominated guards
 const G=[];for(let i=0;i<n;i++){let dom=false;for(let j=0;j<n&&!dom;j++)if(i!==j&&(of[i][0]&~of[j][0])===0&&(of[i][1]&~of[j][1])===0&&((of[i][0]!==of[j][0]||of[i][1]!==of[j][1])||j<i))dom=true;if(!dom)G.push(i);}
 const by=[];for(let c=0;c<N;c++)by.push(G.filter(x=>c<32?of[x][0]>>>c&1:of[x][1]>>>(c-32)&1));
 const order=[...Array(N).keys()].sort((a,b)=>by[a].length-by[b].length);
 // packing bound: elements with pairwise disjoint coverer sets
 let nodes=0;const maxc=Math.max(...G.map(x=>pop(of[x][0])+pop(of[x][1])));
 function lb(a,b){let used=new Set(),r=0;for(const c of order)if(c<32?a>>>c&1:b>>>(c-32)&1){let ok=true;for(const x of by[c])if(used.has(x)){ok=false;break;}if(ok){r++;for(const x of by[c])used.add(x);}}return r;}
 function rec(a,b,k,g){if(!a&&!b)return g;if(k===0)return null;if(++nodes>(budget||1e9))throw 'budget';
  if(lb(a,b)>k)return null;
  let pick=-1;for(const c of order)if(c<32?a>>>c&1:b>>>(c-32)&1){pick=c;break;}
  for(const x of by[pick]){const r=rec(a&~of[x][0],b&~of[x][1],k-1,[...g,x]);if(r)return r;}return null;}
 const fa=N>=32?-1:(1<<N)-1,fb=N>32?(N===64?-1:(1<<(N-32))-1):0;
 return rec(fa,fb,k,[]);}
function gamma(cells,hidden){let k=1;for(;;k++)if(cover(cells,hidden||[],k))return k;}
module.exports={build,cover,gamma};
