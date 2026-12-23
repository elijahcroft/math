// D-type (N2,b). If a class network M has R(M)=R(N2)|X-b: is R(N2) covered by two attachment positions of b in M? If not, find three pairwise incompatible b-triples.
const fs=require('fs');const g=require('./gen.js');const nmax=+process.argv[2]||7;
function permsBy(n,f){const used=new Array(n).fill(false),o=[];(function r(){if(o.length===n)return f(o);for(let i=0;i<n;i++)if(!used[i]){used[i]=true;o.push(i);if(r())return true;o.pop();used[i]=false;}return false;})();}
const {canonT}=require('./fast.js');
function attach(M,q){ // tree-attach b above vertex q (subdivide the arc into q); q nonretic or retic arcs both
 const out=[];const p=g.parents(M);for(const u of p[q]){const N=g.clone(M);N.n++;const t=N.ch.length;N.ch.push([q,t+1],[]);N.lab.push(-1,M.n);N.ch[u][N.ch[u].indexOf(q)]=t;out.push(N);}return out;}
for(let n=5;n<=nmax;n++){const cat=new Map();for(const M of JSON.parse(fs.readFileSync('C'+(n-1)+'.json'))){const S=g.triples(M);cat.set(canonT(S,n-1).key,{M,S});}
 const st={cases:0,noM:0,cover:0,cover_eq:0,three:0,notthree:0};const types={};const exs=[];
 for(const N of JSON.parse(fs.readFileSync('C'+n+'.json'))){const T=g.triples(N);const p=g.parents(N);const ret=v=>p[v].length===2;
  for(let b=0;b<n;b++){const xb=N.lab.indexOf(b),pb=p[xb][0];if(ret(pb))continue;const e=N.ch[pb].find(c=>c!==xb);const G=p[pb][0];if(!ret(e)||G===undefined||!ret(G))continue;st.cases++;
   const m=n-1,f=x=>x>b?x-1:x;const R=new Set(),Rb=[];for(const c of T){const x=Math.floor(c/n/n),y=Math.floor(c/n)%n,z=c%n;if(x===b||y===b||z===b){Rb.push([x,y,z]);continue;}R.add((f(x)*m+f(y))*m+f(z));}
   const o=cat.get(canonT(R,m).key);if(!o){st.noM++;continue;}
   // find relabelling pi: M label -> restricted label
   let pi=null;permsBy(m,q=>{for(const c of o.S){const x=q[Math.floor(c/m/m)],y=q[Math.floor(c/m)%m],z=q[c%m];if(!R.has((Math.min(x,y)*m+Math.max(x,y))*m+z))return false;}pi=q.slice();return true;});
   const inv=x=>pi.indexOf(f(x));const code=(x,y,z)=>{const h=w=>w===b?m:inv(w);const X=h(x),Y=h(y);return (Math.min(X,Y)*n+Math.max(X,Y))*n+h(z);};
   const B=[];for(let q=0;q<o.M.ch.length;q++)for(const A of attach(o.M,q))B.push(g.triples(A));
   const need=Rb.map(t=>code(...t));let cov=false;for(let i=0;i<B.length&&!cov;i++)for(let j=i;j<B.length&&!cov;j++)if(need.every(c=>B[i].has(c)||B[j].has(c)))cov=true;if(cov){st.cover++;if(exs.length<4)exs.push(b+' '+JSON.stringify(N));continue;}
   const comp=(i,j)=>B.some(S=>S.has(need[i])&&S.has(need[j]));const K=need.length;const cm=need.map((_,i)=>need.map((_,j)=>comp(i,j)));let found=null;for(let i=0;i<K&&!found;i++)for(let j=i+1;j<K&&!found;j++)if(!cm[i][j])for(let k=j+1;k<K;k++)if(!cm[i][k]&&!cm[j][k]){found=[i,j,k];break;}
   if(found)st.three++;else st.notthree++;}}
 console.log('n',n,JSON.stringify(st));if(exs.length)console.log(exs.join('\n'));}
