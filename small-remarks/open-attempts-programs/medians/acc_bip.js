// n=11: random decompositions of K_{6,5} into 3 Hamiltonian paths; also random and near-bipartite unions for n=11
const {build,closure}=require('./acc_lib.js');const n=11,secs=+process.argv[2];let seed=+process.argv[3];
const rnd=m=>{seed=(Math.imul(seed,1103515245)+12345)&0x7fffffff;return Math.floor((seed>>>8)/8388608*m)%m};
function rpath(avail,tries){for(let t=0;t<tries;t++){const s=rnd(6);const a=[s];let vis=1<<s,v=s;while(a.length<n){const c=[];for(let w=0;w<n;w++)if(!(vis>>w&1)&&avail[v][w])c.push(w);if(!c.length)break;v=c[rnd(c.length)];a.push(v);vis|=1<<v}if(a.length===n)return a}return null}
const t0=Date.now();let cnt=0,bad=0,nr=0,M=0,att=0;
while(Date.now()-t0<secs*1000){att++;const av=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>(i<6)!==(j<6)));const X=[];for(let q=0;q<3;q++){const a=rpath(av,q===2?400:20);if(!a)break;X.push(a);for(let i=0;i+1<n;i++)av[a[i]][a[i+1]]=av[a[i+1]][a[i]]=false}
 if(X.length<3)continue;cnt++;const r=closure(n,X);M=r.M;if(r.rotOnly<r.M)nr++;if(r.bad.length){bad++;console.log('COUNTEREXAMPLE',JSON.stringify(X),r.bad.length)}}
console.log({attempts:att,decompositionsTested:cnt,M,bad,notRot:nr});
