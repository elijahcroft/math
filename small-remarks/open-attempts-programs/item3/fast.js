// faster canonical forms (hash refinement on two 26-bit words, then exact minimisation over the remaining classes)
const g=require('./gen.js');
const mix=(x,y)=>{let h=Math.imul(x^(y+0x9e3779b9),0x85ebca6b);h^=h>>>13;h=Math.imul(h,0xc2b2ae35);return (h^(h>>>16))>>>0;};
function refine(n,rows){ // rows: arrays of length n ; returns colours 0..c-1
 let col=new Array(n).fill(1),c=1;for(;;){const rh=rows.map(r=>{let s=0;for(let j=0;j<n;j++)s=(s+mix(mix(col[j],r[j]),77))>>>0;return s;});const sg=[];for(let k=0;k<n;k++){let s=0;for(let i=0;i<rows.length;i++)s=(s+mix(mix(rh[i],rows[i][k]),13))>>>0;sg.push(mix(col[k],s));}
  const u=[...new Set(sg)].sort((a,b)=>a-b);if(u.length===c){return {col:sg.map(s=>u.indexOf(s)),c};}c=u.length;col=sg;}}
function minimise(n,col,c,enc){const cls=Array.from({length:c},()=>[]);col.forEach((x,k)=>cls[x].push(k));let best=null,aut=0;const ord=[];(function rec(i){if(i===c){const s=enc(ord);if(best===null||s<best){best=s;aut=1;}else if(s===best)aut++;return;}const C=cls[i],used=C.map(()=>false);(function r(d){if(d===C.length){rec(i+1);return;}for(let a=0;a<C.length;a++)if(!used[a]){used[a]=true;ord.push(C[a]);r(d+1);ord.pop();used[a]=false;}})(0);})(0);return {key:best,aut};}
function canonN(N){const m=g.mu(N),n=N.n;const {col,c}=refine(n,m);return minimise(n,col,c,ord=>m.map(v=>{let s='';for(const k of ord)s+=v[k].toString(36);return s;}).sort().join('|'));}
function canonT(S,n){ // rows: for every (c, a) pair structure: use matrices T[z][x][y]
 const tr=[...S];const X=[];const M=new Uint8Array(n*n*n);for(const c of tr){const x=Math.floor(c/n/n),y=Math.floor(c/n)%n,z=c%n;M[(z*n+x)*n+y]=1;M[(z*n+y)*n+x]=1;}
 let col=new Array(n).fill(1),c=1;for(;;){const sg=[];for(let k=0;k<n;k++){let s=0;for(let x=0;x<n;x++)if(x!==k)for(let y=0;y<n;y++)if(y!==k&&y!==x){if(x<y&&M[(k*n+x)*n+y])s=(s+mix((mix(col[x],5)+mix(col[y],5))>>>0,1))>>>0;if(M[(x*n+k)*n+y])s=(s+mix(mix(col[x],col[y]),2))>>>0;}sg.push(mix(col[k],s));}const u=[...new Set(sg)].sort((a,b)=>a-b);if(u.length===c){col=sg.map(s=>u.indexOf(s));break;}c=u.length;col=sg;}
 return minimise(n,col,c,ord=>{let s='',w=0,b=0;for(let z=0;z<n;z++)for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){w=w*2+M[(ord[z]*n+ord[x])*n+ord[y]];if(++b===15){s+=String.fromCharCode(w+1);w=0;b=0;}}return s+String.fromCharCode(w+1);});}
module.exports={canonN,canonT};
