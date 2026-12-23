// all D (positive, distinct, gcd 1, sorted) whose relation lattice over Q is spanned by rho (triangle type a or b) and two more integer vectors of L1 norm <= 6 
const {gcd}=require('./numeric.js');
const Z=[];for(let a=-6;a<=6;a++)for(let b=-6;b<=6;b++)for(let c=-6;c<=6;c++)for(let d=-6;d<=6;d++){const n=Math.abs(a)+Math.abs(b)+Math.abs(c)+Math.abs(d);if(n>0&&n<=6)Z.push([a,b,c,d]);}
function run(type){ // a: D=(x,2x,y,w); b: D=(x,y,x+y,w)
 const P=new Map();for(const z of Z){let p=type==='a'?[z[0]+2*z[1],z[2],z[3]]:[z[0]+z[2],z[1]+z[2],z[3]];let g=Math.abs(p.reduce(gcd));if(!g)continue;p=p.map(x=>x/g);const f=p.find(x=>x!==0);if(f<0)p=p.map(x=>-x);P.set(p.join(),p);}
 const L=[...P.values()];const out=new Map();
 for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){const a=L[i],b=L[j];let c=[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];const g=Math.abs(c.reduce(gcd));if(!g)continue;c=c.map(x=>x/g);
  let D=type==='a'?[c[0],2*c[0],c[1],c[2]]:[c[0],c[1],c[0]+c[1],c[2]];D=D.map(Math.abs).sort((x,y)=>x-y);if(D[0]===0||D[0]===D[1]||D[1]===D[2]||D[2]===D[3])continue;out.set(D.join(),D);}
 return {planes:L,Ds:[...out.values()]};}
module.exports={run};
if(require.main===module){for(const t of ['a','b']){const r=run(t);console.log(t,'projected vectors',r.planes.length,'distinct D',r.Ds.length,'max',Math.max(...r.Ds.map(D=>D[3])));}
 const all=new Map();for(const t of ['a','b'])for(const D of run(t).Ds)all.set(D.join(),D);console.log('union',all.size);}
