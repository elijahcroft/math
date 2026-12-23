// up to signed-permutation symmetry; resume with bigger limits; state file
const fs=require('fs');const {solve}=require('./solver.js');const {cone}=require('./cone.js');const {run}=require('./enumD.js');
const r=+process.argv[2],lim=+process.argv[3],budget=+process.argv[4];const G=cone(4,[0,1,2],r);const E=1<<16;const sf='pl_r'+r+'.json';const st=fs.existsSync(sf)?JSON.parse(fs.readFileSync(sf)):{};
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
// canonical key: rank-2 lattice in Z^4 determined by rho,p : use Plucker coordinates up to signed perms
function perms(a){if(a.length<2)return [a];const o=[];a.forEach((x,i)=>perms([...a.slice(0,i),...a.slice(i+1)]).forEach(p=>o.push([x,...p])));return o;}
const PR=perms([0,1,2,3]);
function key(type,p){const rho=type==='a'?[2,-1,0,0]:[1,1,-1,0];const z=type==='a'?[p[0],0,p[1],p[2]]:[p[0],p[1],0,p[2]];let best=null;
 for(const q of PR)for(let m=0;m<16;m++){const f=v=>q.map((i,j)=>v[i]*((m>>j)&1?-1:1));const a=f(rho),b=f(z);let P=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)P.push(a[i]*b[j]-a[j]*b[i]);const {gcd}=require('./numeric.js');const g=Math.abs(P.reduce(gcd));P=P.map(x=>x/g);const fnz=P.find(x=>x);if(fnz<0)P=P.map(x=>-x);const s=P.join();if(best===null||s<best)best=s;}return best;}
const C=new Map();let tot=0,deg=0;for(const type of ['a','b'])for(const p of run(type).planes){const c0=[[1,0,0],[0,1,0],[0,0,1]].map(e=>cross(p,e)).filter(v=>v.some(x=>x));const u=c0[0],v=c0.find(w=>cross(u,w).some(x=>x));const g3=type==='a'?[[1,0,0],[2,0,0],[0,1,0],[0,0,1]]:[[1,0,0],[0,1,0],[1,1,0],[0,0,1]];const im=g3.map(g=>dot(g,u)*E+dot(g,v));if(im.some(x=>x===0)||new Set(im.map(Math.abs)).size<4){deg++;continue;}tot++;const k=key(type,p);if(!C.has(k))C.set(k,{type,p,im});}
const t0=Date.now();let open=[];for(const [k,o] of C){const s=st[k]||(st[k]={t:0});if(s.r!==undefined)continue;if(s.t<lim&&Date.now()-t0<budget){const x=solve(G.adj,o.im,lim,0);if(x.r===-1)s.t=lim;else{s.r=x.r;s.nodes=x.nodes;s.name=o.type+o.p.join();if(x.r===1)console.log('YES',s.name);}}if(s.r===undefined)open.push(o.type+o.p.join()+':'+s.t);}
fs.writeFileSync(sf,JSON.stringify(st));console.log('r',r,'planes',tot,'degenerate',deg,'classes',C.size,'open',open.length,'ms',Date.now()-t0,open.join(' | '));
