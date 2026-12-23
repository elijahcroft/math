// B_r, D list; triangle placed as 0,a,a+b with a<=b, {a,b,a+b} in D (WLOG by S3 symmetry and reflection)
const {solve2}=require('./solver2.js');const {cone}=require('./cone.js');const {run}=require('./enumD.js');const fs=require('fs');
const r=+process.argv[2],lim=+process.argv[3],budget=+process.argv[4],Mmin=+process.argv[5],sf='v_r'+r+'.json';
const st=fs.existsSync(sf)?JSON.parse(fs.readFileSync(sf)):{};const G=cone(4,[0,1,2],r);const all=new Map();for(const t of ['a','b'])for(const D of run(t).Ds)all.set(D.join(),D);
const Ds=[...all.values()].filter(D=>D[3]>=Mmin).sort((a,b)=>b[3]-a[3]);const t0=Date.now();let open=[],untried=0,tot=0;
for(const D of Ds){const k=D.join();const s=st[k]||(st[k]={t:0});if(s.r!==undefined)continue;if(s.t<lim){if(Date.now()-t0>budget){untried++;open.push(k);continue;}
  let res=0,nodes=0;for(const a of D)for(const b of D)if(a<=b&&D.includes(a+b)){const x=solve2(G.adj,D,lim,[[0,0],[1,a],[2,a+b]]);nodes+=x.nodes;if(x.r===1){res=1;console.log('YES',k,x.pos.join());break;}if(x.r===-1){res=-1;break;}}
  tot+=nodes;if(res===-1)s.t=lim;else{s.r=res;s.nodes=nodes;}}
 if(s.r===undefined)open.push(k);}
fs.writeFileSync(sf,JSON.stringify(st));console.log('r',r,'Ds',Ds.length,'open',open.length,'untried',untried,'nodes',tot,'ms',Date.now()-t0,open.slice(0,10).join(' | '));
