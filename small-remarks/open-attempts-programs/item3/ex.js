const fs=require('fs');const g=require('./gen.js');const n=+process.argv[2],want=process.argv[3],mx=+process.argv[4];
const nw=(N)=>{const p=g.parents(N);const seen={};const root=p.findIndex(x=>!x.length);const f=v=>{if(N.lab[v]>=0)return ''+N.lab[v];if(p[v].length===2){if(seen[v])return '#'+v;seen[v]=1;return '['+f(N.ch[v][0])+']#'+v;}return '('+N.ch[v].map(f).join(',')+')';};return f(root);};
let c=0;for(const N of JSON.parse(fs.readFileSync('C'+n+'.json'))){const T=g.triples(N);const has=(x,y,z)=>T.has((Math.min(x,y)*n+Math.max(x,y))*n+z);const p=g.parents(N);const ret=v=>p[v].length===2;
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)if(a!==b){const xa=N.lab.indexOf(a),xb=N.lab.indexOf(b);const pa=p[xa][0],pb=p[xb][0];if(ret(pb)&&N.ch[pa].includes(pb))continue;
  let M1=true,M2=true,M4=false;for(let c=0;c<n;c++)if(c!==a&&c!==b){if(!has(a,b,c))M1=false;if(has(b,c,a))M4=true;for(let d=0;d<n;d++)if(d!==a&&d!==b&&d!==c){if(has(a,c,d)&&!has(b,c,d))M2=false;if(has(c,d,a)&&!has(c,d,b))M2=false;}}
  if(!(M1&&M2&&M4))continue;const G=p[pb][0];let k=ret(pb)?'pb':ret(G)?(p[G].some(h=>N.ch[h].includes(xa))?'T2':'D2'):'other';if(k!==want)continue;if(c++<mx)console.log('a='+a,'b='+b,nw(N));}}
console.log(c);
