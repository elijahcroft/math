// exhaustive over connected simple graphs on n vertices, built by adding a vertex to every connected graph on n-1 vertices. node exh.js n
const fs=require('fs');const n=+process.argv[2];const {solve}=require('./op61key.js');const prev=n===3?[[2,1]]:JSON.parse(fs.readFileSync('../conn'+(n-1)+'.json'));
const seen=new Set(),out=[];let best=0,bg=null,t0=Date.now();
for(const A of prev)for(let N=1;N<1<<(n-1);N++){const B=A.map((r,i)=>r|((N>>i&1)<<(n-1)));B.push(N);const [r,key]=solve(B);if(seen.has(key))continue;seen.add(key);out.push(B);if(r>best){best=r;bg=B}}
fs.writeFileSync('../conn'+n+'.json',JSON.stringify(out));console.log(n,'graphs',out.length,'max ratio (different starts)/(same start)',best,JSON.stringify(bg),(Date.now()-t0)/1000,'s');
