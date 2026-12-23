// Machine check of Claim D (X(4d,3) empty) in dimension d, using only gen.js (second implementation).
// By the first lines of the proof the only case with a hub is: hub z with 2d-1 straight legs glued to a member of X(2d+1,2).
// node hubD.js d
const G=require('./gen.js'),fs=require('fs');const d=+process.argv[2],n=2*d-1,g=4*d;
const src=JSON.parse(fs.readFileSync(`gen${d}/S_${2*d+1}_2.json`));const add=(a,b,k=1)=>a.map((x,i)=>x+k*b[i]);const t0=Date.now();
const pf=`hubD_${d}.part`;const st=fs.existsSync(pf)?JSON.parse(fs.readFileSync(pf)):{i:0,placed:0,bad:0,ctrl:0};let {i,placed,bad,ctrl}=st;
for(;i<src.length&&Date.now()-t0<60000;i++){const A=G.un(src[i]);const S=new Set(A.map(a=>a[0].join()));const bases=A.map(a=>[A,a[0]]);
 A.forEach((a,q)=>{if(a[1])for(const e of G.dirs){const y=add(a[0],e);if(S.has(y.join()))continue;const B=A.map((c,j)=>j===q?[c[0],c[1]-1]:c);B.push([y,0]);bases.push([B,y]);}});
 for(const [B,w] of bases)for(const e of G.dirs){const occ=new Set(B.map(a=>a[0].join()));const z=add(w,e);if(occ.has(z.join()))continue;const C=B.concat([[z,0]]);let ok=true,legs=0;
  for(const f of G.dirs){if(f.every((x,k)=>x===-e[k]))continue;const h=add(z,f),b=add(z,f,2);if(occ.has(h.join())||occ.has(b.join())){ok=false;break;}C.push([h,0],[b,1]);legs++;}
  if(!ok||legs!==n)continue;placed++;if(G.need(C,g))bad++;if(G.need(C,g-1))ctrl++;}}
fs.writeFileSync(pf,JSON.stringify({i,placed,bad,ctrl}));
console.log(`d=${d}: ${i}/${src.length} shapes, hub placements ${placed}, needing ${g}: ${bad}, needing ${g-1} (control): ${ctrl}`);
