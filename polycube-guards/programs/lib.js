// Polycubes in Z^3 as sorted arrays of codes. Full-cover rule only (gives UPPER bounds on guards).
const S=64,O=32; // code = (x+O)*S*S+(y+O)*S+(z+O)
const enc=(x,y,z)=>(x+O)*4096+(y+O)*64+(z+O);
const dec=c=>[((c>>12)&63)-O,((c>>6)&63)-O,(c&63)-O];
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const syms=[];for(const p of perms)for(let s=0;s<8;s++)syms.push([p,s&1?-1:1,s&2?-1:1,s&4?-1:1]);
function canon(cells,planar){ // cells: array of [x,y,z]; returns string key
  const n=cells.length;let best=null;const t=new Array(n);
  for(const [p,a,b,c] of syms){
    if(planar&&p[2]!==2)continue;
    let mx=1e9,my=1e9,mz=1e9;
    for(let i=0;i<n;i++){const v=cells[i];const x=a*v[p[0]],y=b*v[p[1]],z=c*v[p[2]];if(x<mx)mx=x;if(y<my)my=y;if(z<mz)mz=z;t[i]=[x,y,z];}
    const r=new Int32Array(n);for(let i=0;i<n;i++)r[i]=(t[i][0]-mx)*4096+(t[i][1]-my)*64+(t[i][2]-mz);
    r.sort();
    if(best===null){best=r;continue;}
    for(let i=0;i<n;i++){if(r[i]<best[i]){best=r;break;}if(r[i]>best[i])break;}
  }
  let s='';for(let i=0;i<n;i++)s+=String.fromCharCode(best[i]>>6,best[i]&63);
  return s;
}
function fromKey(s){const o=[];for(let i=0;i<s.length;i+=2){const h=s.charCodeAt(i);o.push([h>>6,h&63,s.charCodeAt(i+1)]);}return o;}
const D=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
// x covers c iff the least box of cubes that contains c and touches x lies in P
function covMasks(cells){
  const n=cells.length,set=new Set(cells.map(v=>enc(...v)));
  const m=new Int32Array(n); // m[c] = mask of x that cover c
  const lo=[0,0,0],hi=[0,0,0];
  for(let c=0;c<n;c++)for(let x=0;x<n;x++){
    const C=cells[c],X=cells[x];
    for(let i=0;i<3;i++){const d=C[i]-X[i];if(d>=2){lo[i]=X[i]+1;hi[i]=C[i];}else if(d<=-2){lo[i]=C[i];hi[i]=X[i]-1;}else lo[i]=hi[i]=C[i];}
    let ok=true;
    for(let i=lo[0];ok&&i<=hi[0];i++)for(let j=lo[1];ok&&j<=hi[1];j++)for(let k=lo[2];k<=hi[2];k++)if(!set.has(enc(i,j,k))){ok=false;break;}
    if(ok)m[c]|=1<<x;
  }
  return m;
}
function canCover(cells,k){ // can k guards do it under the rule? returns guard mask or 0
  const by=covMasks(cells),n=cells.length;
  const of=new Int32Array(n);for(let c=0;c<n;c++)for(let x=0;x<n;x++)if(by[c]>>>x&1)of[x]|=1<<c;
  const full=n===32?-1:(1<<n)-1;
  const pop=v=>{v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return(((v+(v>>>4))&0xF0F0F0F)*0x1010101)>>>24;};
  function rec(unc,k,g){
    if(unc===0)return g||-1;
    if(k===0)return 0;
    let bc=-1,bn=99;for(let c=0;c<n;c++)if(unc>>>c&1){const p=pop(by[c]);if(p<bn){bn=p;bc=c;}}
    for(let x=0;x<n;x++)if(by[bc]>>>x&1){const r=rec(unc&~of[x],k-1,g|(1<<x));if(r)return r;}
    return 0;
  }
  return rec(full,k,0);
}
function grow(keys,planar){const out=new Set();for(const k of keys){const c=fromKey(k),s=new Set(c.map(v=>enc(...v)));
  for(const v of c)for(const d of D){if(planar&&d[2])continue;const w=[v[0]+d[0],v[1]+d[1],v[2]+d[2]];if(s.has(enc(...w)))continue;c.push(w);out.add(canon(c,planar));c.pop();}}return out;}
const F=(m,d)=>{let s=0;const N=6*d-1;for(let i=1;i<=2*d-3;i++)s+=Math.floor((m+3*i-2)/N);return s+Math.floor((m+6*d-7)/N)+Math.floor((m+6*d-3)/N);};
module.exports={enc,dec,canon,fromKey,covMasks,canCover,grow,F,D};
