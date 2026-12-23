// F = connected set of "free" cubes; legs hang straight off free cubes, two parallel legs on touching free cubes share a guard.
// f(F) = sum over directions e of the largest touch-independent set of x in F with x+e not in F. Compare with the conjecture:
// k free cubes, g legs, m=3g+k; conjecture allows g <= G(k) = max{g: eps(g)<=k}: k odd 5(k+1)/2+1, k even 5k/2+2
const L=require('./lib.js');const K=+process.argv[2];
let ks=new Set([L.canon([[0,0,0]])]);
function alpha(nb,av){if(!av)return 0;let x=31-Math.clz32(av&-av);
  // branch on vertex of max degree
  let b=-1,bd=-1;for(let v=av;v;v&=v-1){const i=31-Math.clz32(v&-v);let d=0;for(let w=nb[i]&av;w;w&=w-1)d++;if(d>bd){bd=d;b=i;}}
  if(bd<=0){let c=0;for(let v=av;v;v&=v-1)c++;return c;}
  return Math.max(alpha(nb,av&~(1<<b)),1+alpha(nb,av&~(1<<b)&~nb[b]));}
for(let k=1;k<=K;k++){if(k>1)ks=L.grow(ks);let best=-1,arg=null;const G=k%2?5*(k+1)/2+1:5*k/2+2;
 for(const s of ks){const c=L.fromKey(s),set=new Set(c.map(v=>L.enc(...v)));
  const nb=c.map(a=>{let m=0;c.forEach((b,j)=>{if(a!==b&&Math.max(Math.abs(a[0]-b[0]),Math.abs(a[1]-b[1]),Math.abs(a[2]-b[2]))<=1)m|=1<<j;});return m;});
  let f=0;for(const d of L.D){let av=0;c.forEach((a,j)=>{if(!set.has(L.enc(a[0]+d[0],a[1]+d[1],a[2]+d[2])))av|=1<<j;});f+=alpha(nb,av);}
  if(f>best){best=f;arg=c;}}
 console.log('k',k,'max legs f',best,'conjecture allows',G,best>G?'EXCEEDS':'',JSON.stringify(arg));}
