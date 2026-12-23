// plain simulation of M/G/k FCFS (Kiefer-Wolfowitz workload vector), two size laws coupled by the same uniforms.
// usage: node sim3.js k load nArrivals seed pairname     [numerical only]
const k=+process.argv[2], load=+process.argv[3], N=+process.argv[4], seed=+process.argv[5]||1, name=process.argv[6]||'4s';
const PAIRS={ '4s':[[[3,3/8],[5,9/16],[9,1/16]],[[0,1/64],[4,27/32],[8,9/64]]],
 '4mid':[[[7,16848/34789],[9,16016/31127],[26,693/591413]],[[0,11/1831],[8,9009/9155],[18,91/9155]]],
 '4low':[[[1,2/9],[6,3/4],[10,1/36]],[[0,3/28],[4,5/12],[7,10/21]]],
 '4x':[[[7,0],[10,0],[51,0]],[[0,0],[8,0],[18,0]]] };
// Math.random (V8 xorshift128+); not reproducible by seed
function u53(){ return Math.random(); }
const [F,D]=PAIRS[name]; const m1=F.reduce((a,[s,p])=>a+s*p,0); const lam=load*k/m1;
function draw(dist,u){ let c=0; for(const [s,p] of dist){ c+=p; if(u<c) return s; } return dist[dist.length-1][0]; }
const VF=new Float64Array(k), VD=new Float64Array(k);
function step(V,a,s){ // advance time a, then job of size s joins the least loaded; returns its wait. V kept sorted ascending
  for(let i=0;i<k;i++){ V[i]-=a; if(V[i]<0) V[i]=0; }
  const w=V[0]; let x=w+s, i=0; while(i+1<k && V[i+1]<x){ V[i]=V[i+1]; i++; } V[i]=x; return w; }
const NB=40, bs=Math.floor(N/NB); let bF=[],bD=[],bd=[];
for(let b=0;b<NB;b++){ let sF=0,sD=0; for(let n=0;n<bs;n++){ const a=-Math.log(1-u53())/lam, u=u53(); sF+=step(VF,a,draw(F,u)); sD+=step(VD,a,draw(D,u)); } bF.push(sF/bs); bD.push(sD/bs); bd.push((sF-sD)/bs); }
function ms(x){ const y=x.slice(1); const m=y.reduce((a,b)=>a+b,0)/y.length; const v=y.reduce((a,b)=>a+(b-m)*(b-m),0)/(y.length-1); return [m,Math.sqrt(v/y.length)]; }
const [mF,eF]=ms(bF),[mD,eD]=ms(bD),[md,ed]=ms(bd);
console.log(JSON.stringify({k,load,N,name,EW_F:mF,seF:eF,EW_D:mD,seD:eD,diff:md,se_diff:ed,rel:md/mD,z:md/ed}));
