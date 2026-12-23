// second program: full nonlinear flow-kick model (6),(7) of Schreiber 2025, simulated (RK4), plus power iteration for the growth rate
const th=0.5,a=[0.1,0.1],be=[0.1,0.1]; const d=0.1, m=[0.4,0.001], al=[2.4,0.02]; // b_i = th*a*al/be = 1.2, 0.01 (time unit 10x the exact test)
function lam(t){const g=[0,1].map(i=>Math.exp(-m[i]*t)*(1+th*a[i]*al[i]/be[i]*t)); let v=[1,1],l=1; for(let k=0;k<4000;k++){const w=[(1-d)*g[0]*v[0]+d*g[1]*v[1],d*g[0]*v[0]+(1-d)*g[1]*v[1]]; l=w[0]+w[1]; v=[w[0]/l,w[1]/l];} return l;}
function sim(t,c0,cyc){let R=[24*1,0.2],C=[c0,c0]; const n=Math.max(200,Math.ceil(t*20)),h=t/n; let tot=[];
  for(let k=0;k<cyc;k++){const B=[0,0]; for(let i=0;i<2;i++){const f=(r,c)=>[al[i]-be[i]*r-a[i]*r*c,-m[i]*c,a[i]*r]; let r=R[i],c=C[i],b=0;
      for(let j=0;j<n;j++){const k1=f(r,c),k2=f(r+h/2*k1[0],c+h/2*k1[1]),k3=f(r+h/2*k2[0],c+h/2*k2[1]),k4=f(r+h*k3[0],c+h*k3[1]); r+=h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);c+=h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]);b+=h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2]);}
      R[i]=r;C[i]=c;B[i]=b;}
    const F=[C[0]*(1+th*B[0]),C[1]*(1+th*B[1])]; C=[(1-d)*F[0]+d*F[1],d*F[0]+(1-d)*F[1]]; if(k>=cyc-3)tot.push((C[0]+C[1]).toExponential(2));}
  return tot;}
console.log('mean b',(1.2+0.01)/2,'mean m',(m[0]+m[1])/2);
for(const t of [0.5,2,5,6,7,7.5,10,12,13,15,20,50,200,1000,3000,4000,5000]) console.log('tau',t,'lambda',lam(t).toFixed(5), t<=1000? 'consumers from 0.01: '+sim(t,0.01,t<=50?600:100).join(' ')+'  from 5: '+sim(t,5,t<=50?600:100).join(' '):'');
let pr=null; for(let t=0.01;t<6000;t*=1.002){const s=lam(t)>1; if(pr!==null&&s!==pr)console.log('lambda crosses 1 near tau',t.toFixed(3),s?'up':'down'); pr=s;}
