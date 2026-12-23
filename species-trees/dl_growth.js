// growth factors 1/rho: root argument K_l K_r = 5/4 at z=rho
const F=p=>(3-Math.sqrt(5-4*p))/2,B=z=>(1-Math.sqrt(1-4*z))/2;
function okCat(k,z){const c=1+B(z);let K=c;for(let j=2;j<=k;j++){const p=K*c;if(p>=1.25)return j<k?1:(p>1.25?1:0);K=F(p);}return 0;}
function okBal(k,z){const c=1+B(z);const memo=new Map([[1,c]]);let over=false;function g(k){if(over)return 1;if(memo.has(k))return memo.get(k);const a=g(k>>1),b=g(k-(k>>1));const p=a*b;if(p>=1.25){over=true;return 1;}const v=F(p);memo.set(k,v);return v;}g(k);return over?1:0;}
function rho(f,k){let lo=0,hi=.25;for(let i=0;i<200;i++){const m=(lo+hi)/2;if(f(k,m))hi=m;else lo=m;}return (lo+hi)/2;}
for(const k of [2,3,4,5,8,16])console.log('k',k,'cat',(1/rho(okCat,k)).toFixed(2),'bal',(1/rho(okBal,k)).toFixed(2));
for(const k of [100,1000,10000,100000])console.log('k',k,'cat growth/k^2',(1/rho(okCat,k)/k/k).toFixed(5),'4/pi^2',(4/Math.PI**2).toFixed(5));
for(const k of [100,1000,1024,1500,100000,150000,1048576])console.log('k',k,'bal growth/k',(1/rho(okBal,k)/k).toFixed(6));
