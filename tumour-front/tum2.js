// second, separate program: forward shooting from (1,0,0) in the unknowns (ln s? n, p, logit m); bisection on the shooting parameter
function traj(c,kap,lnA,fin){ // returns {good, minf}
  const l2=(-c+Math.sqrt(c*c+4))/2, l3=kap/c, s0=1e-7;
  let y=0,n=1-s0,p=-l2*s0,L=lnA+(l3/l2)*Math.log(s0); // logit m ~ ln m
  const f=(n,p,L)=>{const m=1/(1+Math.exp(-L));return [p,-c*p-(1-n)*n*(1-m),(kap/c)*n];};
  let h=0.01;
  for(let i=0;i<2e5;i++){
    const a=f(n,p,L),b=f(n+h/2*a[0],p+h/2*a[1],L+h/2*a[2]),d=f(n+h/2*b[0],p+h/2*b[1],L+h/2*b[2]),e=f(n+h*d[0],p+h*d[1],L+h*d[2]);
    n+=h*(a[0]+2*b[0]+2*d[0]+e[0])/6;p+=h*(a[1]+2*b[1]+2*d[1]+e[1])/6;L+=h*(a[2]+2*b[2]+2*d[2]+e[2])/6;
    const m=1/(1+Math.exp(-L));
    if(n<=0) return {good:false,m,q:null};
    const q=-p/n;
    if(1-m<c*c/4 && q<c/2) { // forward-invariant good region; run on for the limit
      let g=true,k=0; if(!fin) return {good:true,m,q};
      while(n>1e-7 && k++<3e5){const a=f(n,p,L),b=f(n+h/2*a[0],p+h/2*a[1],L+h/2*a[2]);n+=h*b[0];p+=h*b[1];L+=h*b[2];}
      {const qq=-p/n;L+=kap/c*n/qq;return {good:g,m:1/(1+Math.exp(-L)),q:qq};}
    }
    if(1-m<1e-5) return {good:true,m,q}; if(n<1e-60) return {good:1-m<=c*c/4,m,q}; if(q>50) return {good:false,m,q};
  }
  return {good:true,m:NaN};
}
function alpha0(c,kap){const l2=(-c+Math.sqrt(c*c+4))/2;let lo=-900,hi=60+17*kap/c/l2;
  for(let i=0;i<56;i++){const mid=(lo+hi)/2;const t=traj(c,kap,mid);if(t.good)hi=mid;else lo=mid;}
  const t=traj(c,kap,hi,true);return {lnA:hi,m:t.m,q:t.q};}
for(const mb of [0.1,0.5,0.75,0.9]) for(const K of [0.5,1,2,8/3,3,4,8,20]){
  const c=2*Math.sqrt(1-mb),kap=K*(1-mb)/mb,r=alpha0(c,kap);
  console.log(`mbar=${mb} c=${c.toFixed(4)} kappa/kappa*=${K.toFixed(3)}  limit of m on the alpha0 orbit=${r.m.toFixed(6)}  excess=${(r.m-mb).toExponential(2)}`);
}
