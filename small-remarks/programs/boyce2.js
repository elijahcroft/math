// exact integers: B(m,p)=C(m+p,p)V(m,p). E*C = -C(m+p-1,p)+B(m-1,p)+C(m+p-1,p-1)+B(m,p-1)
const P=+process.argv[2];const M=Math.ceil(P+1.3*Math.sqrt(2*P)+12);
let B=new Array(M+1).fill(0n),C=new Array(M+1).fill(1n);let neutral=[],beta=[0];
for(let p=1;p<=P;p++){let nB=new Array(M+1),nC=new Array(M+1);nC[0]=1n;nB[0]=BigInt(p);let b=0;const lim=Math.min(M,Math.ceil(p+1.3*Math.sqrt(2*p)+12));
 for(let m=1;m<=lim;m++){nC[m]=nC[m-1]+C[m]; const e=-nC[m-1]+nB[m-1]+C[m]+B[m]; if(e===0n)neutral.push([m,p]); if(e>=0n)b=m; nB[m]=e>0n?e:0n;}
 for(let m=lim+1;m<=M;m++){nC[m]=nC[m-1]+C[m];nB[m]=0n}
 B=nB;C=nC;beta.push(b);}
console.log('neutral urns p<='+P,JSON.stringify(neutral));
let f1=[];for(let p=2;p<=P;p++)if(Math.floor(p+0.83992*Math.sqrt(2*p)-0.1427)!==beta[p])f1.push([p,beta[p],p+0.83992*Math.sqrt(2*p)-0.1427]);
console.log('literal formula (11) fails at',JSON.stringify(f1.slice(0,8)),f1.length);
console.log('beta(7),beta(88),beta(413)',beta[7],beta[88],beta[413]);
