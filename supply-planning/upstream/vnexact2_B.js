// BigInt check of the recursion examples (values n/(10*L^k)); args lam M slopes ce10 n
const [,,l,m,s,c10,nn]=process.argv;const M=+m,lam=BigInt(l),L=lam+2n*BigInt(M),n=+nn,sl=JSON.parse(s);const c=[0];for(let k=0;k<M;k++)c.push(c[k]+sl[Math.min(k,sl.length-1)]);
let Z=[];for(let x=0;x<=M;x++){Z.push([]);for(let y=0;x+y<=M;y++)Z[x].push(0n);}let D=1n;const C=BigInt(c10);
for(let k=0;k<n;k++){const ce=C*D;Z=Z.map((r,x)=>r.map((z,y)=>{const t=x+y;let q=10n*BigInt(c[t])*D;let a=z+ce;if(t<M&&Z[x+1][y]<a)a=Z[x+1][y];q+=lam*a+BigInt(2*M-t)*z;if(x)q+=BigInt(x)*Z[x-1][y+1];if(y)q+=BigInt(y)*Z[x][y-1];return q;}));D*=L;}
const p=1000003n,pw=(b,e)=>{let r=1n;b%=p;while(e){if(e&1n)r=r*b%p;b=b*b%p;e>>=1n;}return r;};
for(const [a,b] of [[0,0],[1,0],[0,1],[2,0]]){const u=Z[a+1][b]-Z[a][b]-C*D;const val=((u%p+p)%p)*pw(10n*D%p,p-2n)%p;console.log([a,b],Number(u*10n**18n/(10n*D))/1e18,u>0n?'reject':'accept','value mod p',val);}
