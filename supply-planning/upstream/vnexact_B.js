// BigInt, common denominator: value_n = Z_n/(5*76^n)
const M=8,lam=60n,L=76n,n=39,sl=[5,5,5,9,16,82,82,82];const c=[0];for(const s of sl)c.push(c[c.length-1]+s);
let Z=[];for(let x=0;x<=M;x++){Z.push([]);for(let y=0;x+y<=M;y++)Z[x].push(0n);}let D=1n;
for(let k=0;k<n;k++){const ce=117n*D;Z=Z.map((r,x)=>r.map((z,y)=>{const t=x+y;let s=5n*BigInt(c[t])*D;let a=z+ce;if(t<M&&Z[x+1][y]<a)a=Z[x+1][y];s+=lam*a+BigInt(2*M-t)*z;if(x)s+=BigInt(x)*Z[x-1][y+1];if(y)s+=BigInt(y)*Z[x][y-1];return s;}));D*=L;}
const ce=117n*D,u=Z[1][0]-Z[0][0]-ce,v=Z[1][1]-Z[0][1]-ce;const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a;};
for(const w of [u,v]){const G=g(w,5n*D);const p=1000003n;console.log(Number(w*10n**15n/(5n*D))/1e15,w>0n?'reject':'accept',(((w/G)%p)+p)%p,((5n*D/G)%p));}
