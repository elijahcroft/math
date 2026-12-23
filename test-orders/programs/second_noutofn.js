// second, separately written check of Rostami-Creemers-Wei-Leus Theorem 2 (KBI_1806 p.7). Exact BigInt fractions.
const g=(a,b)=>{a=a<0n?-a:a;while(b){[a,b]=[b,a%b];}return a};
class Q{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);const h=g(n,d)||1n;this.n=n/h;this.d=d/h}
 add(o){return new Q(this.n*o.d+o.n*this.d,this.d*o.d)} sub(o){return new Q(this.n*o.d-o.n*this.d,this.d*o.d)}
 mul(o){return new Q(this.n*o.n,this.d*o.d)} cmp(o){const x=this.n*o.d-o.n*this.d;return x>0n?1:x<0n?-1:0} toString(){return this.n+'/'+this.d}}
const q=(a,b=1)=>new Q(a,b);
const show=(name,tests,prec,I,J)=>{ // tests:{id:[c,p]}, prec list
 const ids=Object.keys(tests); const rows=[];
 const rec=(seq,surv,cost)=>{ if(seq.length==ids.length){rows.push([seq.join(' '),cost]);return}
  for(const t of ids) if(!seq.includes(t)&&prec.every(([a,b])=>b!=t||seq.includes(a))) rec([...seq,t],surv.mul(tests[t][1]),cost.add(surv.mul(tests[t][0])))};
 rec([],q(1),q(0)); rows.sort((x,y)=>x[1].cmp(y[1])); console.log(name); rows.forEach(r=>console.log('  ',r[0],String(r[1]),Number(r[1].n)/Number(r[1].d)));
 // condition (3.13) with E={a->i,a->j,b->i}: Bi={a,b},Bj={a},Ai=Aj={}; gamma empty
 const one=q(1),[c,p]=[k=>tests[k][0],k=>tests[k][1]]; const Pab=p('a').mul(p('b'));
 const l1=c('a').add(p('a').mul(c('b'))), l2=c('b').add(p('b').mul(c('a'))); const lam=l1.cmp(l2)<0?l1:l2, lamW=l1.cmp(l2)<0?l2:l1;
 const L=c('j').mul(one.sub(p('i'))).mul(Pab);
 const R=x=>c('i').mul(Pab).add(p('a').mul(x)).mul(one.sub(p('j')));
 console.log('   LHS',String(L),'RHS exact min lambda',String(R(lam)),' RHS worst order lambda',String(R(lamW)),' repaired RHS (lambda of {b})',String(R(c('b'))));
};
const E=[['a','i'],['a','j'],['b','i']];
show('simple',{a:[q(0),q(1,10)],b:[q(10),q(1)],i:[q(0),q(1,2)],j:[q(2),q(1,2)]},E,'i','j');
show('all c>0, 0<p<1',{a:[q(1),q(1,10)],b:[q(10),q(9,10)],i:[q(1),q(1,2)],j:[q(4),q(1,2)]},E,'i','j');
