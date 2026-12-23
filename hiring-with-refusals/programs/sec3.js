const {solve,check}=require('./sec2.js');
function s(q,Q,n){const [v,D]=solve(q,Q,n);const out={v};for(let H=0;H<1<<q.length;H++){let r=n;while(r>1&&D[r][H]>=0&&!(r-1<q.length&&H>>(r-1)))r--;out['s'+H]=r+1}return out}
// paper Table: n=1000 problems
console.log(s([0.5,0.05],0.95,300),s([0.3,0.3],0.3,1000),s([0.9,0.3],0.3,1000),s([0.3,0.9],0.3,1000),s([0.3,0.1],0.9,1000));
for(const [q2,q3] of [[.1,.9],[.5,.9],[.9,.5],[.9,.9],[.1,.1]]) console.log(q2,q3,s([.5,q2,q3],0.3,1000));
