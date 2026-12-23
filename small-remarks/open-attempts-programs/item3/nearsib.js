const {parents}=require('./gen.js');
// s: vertex with two children (root allowed; it never matters in a normal network), t tree vertex child of s, v reticulation child of s, t parent of a reticulation
exports.nearSib=function(N){const p=parents(N);const R=v=>p[v].length===2,T=v=>p[v].length===1&&N.ch[v].length===2;for(let s=0;s<N.ch.length;s++)if(N.ch[s].length===2){const [x,y]=N.ch[s];for(const [t,v] of [[x,y],[y,x]])if(T(t)&&R(v)&&N.ch[t].some(R))return true;}return false;};
