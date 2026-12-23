// second program, from the definition, integers. unit: 1 = 7*M ; cables 2M and M closed; real positions tested at half-integers too
const M=12, S=7*M; // points of 1/6: multiples of 14 (=S/6)
function run(){let max=0,cnt=0;const u=S/6; // doubled coordinates for half steps
 for(let x=0;x<=2*S;x++)for(let y=0;y<=2*S;y++){ // x/2,y/2 left ends in [0,1] as in the paper (may stick out)
  const c=p=>((2*p>=x&&2*p<=x+4*M)||(2*p>=y&&2*p<=y+2*M))?1:0;
  const e=[0,1,2,3,4,5,6].map(i=>c(i*u));
  const v=e[0]+e[2]+e[4]+e[6]+e[1]*e[3]+e[3]*e[5]+e[1]*e[5]; if(v>max)max=v;cnt++;}
 console.log('max of c0+c2+c4+c6+c1c3+c3c5+c1c5 =',max,'over',cnt,'placements; needed for both optimal: 4*3/7+3/9 =',4*3/7+3/9);}
run();
