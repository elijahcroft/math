const {solve,T1}=require("./arts_exact_B.js");
const A={...T1,mu:["1","0.6"],ce:"1.45",q:[["0","0.5","0.05"],["50","0","0"],["0","3","0"]],le:"0.2"};
solve("Example T3",A,11,true); solve("Example T1",T1,11,false);
