'use strict';
// lib3 (symmetry + counting prune) against lib.js (plain graph, nothing pruned early) on random small vectors:
// for every ordered pair of limit groups, "copies(b)/size_b > copies(a)/size_a on every cycle" must agree.
const { build, scc, forced } = require('./lib.js'); const { build3 } = require('./lib3.js');
function verdicts(N, U, V, S, comp, G, gsize, grpOf) {
  const by = new Map();
  for (let e = 0; e < U.length; e++) { const cu = comp[U[e]]; if (cu === comp[V[e]]) { if (!by.has(cu)) by.set(cu, []); by.get(cu).push(e); } }
  const res = [];
  for (let a = 0; a < G; a++) for (let b = 0; b < G; b++) { if (a === b) continue; let all = by.size > 0;
    for (const es of by.values()) { const loc = new Map(); const u = [], v = [], w = [];
      const id = x => { let q = loc.get(x); if (q === undefined) { q = loc.size; loc.set(x, q); } return q; };
      for (const e of es) { u.push(id(U[e])); v.push(id(V[e])); const g = grpOf(S[e]); w.push((g === b ? gsize[a] : 0) - (g === a ? gsize[b] : 0)); }
      if (forced(loc.size, u, v, w, loc.size + 1) === null) { all = false; break; } }
    res.push(all ? 1 : 0); }
  return res.join('');
}
let seed = 12345; const rnd = m => { seed = (seed * 1103515245 + 12345) % 2147483648; return seed % m; };
let tested = 0, feas = 0, pos = 0, mism = 0;
while (tested < 400) {
  const n = 3 + rnd(4); const d = []; for (let i = 0; i < n; i++) d.push(2 + rnd(11)); d.sort((a, b) => a - b);
  const dens = d.reduce((s, x) => s + 1 / x, 0); if (dens > 1 || dens < 0.75) continue; tested++;
  const g3 = build3(d, 2e6, 60); const g1 = build(d, 2e6); if (!g1 || !g3) continue;
  if ((g1.N === 0) !== (g3.N === 0)) { mism++; console.log('FEASIBILITY MISMATCH', d.join(',')); continue; }
  if (g1.N === 0) continue; feas++;
  const grp = []; let G = 0; for (let i = 0; i < n; i++) { if (i && d[i] !== d[i - 1]) G++; grp.push(G); } G++;
  const v3 = verdicts(g3.N, g3.U, g3.V, g3.S, scc(g3).comp, G, g3.gsize, x => x);
  const v1 = verdicts(g1.N, g1.U, g1.V, g1.S, scc(g1).comp, G, g3.gsize, x => grp[x]);
  pos += (v1.match(/1/g) || []).length;
  if (v1 !== v3) { mism++; console.log('MISMATCH', d.join(','), v1, v3); }
}
console.log('vectors', tested, 'feasible', feas, 'forced ordered pairs seen', pos, 'mismatches', mism);
