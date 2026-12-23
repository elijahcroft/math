// Quotient state graph for large limit vectors.
// d must be sorted ascending. Symbols of equal limit form a group; a state keeps the ages of a group sorted
// (descending), so states that differ by renaming equal-limit symbols are merged. Edge label = group index.
// States failing the counting condition (see lib2.js) are dropped at once; then dead ends are pruned.
'use strict';
function build3(d, cap, Lmax, log) {
  const n = d.length;
  const grp = []; const gstart = [];
  for (let i = 0; i < n; i++) { if (i === 0 || d[i] !== d[i - 1]) { gstart.push(i); } grp.push(gstart.length - 1); }
  gstart.push(n); const G = gstart.length - 1;
  // split into two mixed-radix halves
  let h = 0, M = 1; while (h < n && M * d[h] < 9e15) { M *= d[h]; h++; }
  let M2 = 1; for (let i = h; i < n; i++) { M2 *= d[i]; if (M2 > 9e15) throw new Error('too big'); }
  let size = 1 << 16; let tab = new Int32Array(size).fill(-1);
  let klo = new Float64Array(1 << 15), khi = new Float64Array(1 << 15); let N = 0;
  const hash = (lo, hi, sz) => ((lo % sz) + (hi % sz) * 1000003 + Math.floor(lo / sz) % sz * 7919) % sz;
  function add(lo, hi) {
    let p = hash(lo, hi, size);
    while (true) { const v = tab[p]; if (v === -1) break; if (klo[v] === lo && khi[v] === hi) return v; p++; if (p === size) p = 0; }
    if (N === klo.length) { const a = new Float64Array(N * 2); a.set(klo); klo = a; const b = new Float64Array(N * 2); b.set(khi); khi = b; }
    klo[N] = lo; khi[N] = hi; tab[p] = N; N++;
    if (N * 2 > size) { size *= 2; tab = new Int32Array(size).fill(-1); for (let v = 0; v < N; v++) { let q = hash(klo[v], khi[v], size); while (tab[q] !== -1) { q++; if (q === size) q = 0; } tab[q] = v; } }
    return N - 1;
  }
  let ecap = 1 << 16; let eu = new Int32Array(ecap), ev = new Int32Array(ecap), es = new Int8Array(ecap), ep = new Int8Array(ecap); let E = 0;
  const age = new Int32Array(n), a2 = new Int32Array(n), need = new Int32Array(Lmax + 2);
  function ok(a) { need.fill(0); for (let k = 0; k < n; k++) for (let L = d[k] - a[k]; L <= Lmax; L += d[k]) need[L]++;
    let s = 0; for (let L = 1; L <= Lmax; L++) { s += need[L]; if (s > L) return false; } return true; }
  function enc(a) { let lo = 0, hi = 0; for (let i = h - 1; i >= 0; i--) lo = lo * d[i] + a[i]; for (let i = n - 1; i >= h; i--) hi = hi * d[i] + a[i]; return [lo, hi]; }
  add(0, 0);
  for (let u = 0; u < N; u++) {
    if (N > cap) return null;
    if (log && u % 500000 === 0 && u) console.error('  expanded', u, 'of', N);
    let lo = klo[u], hi = khi[u];
    for (let i = 0; i < h; i++) { age[i] = lo % d[i]; lo = (lo - age[i]) / d[i]; }
    for (let i = h; i < n; i++) { age[i] = hi % d[i]; hi = (hi - age[i]) / d[i]; }
    let forcedS = -1, nf = 0;
    for (let i = 0; i < n; i++) if (age[i] === d[i] - 1) { forcedS = i; nf++; }
    if (nf > 1) continue;
    for (let g = 0; g < G; g++) {
      // within a group ages are sorted descending: distinct choices = distinct age values
      for (let s = gstart[g]; s < gstart[g + 1]; s++) {
        if (s > gstart[g] && age[s] === age[s - 1]) continue;
        if (nf === 1 && age[s] !== d[s] - 1) continue;
        if (nf === 1 && grp[forcedS] !== g) continue;
        for (let i = 0; i < n; i++) a2[i] = age[i] + 1;
        // remove s from its group, append 0 at the end of the group (keeps descending order)
        for (let i = s; i < gstart[g + 1] - 1; i++) a2[i] = a2[i + 1];
        a2[gstart[g + 1] - 1] = 0;
        if (!ok(a2)) continue;
        const k = enc(a2); const v = add(k[0], k[1]);
        if (E === ecap) { ecap *= 2; const x = new Int32Array(ecap); x.set(eu); eu = x; const y = new Int32Array(ecap); y.set(ev); ev = y; const z = new Int8Array(ecap); z.set(es); es = z; const z2 = new Int8Array(ecap); z2.set(ep); ep = z2; }
        eu[E] = u; ev[E] = v; es[E] = g; ep[E] = s; E++;
      }
    }
  }
  const outdeg = new Int32Array(N); for (let e = 0; e < E; e++) outdeg[eu[e]]++;
  const rstart = new Int32Array(N + 1); for (let e = 0; e < E; e++) rstart[ev[e] + 1]++;
  for (let i = 0; i < N; i++) rstart[i + 1] += rstart[i];
  const rpos = rstart.slice(0, N), radj = new Int32Array(E); for (let e = 0; e < E; e++) radj[rpos[ev[e]]++] = e;
  const alive = new Uint8Array(N).fill(1); const stack = [];
  for (let i = 0; i < N; i++) if (outdeg[i] === 0) { alive[i] = 0; stack.push(i); }
  while (stack.length) { const v = stack.pop(); for (let p = rstart[v]; p < rstart[v + 1]; p++) { const u = eu[radj[p]]; if (alive[u] && --outdeg[u] === 0) { alive[u] = 0; stack.push(u); } } }
  const nid = new Int32Array(N).fill(-1); let nn = 0; const keys = [];
  for (let i = 0; i < N; i++) if (alive[i]) { nid[i] = nn++; keys.push([klo[i], khi[i]]); }
  const U = [], V = [], S = [], P = [];
  for (let e = 0; e < E; e++) if (alive[eu[e]] && alive[ev[e]]) { U.push(nid[eu[e]]); V.push(nid[ev[e]]); S.push(es[e]); P.push(ep[e]); }
  const glim = []; const gsize = []; for (let g = 0; g < G; g++) { glim.push(d[gstart[g]]); gsize.push(gstart[g + 1] - gstart[g]); }
  return { n, d, N: nn, keys, U, V, S, P, raw: N, G, glim, gsize, gstart, h,
    rawKeys: klo.subarray(0, N), rawHi: khi.subarray(0, N), rawU: eu.subarray(0, E), rawV: ev.subarray(0, E), rawS: es.subarray(0, E), alive };
}
module.exports = { build3 };
