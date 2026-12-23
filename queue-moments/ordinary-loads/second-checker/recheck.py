"""exact re-verification of the saved certificates of pair '4s' (no floating point at all):
python recheck.py [index ...]   -> one line per piece; uses the r of results.jsonl for the weighted pieces"""
import json, sys, os
import check
rows = []
for line in open('results.jsonl'):
    r = json.loads(line)
    if r['pair'] == '4s' and r['proved'] and not r['swap']:
        fn = lambda t: 'certs/' + ('4s_%s_%s_%s.json' % (t, r['req'][0], r['req'][1])).replace('/', 'o')
        if os.path.exists(fn('A')) and (r['req'], r['r']) not in [(x[0], x[1]) for x in rows]:
            rows.append((r['req'], r['r'], fn('A'), fn('B')))
sel = [int(x) for x in sys.argv[1:]] or range(len(rows))
for i in sel:
    req, rr, fa, fb = rows[i]
    ok, info = check.compare(json.load(open(fa)), json.load(open(fb)), tuple(rr[0]) if rr[0] else None, tuple(rr[1]) if rr[1] else None, verbose=False)
    print(i, req, 'PROVED' if ok else 'NOT PROVED', 'loads [%.6f, %.6f]' % (info['load_lo'], info['load_hi']), 'weights r =', rr, flush=True)
    open('recheck.txt', 'a').write(json.dumps(dict(req=req, proved=ok, kmin=info['kmin'], kmax=info['kmax'], r=rr)) + '\n')
