"""The kernel's statements classed by shape: rows in front of a word (`front`), rows behind a word (`behind`), a pull
(`hyp`, a premise `h1`), or `other`. A row is a pair of words; the rows in front of `v` are `[p1 p2 [p3 p4 ... v]]`,
behind `v` are `[[[v p1 p2] p3 p4] ...]`."""
import re
from kparse import parse_tie

def show(t):
    if isinstance(t, tuple): return '[' + ' '.join(show(a) for a in t[1:]) + ']'
    return t

def front_rows(t, var):
    rows = []
    while isinstance(t, tuple):
        rows.append((t[1], t[2])); t = t[3]
    return rows if t == var else None

def behind_rows(t, var):
    rows = []
    while isinstance(t, tuple):
        rows.append((t[2], t[3])); t = t[1]
    return list(reversed(rows)) if t == var else None

def has_var(t, vs):
    if isinstance(t, tuple): return any(has_var(a, vs) for a in t[1:])
    return t in vs

def classify(th):
    out = {}
    for n, d in th.items():
        bs = d['binders']
        if 'h1' in bs or '→' in d['stmt']:
            out[n] = ('hyp', None); continue
        l, r = parse_tie(d['stmt'])
        vs = [v for v in re.findall(r'\b([A-Z]\w*|[a-w]\b)', bs) if v not in ('Word',)]
        if len(vs) == 1:
            v = vs[0]
            fl, fr = front_rows(l, v), front_rows(r, v)
            if fl is not None and fr is not None:
                out[n] = ('front', (v, fl, fr)); continue
            bl, br = behind_rows(l, v), behind_rows(r, v)
            if bl is not None and br is not None:
                out[n] = ('behind', (v, bl, br)); continue
        out[n] = ('other', (vs, l, r))
    return out
