"""The frame matcher: which kernel theorems are other kernel theorems read at a frame of powers of the letters (the
cubes, the fifth powers, the fifth powers of the fifth powers). Statements are compared as trees, the variables
renamed in the order they appear; the letters x, y, z are read at the frame in place."""
import re
from kparse import parse_tie

C3 = lambda a: ('tri', a, a, a)
P5 = lambda a: ('tri', a, a, ('tri', a, a, a))
FRAMES = [('cube', 'SixCube3', C3), ('fifth', 'SixFifth3', P5), ('fifth2', 'SixFifth3@fifth', lambda a: P5(P5(a)))]

def sub(t, f):
    if isinstance(t, tuple): return ('tri',) + tuple(sub(a, f) for a in t[1:])
    return f.get(t, t)

def canon(t):
    names = {}
    def go(t):
        if isinstance(t, tuple): return ('tri',) + tuple(go(a) for a in t[1:])
        if t in ('x', 'y', 'z'): return t
        names.setdefault(t, 'v%d' % len(names)); return names[t]
    return repr(go(t))

def plain(th, n):
    return '→' not in th[n]['stmt'] and not re.search(r'\(h\w* :', th[n]['binders'])

def frame_matches(th, exclude=()):
    """target -> (source, frame, module), the first source in name order at the first frame in the list"""
    trees = {n: parse_tie(th[n]['stmt']) for n in th if plain(th, n)}
    idx = {}
    for n, (l, r) in trees.items(): idx.setdefault(canon(('K', l, r)), []).append(n)
    found = {}
    for m, (l, r) in sorted(trees.items()):
        for fname, mod, f in FRAMES:
            key = canon(('K', sub(l, {a: f(a) for a in 'xyz'}), sub(r, {a: f(a) for a in 'xyz'})))
            for n in idx.get(key, []):
                if n == m or n in exclude or n in found: continue
                found[n] = (m, fname, mod)
    return found
