"""The rewriting machinery of gen_collapse.py: positive words as strings of letters (a final `w` is a word variable),
the laws as rewriting steps, breadth-first paths, and their terms in Lean over the act `tri` and the tie `K`.
A law is (left, right, closed): `closed` False is a law over every tail, `forall w, K [left w] [right w]`, applied
with a following symbol (its window is left + 1 symbol); `closed` True is one tie of two closed words of odd length,
`K [left] [right]`, applied as written. No step rewrites the last symbol of a word except as the following symbol of
a law over every tail, so a path whose words end in `w` holds at every word `w`."""
import collections, os, re
LAWS = {'eBTF': ('BTTT', 'TTTF', False), 'eFTB': ('FTTT', 'TTTB', False), 'eTFB': ('TFFF', 'FFFB', False),
        'eBFT': ('BFFF', 'FFFT', False), 'eTBF': ('TBBB', 'BBBF', False), 'eFBT': ('FBBB', 'BBBT', False),
        'lapF': ('FFFFFF', 'TTTTTT', False), 'lapB': ('BBBBBB', 'TTTTTT', False)}
BASE = ['c1', 'c2', 'c3', 'meet', 'glue', 'nest', 'pullF', 'pullB']
LAWTYPE = {
    'c1': '(c1 : ∀ u v b c : Word, K u v → K (tri u b c) (tri v b c))',
    'c2': '(c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))',
    'c3': '(c3 : ∀ u v a b : Word, K u v → K (tri a b u) (tri a b v))',
    'meet': '(meet : ∀ a b c : Word, K a c → K b c → K a b)',
    'glue': '(glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))',
    'nest': '(nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))',
    'pullF': '(pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)',
    'pullB': '(pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)'}
def R(e): return e[0] if len(e) == 1 else f'(tri {e[0]} {e[1]} {R(e[2:])})'
def lawtype(nm, l, r, closed):
    if closed: return f'({nm} : K {R(list(l))} {R(list(r))})'
    return f'({nm} : ∀ w : Word, K {R(list(l) + ["w"])} {R(list(r) + ["w"])})'
for _nm, (_l, _r, _c) in LAWS.items(): LAWTYPE[_nm] = lawtype(_nm, _l, _r, _c)
# the laps: each a tie in front of one word of its own (`wF`, `wB`), carried to every word by `Spine.Six.tail6`
TAIL6 = 'Spine.Six.tail6 c2 pullF pullB meet nest'
for _x in 'FB':
    LAWTYPE[f'lap{_x}'] = (f'(w{_x} : Word) (lap{_x} : K {R(list(_x * 6) + ["w" + _x])} '
                           f'{R(list("T" * 6) + ["w" + _x])})')
ALL = BASE + list(LAWS)
# how a law over every tail is applied at the symbol after it: by its name, or (a tie in front of one word) through
# the lemma that carries it to every word
APPLY = {'lapF': f'{TAIL6} lapF', 'lapB': f'{TAIL6} lapB'}
TR, SY = 'Rules.trans meet glue pullF', 'Rules.symm meet glue pullF'
MID = 'Rules.mid meet glue pullF nest'
REFL = 'Rules.refl meet glue pullF'
def trans(p, q):
    if p is None: return q
    if q is None: return p
    return f'({TR} {p} {q})'
def symm(p): return None if p is None else f'({SY} {p})'
def expose(s, j, m):
    if j >= 2:
        p = expose(s[2:], j - 2, m)
        return None if p is None else f'(c3 _ _ {s[0]} {s[1]} {p})'
    if m == 1: return None
    if j == 0:
        beta = s[m:]
        if not beta: return None
        p = expose(s[2:], 0, m - 2)
        inner = None if p is None else f'(c3 _ _ {s[0]} {s[1]} {p})'
        return trans(inner, f'({SY} (glue {s[0]} {s[1]} {R(s[2:m])} {beta[0]} {R(beta[1:])}))')
    beta = s[1 + m:]
    p = expose(s[2:], 1, m - 2)
    inner = None if p is None else f'(c3 _ _ {s[0]} {s[1]} {p})'
    return trans(inner, f'({SY} ({MID} {s[0]} {s[1]} {s[2]} {R(s[3:1 + m])} {R(beta)}))')
def carry(alpha, beta, h):
    if len(alpha) >= 2: return f'(c3 _ _ {alpha[0]} {alpha[1]} {carry(alpha[2:], beta, h)})'
    if len(alpha) == 1: return f'(c2 _ _ {alpha[0]} {R(beta)} {h})'
    if not beta: return h
    return f'(c1 _ _ {beta[0]} {R(beta[1:])} {h})'
def block(s, i, m, sub, law):
    t = s[:i] + sub + s[i + m:]
    return trans(expose(s, i, m), trans(carry(s[:i], s[i + m:], law), symm(expose(t, i, len(sub)))))
def steps(s, laws):
    for nm, (l, r, closed) in laws.items():
        for p, q, rev in ((l, r, False), (r, l, True)):
            i = s.find(p)
            while i != -1:
                if i + len(p) < len(s):
                    yield s[:i] + q + s[i + len(p):], (nm, i, rev)
                i = s.find(p, i + 1)
def path(a, b, laws=LAWS, cap=3_000_000):
    prev = {a: None}; dq = collections.deque([a])
    while dq:
        u = dq.popleft()
        if u == b: break
        for v, why in steps(u, laws):
            if v not in prev:
                prev[v] = (u, why); dq.append(v)
        if len(prev) > cap: raise RuntimeError(f'class too large {a} {b}')
    assert b in prev, (a, b)
    out = []; x = b
    while prev[x] is not None:
        u, why = prev[x]; out.append((u, x, why)); x = u
    return out[::-1]
def term(a, b, laws=LAWS):
    t = None
    for u, v, (nm, i, rev) in path(a, b, laws):
        l, r, closed = laws[nm]
        x, y = (v, u) if rev else (u, v)
        if closed: st = block(list(x), i, len(l), list(y[i:i + len(r)]), nm)
        else: st = block(list(x), i, len(l) + 1, list(y[i:i + len(r) + 1]), f'({APPLY.get(nm, nm)} {x[i + len(l)]})')
        t = trans(t, symm(st) if rev else st)
    return t
def rebr(e, x, y):
    """K (tri R(e) x y) R(e + [x, y]) for a closed word e of odd length"""
    if len(e) == 1: return f'({REFL} (tri {e[0]} {x} {y}))'
    if len(e) == 3: return f'(glue {e[0]} {e[1]} {e[2]} {x} {y})'
    return trans(f'(glue {e[0]} {e[1]} {R(e[2:])} {x} {y})', f'(c3 _ _ {e[0]} {e[1]} {rebr(e[2:], x, y)})')
def pull_front(pre, u, v, h):
    """K R(pre + u) R(pre + v) -> K R(u) R(v), pre of even length: pullF two letters at a time"""
    for k in range(0, len(pre), 2):
        h = f'(pullF {pre[k]} {pre[k + 1]} {R(list(pre[k + 2:]) + list(u))} {R(list(pre[k + 2:]) + list(v))} {h})'
    return h
RULES = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rules.lean.txt')).read()
def used_of(t, names=ALL): return [l for l in names if f' {l} ' in f' {t} '.replace('(', ' ').replace(')', ' ')]
HEAD = '{Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}'
# the eleven lines, and how each hypothesis of CollapseL1 is read over them
SIX = ['carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT', 'meet', 'nest']
def binders(text):
    out_, i = {}, 0
    while True:
        j = text.find('(', i)
        if j == -1: return out_
        m = re.match(r'\((\w+) : ', text[j:])
        if not m: i = j + 1; continue
        d, k = 0, j
        while True:
            d += {'(': 1, ')': -1}.get(text[k], 0)
            if d == 0: break
            k += 1
        out_[m.group(1)] = text[j:k + 1]; i = k + 1
def prelude_binders(pre):
    pb = {n: b for n, b in binders(open(pre).read()).items() if n in SIX}
    assert sorted(pb) == sorted(SIX), sorted(pb)
    return pb
CORE = 'carry pullF pullB meet nest'
C1, C3, GLUE = (f'(Base6.{n}_of {CORE})' for n in ('c1', 'c3', 'glue'))
def exo(e):
    """the line e, a closed tie at its pivot in the prelude, at every word (Base6.exch_of)"""
    return f'(Base6.exch_of {CORE} {e})'
LAPARGS = f'{C1} carry {C3} pullF pullB {exo("eBTF")} meet {GLUE} nest {exo("eFTB")} {exo("eTBF")}'
MAP = {'c1': (CORE, C1), 'c2': ('carry', 'carry'), 'c3': (CORE, C3), 'glue': (CORE, GLUE),
       'meet': ('meet', 'meet'), 'nest': ('nest', 'nest'), 'pullF': ('pullF', 'pullF'), 'pullB': ('pullB', 'pullB'),
       'lapF': (CORE + ' eBTF eFTB eTBF', f'T (RG.Orb3.lapF {LAPARGS} T)'),
       'lapB': (CORE + ' eBTF eFTB eTBF', f'T (RG.Orb3.lapB {LAPARGS} T)')}
for _e in ['eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT']: MAP[_e] = (CORE + ' ' + _e, exo(_e))
