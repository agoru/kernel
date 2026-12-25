"""Generate the modules `CollapseL1` and `CollapseForms`: ties over the eleven lines
(prelude/Prelude.lean). Each theorem is a Horn statement `premise -> conclusion` proved by the lines alone:
no denial is written.

(1) Two frames as a renaming. The closing of TTB at one lap, `forall w, X X w ~ T^6 w` (X = TTB; as the premise of
    `tf_open_fwd`, the tie in front of one word `w0`, carried to every word by `Spine.Six.tail6`), is equivalent to the
    agreement of two frames at X: the reading `sigma_5 . rev` (each letter to its fifth power, the word reversed) and the
    identity shifted by two laps, `B^5 T^10 ~ T^12 X` (closed words of length 15). Both directions compiled
    (`tf_open_fwd`, `tf_open_bwd`). A two-frame agreement is one more tie, not a new kind of statement.
(2) Mirror and reversal. At every word m the antipode identity `sigma_5(m) rev(m) w ~ T^(6|m|) w` is a chain
    (`zig_*`, by one letter at a time: the lap of the letter, and the letter passing a lap). Hence, per pair (u, v),
    `sigma_5 u ~ sigma_5 v` iff `rev u ~ rev v` (`mir_rev_*`, `rev_mir_*`): mirror cancellation is the reversal symmetry
    of the tie, read across two frames. Compiled at the pair (TBFTT, FTTBF).
(3) Collapse forms at length 3. For each of the 240 pairs (u, v) of words of length 3 whose tie collapses the letters,
    `K u v -> K T F`, found by a bounded saturation of the lines with the premise (words of length <= 7) and written as
    its explanation: every union is an exchange or the premise in a context, or a cancellation (pullF, pullB, or the act
    reflecting: carry, nest, pullF, pullB) of a tie found before. The other 111 pairs have no collapse form.
len3.json lists the pairs of length 3 and their collapse targets.
Usage: gen_collapse.py prelude/Prelude.lean results/src/collapse/len3.json OUT    (from the Lean folder; OUT a folder)"""
import itertools, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rw import (LAWS, ALL, LAWTYPE, R, trans, symm, term, pull_front, rebr, block, expose, RULES, used_of, HEAD, SIX,
                prelude_binders, MAP, MID, REFL, APPLY)
PRE, LEN3, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
T6 = 'T' * 6
EXL = {k: v for k, v in LAWS.items() if k.startswith('e')}


def htype(l, r, closed):
    return f'K {R(list(l))} {R(list(r))}' if closed else f'∀ w : Word, K {R(list(l) + ["w"])} {R(list(r) + ["w"])}'


def pull_back(eu, ev, tail, h):
    """K R(eu + tail) R(ev + tail) -> K R(eu) R(ev), tail of even length: pullB two letters at a time"""
    assert len(tail) % 2 == 0
    while tail:
        x, y = tail[-2], tail[-1]; tail = tail[:-2]
        e1, e2 = eu + tail, ev + tail
        h = (f'(pullB {x} {y} {R(e1)} {R(e2)} '
             f'{trans(rebr(e1, x, y), trans(h, symm(rebr(e2, x, y))))})')
    return h


def midc(c, M1, M2, t, h):
    """K (tri c M1 t) (tri c M2 t) -> K M1 M2: the act reflects the tie (carry, nest, pullF, pullB)"""
    inner = trans(symm(f'({MID} {c} {c} {M1} {t} {t})'), trans(f'(c2 _ _ {c} {t} {h})', f'({MID} {c} {c} {M2} {t} {t})'))
    return f'(pullB {t} {t} {M1} {M2} (pullF {c} {c} (tri {M1} {t} {t}) (tri {M2} {t} {t}) {inner}))'


def strip(a, b, i, j, h):
    """K R(a) R(b), a and b sharing the front a[:i] and the back a[len-j:], i + j even -> K of the middles"""
    assert (i + j) % 2 == 0 and a[:i] == b[:i] and a[len(a) - j:] == b[len(b) - j:]
    fe, be = i - i % 2, j - j % 2
    h = pull_front(a[:fe], a[fe:], b[fe:], h)
    a, b = a[fe:], b[fe:]
    if be:
        h = pull_back(a[:len(a) - be], b[:len(b) - be], a[len(a) - be:], h)
        a, b = a[:len(a) - be], b[:len(b) - be]
    if i % 2:
        m1, m2 = a[1:-1], b[1:-1]
        h = trans(symm(expose(a, 1, len(m1))), trans(h, expose(b, 1, len(m2))))
        h = midc(a[0], R(m1), R(m2), a[-1], h)
    return h


THMS = []  # name, doc, hypothesis type or None, statement, term

# ---- (1) TTB: the closing at one lap and the agreement of two frames ------------------------------------------------
X = 'TTB'
P, Q = 'T' * 12 + X, 'BBBBB' + 'T' * 10  # T^12 X (identity, two laps on) and sigma_5(rev X)
assert Q == ''.join(c * 5 for c in X[::-1])
HX = htype(X + X, T6, False)
# the premise of tf_open_fwd: the closing in front of one word w0, carried to every word by Spine.Six.tail6
HX0 = ('w0', f'K {R(list(X + X) + ["w0"])} {R(list(T6) + ["w0"])}')
APPLY['h'] = 'Spine.Six.tail6 c2 pullF pullB meet nest h'
t1 = term(P + X + 'w', 'T' * 18 + 'w', {'h': (X + X, T6, False)})
t2 = term(Q + X + 'w', 'T' * 18 + 'w', LAWS)
tw = f'((fun w : Word => {trans(t1, symm(t2))}) T)'
THMS.append(('tf_open_fwd', 'the closing of `X = TTB` at one lap, in front of one word `w0`, gives the two frames '
             '`sigma_5 . rev` and `T^12 .` agreeing at `X`: `X X w ~ T^6 w` at `T^12 X X w`, the exchanges carry '
             '`B^5 T^10 X w` to `T^18 w`, and the pull back strips the tail `X T`', HX0, f'K {R(P)} {R(Q)}',
             pull_back(P, Q, X + 'T', tw)))
t3 = term(P + X + 'w', Q + X + 'w', {'h': (P, Q, True)})
THMS.append(('tf_open_bwd', 'the two frames `sigma_5 . rev` and `T^12 .` agreeing at `X = TTB` close `X` at one lap: '
             'the agreement at the front of `T^12 X X w`, the exchanges, and pullF strips `T^12`',
             htype(P, Q, True), HX, 'fun w : Word => ' + pull_front('T' * 12, X + X + 'w', T6 + 'w', trans(t3, t2))))


# ---- (7) the antipode identity, mirror and reversal -----------------------------------------------------------------
def sig(m): return ''.join(c * 5 for c in m)


def ztype(m): return htype(sig(m) + m[::-1], 'T' * (6 * len(m)), False)


PASS = {'F': ('eFTB', 'eBTF'), 'B': ('eBTF', 'eFTB')}  # a letter passing T^6: two exchanges, back to itself
ZT = {}


def run_steps(s, seq, laws):
    """the term of K R(s) R(s') along the steps seq = [(law, position)], each law over every tail, forward"""
    t = None
    for nm, i in seq:
        l, r, closed = laws[nm]
        assert s[i:i + len(l)] == l and not closed and i + len(l) < len(s), (s, nm, i)
        y = s[:i] + r + s[i + len(l):]
        t = trans(t, block(list(s), i, len(l) + 1, list(y[i:i + len(r) + 1]), f'({APPLY.get(nm, nm)} {s[i + len(l)]})'))
        s = y
    return s, t


def zterm(m):
    """forall w, K R(sigma_5(m) rev(m) w) R(T^(6|m|) w): the antipode identity at m, one letter at a time. At m = x m',
    the identity at m' inside (`zp`), each of the five front letters x passes the laps (two exchanges per lap), and the
    lap of x closes x^6"""
    if m in ZT: return ZT[m]
    x = m[0]
    if len(m) == 1:
        t = f'(fun w : Word => {REFL} {R(T6 + "w")})' if x == 'T' else f'({APPLY["lap" + x]})'
    else:
        m1, k = m[1:], len(m) - 1
        laws = dict(LAWS); laws['zp'] = (sig(m1) + m1[::-1], 'T' * (6 * k), False)
        seq = [('zp', 5)]
        if x != 'T':
            for j in range(4, -1, -1):
                pos = j
                for _ in range(k):
                    seq += [(PASS[x][0], pos), (PASS[x][1], pos + 3)]; pos += 6
            seq.append(('lap' + x, 6 * k))
        end, pt = run_steps(sig(m) + m[::-1] + 'w', seq, laws)
        assert end == 'T' * (6 * len(m)) + 'w', (m, end)
        t = f'((fun (zp : {ztype(m1)}) => fun w : Word => {pt}) {zterm(m1)})'
    ZT[m] = t
    return t


U, V = 'TBFTT', 'FTTBF'
for m in (U, V):
    THMS.append((f'zig_{m}', f'the antipode identity at `{m}`: `sigma_5({m}) rev({m}) w ~ T^{6 * len(m)} w`, one letter '
                 f'at a time (the letter`s lap, and the letter passing a lap)', None, ztype(m), zterm(m)))
su, sv, ru, rv = sig(U), sig(V), U[::-1], V[::-1]
ZUV = f'(fun (zu : {ztype(U)}) (zv : {ztype(V)}) => BODY) {zterm(U)} {zterm(V)}'
# mirror -> reversal
A, B_, C = su + ru + 'w', sv + ru + 'w', sv + rv + 'w'
kbc = trans(symm(term(A, B_, {'h': (su, sv, True)})), trans('(zu w)', symm('(zv w)')))
body = strip(sv + ru + 'T', sv + rv + 'T', len(sv), 1, f'((fun w : Word => {kbc}) T)')
THMS.append((f'mir_rev_{U}_{V}', f'mirror to reversal at `({U}, {V})`: `sigma_5 u ~ sigma_5 v` gives `rev u ~ rev v` '
             f'(the antipode identity at both, then the pull back of `sigma_5 v` in front and `T` behind)',
             htype(su, sv, True), f'K {R(ru)} {R(rv)}', '(' + ZUV.replace('BODY', body) + ')'))
A2, C2 = su + rv + 'w', sv + rv + 'w'
kac = trans(symm(term(A, A2, {'h': (ru, rv, True)})), trans('(zu w)', symm('(zv w)')))
body = pull_back(su, sv, rv + 'T', f'((fun w : Word => {kac}) T)')
THMS.append((f'rev_mir_{U}_{V}', f'reversal to mirror at `({U}, {V})`: `rev u ~ rev v` gives `sigma_5 u ~ sigma_5 v`',
             htype(ru, rv, True), f'K {R(su)} {R(sv)}', '(' + ZUV.replace('BODY', body) + ')'))


# ---- (4) collapse forms at length 3, by an explained saturation -----------------------------------------------------
class Sat:
    """the bounded saturation, recording why each union was made (a proof forest)"""
    def __init__(self, u, v, N):
        self.u, self.v, self.N = u, v, N
        self.par, self.adj, self.edges = {}, {}, []

    def find(self, a):
        p = self.par
        while p.get(a, a) != a:
            p[a] = p.get(p[a], p[a]); a = p[a]
        return a

    def union(self, a, b, why):
        ra, rb = self.find(a), self.find(b)
        if ra == rb: return None
        if ra > rb: ra, rb = rb, ra
        self.par[rb] = ra
        e = len(self.edges); self.edges.append((a, b, why))
        self.adj.setdefault(a, []).append((b, e)); self.adj.setdefault(b, []).append((a, e))
        return e

    def explain(self, a, b):
        prev = {a: None}; st = [a]
        while st:
            x = st.pop()
            if x == b: break
            for y, e in self.adj.get(x, []):
                if y not in prev: prev[y] = (x, e); st.append(y)
        out, x = [], b
        while prev[x] is not None:
            y, e = prev[x]; out.append((e, self.edges[e][0] == y)); x = y
        return out[::-1]

    def run(self):
        N = self.N
        words = lambda n: (''.join(t) for t in itertools.product('TFB', repeat=n))
        base = [(EXL[nm][0] + x, EXL[nm][1] + x, ('ex', nm, x)) for nm in EXL for x in 'TFB']
        base.append((self.u, self.v, ('h',)))
        pending, done = list(base), set()
        while True:
            changed = False
            while pending:
                l, r, src = pending.pop()
                if (l, r) in done: continue
                done.add((l, r))
                for m in range(0, N - len(l) + 1, 2):
                    for i in range(m + 1):
                        for p in words(i):
                            for s in words(m - i):
                                if self.union(p + l + s, p + r + s, ('ctx', src, l, r, p, s)) is not None:
                                    changed = True
            if self.find('T') == self.find('F'): return True
            classes = {}
            for a in list(self.par): classes.setdefault(self.find(a), set()).add(a)
            new = []
            for rep, mem in classes.items():
                if len(mem) < 2: continue
                k = len(rep)
                for i in range(k):
                    for j in range(k - i):
                        if (i + j) % 2 or i + j == 0 or k - i - j < 1: continue
                        buck = {}
                        for a in sorted(mem): buck.setdefault((a[:i], a[k - j:]), []).append(a)
                        for full in buck.values():
                            for y in full[1:]:
                                a, b = full[0][i:k - j], y[i:k - j]
                                if self.union(a, b, ('cancel', full[0], y, i, j)) is not None:
                                    new.append((a, b, ('edge', a, b))); changed = True
            pending.extend(new)
            if self.find('T') == self.find('F'): return True
            if not changed and not pending: return False

    def proof(self):
        """have-lines and the final term of K T F"""
        names, lines = {}, []
        key = {}  # (l, r) of a derived edge -> edge id
        for e, (a, b, why) in enumerate(self.edges):
            if why[0] == 'cancel': key[(a, b)] = e

        def chain(a, b):
            t = None
            for e, fwd in self.explain(a, b):
                n = pf(e)
                t = trans(t, n if fwd else symm(n))
            return t

        def pf(e):
            if e in names: return names[e]
            a, b, why = self.edges[e]
            if why[0] == 'ctx':
                _, src, l, r, p, s = why
                if src[0] == 'ex':
                    nm, x = src[1], src[2]
                    t = block(list(a), len(p), len(l), list(r), f'({nm} {x})')
                elif src[0] == 'h':
                    t = block(list(a), len(p), len(l), list(r), 'h')
                else:
                    t = block(list(a), len(p), len(l), list(r), pf(key[(src[1], src[2])]))
            else:
                _, A_, B2, i, j = why
                t = strip(A_, B2, i, j, chain(A_, B2))
            n = f'q{len(lines)}'
            lines.append(f'have {n} : K {R(a)} {R(b)} := {t}')
            names[e] = n
            return n
        fin = chain('T', 'F')
        return lines, fin


L3 = json.load(open(LEN3))
COL3 = []
for u, v in L3['collapse']:
    s = Sat(u, v, 7)
    assert s.run(), (u, v)
    lines, fin = s.proof()
    body = '\n  '.join(lines + [fin])
    THMS.append((f'col3_{u}_{v}', f'the tie `{u} ~ {v}` ties `T` and `F` ({len(lines)} steps of the lines, words of '
                 f'length at most 7)', htype(u, v, True), 'K T F', body))
    COL3.append(len(lines))

# ---- write ----------------------------------------------------------------------------------------------------------
NAMES = ALL + ['h']
for _x in 'FB': LAWTYPE.setdefault(f'lap{_x}', LAWTYPE[f'lap{_x}'])
out = ['module', '', 'prelude', 'public import SpineSix', '',
       '/-! Two frames as a renaming (TTB), the antipode identity and mirror iff reversal per pair, and the collapse forms',
       'at length 3, over the act `tri` and the tie `K`, with letters `F B T`, from the base lines, the six exchanges and',
       'both laps (theorems of the eleven lines, `CollapseForms.lean`; each lap a tie in front of one word, `lapF` in',
       'front of `wF` and `lapB` in front of `wB`, which `Spine.Six.tail6` carries to every word), and the premise `h`',
       'where there is one (generated by `results/src/collapse/gen_collapse.py`). No axiom. -/', '',
       'set_option autoImplicit false', 'set_option maxRecDepth 4096', '', '@[expose] public section', '',
       'namespace Tristar3', 'namespace Collapse', 'namespace L1', '', RULES]
USED, LETS = {}, {}
def hbinder(hyp):
    """the premise's binders: `(h : type)`, or `(w0 : Word) (h : type)` for a tie in front of the one word w0"""
    if not hyp: return ''
    if isinstance(hyp, tuple): return f'({hyp[0]} : Word) (h : {hyp[1]})'
    return f'(h : {hyp})'


def hargs(hyp):
    """the premise's arguments, in the order of `hbinder`"""
    if not hyp: return ''
    return f' {hyp[0]} h' if isinstance(hyp, tuple) else ' h'


for nm, doc, hyp, stmt, t in THMS:
    used = [l for l in used_of(t, NAMES) if l != 'h']
    hb = hbinder(hyp)
    txt = stmt + ' ' + t + ' ' + ' '.join(LAWTYPE[l] for l in used) + ' ' + hb
    lets = [c for c in 'FBT' if re.search(rf'\b{c}\b', txt)]
    USED[nm], LETS[nm] = used, lets
    out.append(f'/-- {doc} -/\ntheorem {nm} {HEAD} {{{" ".join(lets)} : Word}}\n    ' +
               ' '.join(LAWTYPE[l] for l in used) + (f'\n    {hb}' if hb else '') + f' :\n    {stmt} :=\n  {t}\n')
out += ['end L1', 'end Collapse', 'end Tristar3', '']
open(os.path.join(OUT, 'CollapseL1.lean'), 'w').write('\n'.join(out))
PB = prelude_binders(PRE)
o6 = ['module', '', 'prelude', 'public import CollapseL1', 'public import Orb3', 'public import Base6', '',
      '/-! Each theorem of `CollapseL1` read over exactly the lines of the prelude it rests on, under their names and',
      'types there, with its premise `h` where there is one: two frames as a renaming (`tf_open_*`), mirror cancellation',
      'and the reversal per pair (`zig_*`, `mir_rev_*`, `rev_mir_*`), and the collapse forms of the pairs of words of three',
      'letters whose tie collapses the letters (`col3_*`). No axiom (generated by `results/src/collapse/gen_collapse.py`). -/', '',
      'set_option autoImplicit false', '', '@[expose] public section', '', 'namespace Tristar3', 'namespace Collapse',
      'namespace Six', '']
report = []
for nm, doc, hyp, stmt, t in THMS:
    six = set()
    for n in USED[nm]: six |= set(MAP[n][0].split())
    six = [n for n in SIX if n in six]
    hb = hbinder(hyp)
    txt = stmt + ' ' + hb + ' ' + ' '.join(PB[n] for n in six)
    lets = [c for c in 'FBT' if re.search(rf'\b{c}\b', txt)]
    args = ' '.join(MAP[n][1] for n in USED[nm])
    o6.append(f'/-- {doc} -/\ntheorem {nm} {HEAD} {{{" ".join(lets)} : Word}}\n    ' + ' '.join(PB[n] for n in six) +
              (f'\n    {hb}' if hb else '') + f' :\n    {stmt} :=\n  @L1.{nm} Word tri K {" ".join(LETS[nm])} {args}'
              + hargs(hyp) + '\n')
    report.append(f'{nm}\t{" ".join(six)}')
o6 += ['end Six', 'end Collapse', 'end Tristar3', '']
open(os.path.join(OUT, 'CollapseForms.lean'), 'w').write('\n'.join(o6))
print(f'NATIVE: {len(THMS)} theorems generated; length-3 collapse forms {len(COL3)}, steps min {min(COL3)} '
      f'max {max(COL3)} total {sum(COL3)}')
