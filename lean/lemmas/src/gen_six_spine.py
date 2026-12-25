"""The kernel's theorems on the spine: write SixSpine.lean, every reading of SixRead (the kernel's 830 over the eleven
lines) proved from the spine alone, each over exactly the lines its reading takes. Usage:
  gen_six_spine.py SIXREAD SPINECLO SPINEORB SPINECOR SPINEFRAMECOR ANY3 OUT.lean OUT.tsv

Each theorem is written with the letters and the lines of its reading in SixRead (its `include`), so that its
statement, the letters and the lines it takes included, is the reading's. Its proof is the first of these that is a proof over those lines:
  - clo, orb, cor: its proof in SpineClo (the relabellings read as frames, the ties of strings closed under the place
    and the chain), else in SpineOrb, else in SpineCor; a call of an earlier tie passes that tie's lines in SixRead:
    those the call passes where the tie takes them there, else their images under the relabelling of the call;
  - frame (the 19 of SpineFrameCor): the theorem it reads at the cubes, the fifth powers or the fifth powers of the
    fifth powers, applied at the frame's words, each exchange there the reading that is that exchange at the frame
    (`colour_F_*` at the cubes, `lv5F_*` at the fifth powers, `lv5F_*` read at the fifth powers at the fifth powers of
    the fifth powers), each line passed as its tie there, that reading at the frame's word of its pivot, as
    gen_frames.py reads every theorem at a frame;
  - relabel: an earlier theorem read at a relabelling of the letters, its lines passed as their images;
  - chain: a tie of strings, a chain of the reading's exchanges at the places of the string (breadth first from both
    ends, the first chain met), written as gen_closure.py writes a chain, each exchange (a tie at its pivot) read at
    every word by `Base6.exch_of`.
In place of any of these, where it is at most as long: centre, a tie of strings as a chain of at most four steps through
the lemmas of SpineCentre (the turn p³ q³ ~ q³ r³ from one exchange, the pass p q⁶ ~ q⁶ p of a load from two, the lap
q⁶ ~ p⁶ from three, each exchange passed at every word by `Base6.exch_of`) and the reading's exchanges, each at its place (the place lemma of its length at an odd place),
with a lemma among its steps.
An exchange a proof names and the reading does not take is its derivation by Any3 from three exchanges the reading
takes (the first theorem of Any3, in its order, whose lines the reading takes); a proof that names another line or
letter is not one over the reading's lines. A theorem is written once every theorem its proof names is written; no proof names
SpineClo, SpineOrb, SpineCor, SixCube3, SixFifth3 or a kernel proof, and none has an axiom. The statements, the lines
included, are compared with the readings' by axioms/SameLemmas.lean.
OUT.tsv: name, kind, the reading's exchanges, the exchanges derived by Any3, chars of the proof."""
import itertools, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import corparse as cp

SIXREAD, CLO, ORB, COR, FRAMECOR, ANY3, OUT, TSV = sys.argv[1:9]
STRUCT = ['carry', 'pullF', 'pullB', 'meet', 'nest']
EX = ['eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT']
LINES = ['carry', 'pullF', 'pullB'] + EX + ['meet', 'nest']
LET = ['F', 'B', 'T']
CODE = {'FTB': 'yx', 'BTF': 'zx', 'TFB': 'xy', 'BFT': 'zy', 'TBF': 'xz', 'FBT': 'yz'}
R6 = '(Base6.refl meet nest pullF)'
L5 = 'carry pullF pullB meet nest'


def tok(v):
    return re.compile(r'(?<![\w.@\'])' + re.escape(v) + r'(?![\w\'])')


TOK = {v: tok(v) for v in LINES + LET}

# the readings: the letters and the lines each takes (every one its body names)
six = open(SIXREAD, encoding='utf-8').read()
bodies = dict(re.findall(r'^def (\S+) := (.*)$', six, re.M))
assert len(bodies) == 830, len(bodies)
reading = {n: [v for v in LINES if TOK[v].search(b)] for n, b in bodies.items()}
letters = {n: [v for v in LET if TOK[v].search(b)] for n, b in bodies.items()}
assert all(b.startswith(f'@Tristar3.{n} Word ') and ' K ' in b for n, b in bodies.items())

# Any3: each non-cyclic triple and the exchange it gives
any3 = [tuple('e' + x for x in m.split('_'))
        for m in re.findall(r'^theorem of_(\w+) ', open(ANY3, encoding='utf-8').read(), re.M)]
assert len(any3) == 54, len(any3)


def derive(e, have):
    for a, b, c, d in any3:
        if d == e and {a, b, c} | set(STRUCT) <= set(have):
            return f'(RG.Any3.of_{a[1:]}_{b[1:]}_{c[1:]}_{d[1:]} {L5} {a} {b} {c})'
    return None


def close(n, body):
    """the proof over the reading's lines, each exchange it does not take derived by Any3; None if there is none"""
    got = []
    for e in EX:
        if e not in reading[n] and TOK[e].search(body):
            d = derive(e, reading[n])
            if d is None:
                return None, None
            body = TOK[e].sub(lambda _m: d, body)
            got.append(e)
    if any(v not in reading[n] for v in LINES if TOK[v].search(body)) or \
            any(v not in letters[n] for v in LET if TOK[v].search(body)):
        return None, None
    return body, got


def term_at(s, i):
    while s[i] == ' ':
        i += 1
    if s[i] == '(':
        d, j = 0, i
        while True:
            d += {'(': 1, ')': -1}.get(s[j], 0)
            if d == 0:
                return s[i:j + 1], j + 1
            j += 1
    j = i
    while j < len(s) and s[j] not in ' ()':
        j += 1
    return s[i:j], j


def params(n):
    return ['tri'] + letters[n] + ['K'] + reading[n]


def image(v, sig):
    return v if v in STRUCT else 'e' + ''.join(sig[c] for c in v[1:])


def load(path, prefix):
    src = open(path, encoding='utf-8').read()
    _, ths = cp.parse(path)
    ths = [t for t in ths if not t['name'].endswith('_reading')]
    args = {t['name']: cp.args_of(t) for t in ths}
    return src, {t['name']: t for t in ths}, args, re.compile(r'(@?)' + prefix + r'\.([\w\']+)')


def retarget(body, args, call):
    """each call of an earlier tie: the tie in Kernel, passed its lines in SixRead"""
    out, i = [], 0
    while True:
        m = call.search(body, i)
        if not m:
            out.append(body[i:])
            return ''.join(out)
        out.append(body[i:m.start()])
        at, M = m.groups()
        j = m.end()
        if at:
            w, j = term_at(body, j)
            assert w == 'Word', (M, w)
        given = {}
        for p in args[M]:
            given[p], j = term_at(body, j)
        assert given.get('tri', 'tri') == 'tri' and given.get('K', 'K') == 'K', (M, given)
        sig = {l: given[l] for l in LET if l in given}
        assert set(sig.values()) <= set(LET) and len(set(sig.values())) == len(sig), (M, sig)
        free = [l for l in LET if l not in sig.values()]
        for l in LET:
            if l not in sig:
                sig[l] = free.pop(0)
        a = ['tri'] + [sig[l] for l in letters[M]] + ['K'] + [given.get(v, image(v, sig)) for v in reading[M]]
        out.append(f'{at}Kernel.{M} ' + ('Word ' if at else '') + ' '.join(a))
        i = j


clo_src, clo, clo_args, clo_call = load(CLO, 'Clo')
_, orb, orb_args, orb_call = load(ORB, 'Orb')
_, cor, cor_args, cor_call = load(COR, 'Cor')
_, fcor, _, _ = load(FRAMECOR, 'Cor')
cp.signature(clo_src)
stmt = {n: (t['binders'], t['stmt']) for n, t in list(clo.items()) + list(fcor.items())}
docs = {n: t['doc'] for n, t in list(clo.items()) + list(fcor.items())}
order = list(clo) + list(fcor)
assert sorted(order) == sorted(reading), sorted(set(reading) ^ set(order))[:10]


def cube(a):
    return f'(tri {a} {a} {a})'


def fifth(a):
    return f'(tri {a} {a} (tri {a} {a} {a}))'


WORDS = {'cube': cube, 'fifth': fifth, 'fifth2': lambda a: fifth(fifth(a))}


def clause(kind, e):
    """the exchange e at the frame, at every word: a reading of SixRead"""
    n = ('colour_F_' if kind == 'cube' else 'lv5F_') + CODE[e[1:]]
    if kind != 'fifth2':
        return f'(Kernel.{n} {" ".join(params(n))})'
    return (f'(Kernel.{n} tri {" ".join(fifth(l) for l in letters[n])} K '
            + ' '.join(v if v in STRUCT else tie('fifth', v) for v in reading[n]) + ')')


def tie(kind, e):
    """the line e at the frame: its tie, the clause at the frame's word of its pivot"""
    return f'({clause(kind, e)[1:-1]} {WORDS[kind](e[2])})'


def frame_body(n):
    t = fcor[n]
    m = re.match(r'\(Cor\.([\w\']+) tri ', t['body'])
    M, j = m.group(1), m.end() - 1
    fw = []
    for _ in LET:
        a, j = term_at(t['body'], j)
        fw.append(a)
    word = WORDS
    kinds = [k for k, f in word.items() if fw == [f(l) for l in LET]]
    assert len(kinds) == 1, (n, fw)
    k = kinds[0]
    nexp = sum(len(g.split()) for g in re.findall(r'\(([^():]*?) :', stmt[M][0]))
    a = ['tri'] + [word[k](l) for l in letters[M]] + ['K'] + [v if v in STRUCT else tie(k, v) for v in reading[M]]
    what = {'cube': 'the cubes', 'fifth': 'the fifth powers', 'fifth2': 'the fifth powers of the fifth powers'}[k]
    return f'(Kernel.{M} ' + ' '.join(a + ['_'] * nexp) + ')', f'`{n}`: `{M}` read at the frame of {what}'


def relabel(s, p):
    return re.sub(r'\b([FBT])\b', lambda m: p[m.group(1)], s)


def relabels(n, done):
    b, s = stmt[n]
    names = cp.binder_names(b)
    for M in done:
        for perm in itertools.permutations(LET):
            p = dict(zip(LET, perm))
            if (relabel(stmt[M][0], p), relabel(stmt[M][1], p)) == (b, s):
                a = ['Word', 'tri'] + [p[l] for l in letters[M]] + ['K'] + [image(v, p) for v in reading[M]] + names
                yield (f'@Kernel.{M} ' + ' '.join(a),
                       f'`{n}`: `{M}` read at the relabelling (F, B, T) -> ({p["F"]}, {p["B"]}, {p["T"]})')


# a tie of strings as a chain of the reading's exchanges, written as gen_closure.py writes a chain
LT = {'T': 'x', 'F': 'y', 'B': 'z'}
TL = {v: k for k, v in LT.items()}


def side(t):
    """the letters of a comb `tri a b (tri c d (... tail))`, read two at a time, and its tail"""
    toks = re.findall(r'\(|\)|[^\s()]+', t)
    def term(i):
        if toks[i] == '(':
            assert toks[i + 1] == 'tri', toks[i:i + 3]
            a, i = term(i + 2); b, i = term(i); c, i = term(i)
            return ('tri', a, b, c), i + 1
        return toks[i], i + 1
    tr, i = term(0)
    if i != len(toks):
        return None
    out = []
    while isinstance(tr, tuple):
        if isinstance(tr[1], tuple) or isinstance(tr[2], tuple):
            return None
        out += [tr[1], tr[2]]
        tr = tr[3]
    return out + [tr]


def strings(n):
    b, s = stmt[n]
    if not s.startswith('K (') or '→' in s:
        return None
    depth, cut = 0, None
    for i, c in enumerate(s[2:]):
        depth += {'(': 1, ')': -1}.get(c, 0)
        if depth == 0:
            cut = i + 3
            break
    l, r = side(s[2:cut]), side(s[cut:].strip())
    if l is None or r is None:
        return None
    i = 0
    while i < len(l) and l[i] in LT: i += 1
    j = 0
    while j < len(r) and r[j] in LT: j += 1
    a, ta, c, tc = l[:i], l[i:], r[:j], r[j:]
    if not a or ta != tc or len(a) != len(c) or cp.binder_names(b) != ta:
        return None
    return ''.join(LT[x] for x in a), ''.join(LT[x] for x in c), ta


THIRD = {('x', 'y'): 'z', ('y', 'x'): 'z', ('x', 'z'): 'y', ('z', 'x'): 'y', ('y', 'z'): 'x', ('z', 'y'): 'x'}
RULE = {}
for b_, a_ in [('y', 'x'), ('z', 'x'), ('x', 'y'), ('z', 'y'), ('x', 'z'), ('y', 'z')]:
    RULE['e' + TL[b_] + TL[a_] + TL[THIRD[(b_, a_)]]] = (b_ + a_ * 3, a_ * 3 + THIRD[(b_, a_)])


# the rules of a chain: each exchange, and the lemmas of SpineCentre at each frame of the letters (p, q, r): the
# centre `turn` (p³ q³ ~ q³ r³, from the exchange p q³ ~ q³ r), the load's `pass` (p q⁶ ~ q⁶ p before any word, from
# p q³ ~ q³ r and r q³ ~ q³ p) and the `lap` (q⁶ ~ p⁶, from r q³ ~ q³ p, r p³ ~ p³ q and q r³ ~ r³ p); a rule's `hf`
# is its tie in front of every word, given the letters of the string and the place
def ex(p, q, r):
    return 'e' + TL[p] + TL[q] + TL[r]


def exo(e):
    """the line e (a tie at its pivot) at every word"""
    return f'(Base6.exch_of {L5} {e})'


RULES = {}
for name, (u, v) in RULE.items():
    RULES[name] = dict(u=u, v=v, wild=0, needs=[name], hf=lambda full, j, name=name: exo(name))
for p, q, r in itertools.permutations('xyz'):
    f = p + q + r
    RULES['turn_' + f] = dict(u=p * 3 + q * 3, v=q * 3 + r * 3, wild=0, needs=[ex(p, q, r)],
                              hf=lambda full, j, e=ex(p, q, r): f'(Spine.Centre.turn {L5} {exo(e)})')
    RULES['pass_' + f] = dict(u=p + q * 6, v=q * 6 + p, wild=1, needs=[ex(p, q, r), ex(r, q, p)],
                              hf=lambda full, j, e1=ex(p, q, r), e2=ex(r, q, p):
                              f'(Spine.Centre.pass {L5} {exo(e1)} {exo(e2)} {TL.get(full[j + 7], full[j + 7])})')
    RULES['lap_' + f] = dict(u=q * 6, v=p * 6, wild=0, needs=[ex(r, q, p), ex(r, p, q), ex(q, r, p)],
                             hf=lambda full, j, e1=ex(r, q, p), e2=ex(r, p, q), e3=ex(q, r, p):
                             f'(Spine.Centre.lap {L5} {exo(e1)} {exo(e2)} {exo(e3)})')
LEMMAS = [k for k in RULES if k not in RULE]
SHIFT = {4: 'Spine.Six.shift4', 6: 'Spine.Six.shift6', 8: 'Spine.Shift.shift8', 10: 'Spine.Shift.shift10',
         12: 'Spine.Shift.shift12'}


def moves(s, tail, rules):
    N = len(s) + tail
    for name in rules:
        R = RULES[name]
        for d, (u, v) in (('f', (R['u'], R['v'])), ('b', (R['v'], R['u']))):
            for j in range(len(s) - len(u) + 1):
                if s[j:j + len(u)] != u:
                    continue
                rest = N - (j + len(u) + R['wild'])
                if rest < (1 if j % 2 == 0 else 2):
                    continue
                yield f'{name}:{d}:{j}', s[:j] + v + s[j + len(u):]


def bibfs(a, b, tail, rules, maxd):
    if a == b:
        return []
    fa, fb, qa, qb = {a: None}, {b: None}, [a], [b]
    for _ in range(maxd):
        sd = 0 if len(qa) <= len(qb) else 1
        q, f, g = (qa, fa, fb) if sd == 0 else (qb, fb, fa)
        nq, meet_ = [], None
        for s in q:
            for m, t in sorted(moves(s, tail, rules)):
                if t in f:
                    continue
                f[t] = (s, m); nq.append(t)
                if t in g and meet_ is None:
                    meet_ = t
            if meet_ is not None:
                break
        if sd == 0: qa = nq
        else: qb = nq
        if meet_ is not None:
            left, t = [], meet_
            while fa[t] is not None:
                s, m = fa[t]; left.append(m); t = s
            left.reverse()
            right, t = [], meet_
            while fb[t] is not None:
                s, m = fb[t]; nm, d, j = m.split(':')
                right.append(f'{nm}:{"b" if d == "f" else "f"}:{j}'); t = s
            return left + right
        if not nq:
            return None
    return None


def trans(x, y):
    return y if x is None else x if y is None else f'(Spine.trans {R6} meet {x} {y})'


def symm(h):
    return f'(Spine.symm {R6} meet {h})'


def render(a, b, tail, steps):
    show = lambda c: TL.get(c, c)
    s, states, stl = a, [], []
    for st in steps:
        m, d, j = st.split(':'); j = int(j)
        R = RULES[m]
        u, v = (R['u'], R['v']) if d == 'f' else (R['v'], R['u'])
        assert s[j:j + len(u)] == u
        full = list(s) + list(tail)
        hf, L = R['hf'](full, j), len(u) + R['wild']
        if j % 2 == 0:
            app = f'({hf[1:-1] if hf.startswith("(") else hf} _)'
            core, low = (app if d == 'f' else symm(app)), j
        else:
            n_ = show(full[j + L])   # the next word, the word the place lemma reads the tie at
            hn = f'({hf} {n_})' if d == 'f' else symm(f'({hf} {n_})')
            core, low = f'({SHIFT[L]} {L5} {hn} {show(full[j - 1])} {n_} _)', j - 1
        states.append(full); stl.append((low, core))
        s = s[:j] + v + s[j + len(u):]
    assert s == b
    def emit(i0, i1, base):
        pieces, i = [], i0
        while i < i1:
            if stl[i][0] >= base + 2:
                k = i
                while k < i1 and stl[k][0] >= base + 2: k += 1
                row = states[i][base:base + 2]
                pieces.append(f'(Base6.c3_of {L5} _ _ {show(row[0])} {show(row[1])} {emit(i, k, base + 2)})'); i = k
            else:
                pieces.append(stl[i][1]); i += 1
        body = None
        for p_ in reversed(pieces): body = p_ if body is None else trans(p_, body)
        return body
    return emit(0, len(stl), 0)


def chain(n):
    s = strings(n)
    if s is None:
        return
    a, b, tail = s
    p = bibfs(a, b, len(tail), [e for e in EX if e in reading[n]], 40)
    if p:
        yield render(a, b, tail, p), f'`{n}`: a chain of {len(p)} steps of its exchanges'


NUM = {1: 'one', 2: 'two', 3: 'three', 4: 'four'}
WORD = {'turn': ('turn', 'turns'), 'pass': ('pass', 'passes'), 'lap': ('lap', 'laps'), 'e': ('exchange', 'exchanges')}


def centre(n):
    """a chain of at most four steps with a lemma of SpineCentre among them, each lemma's exchanges the reading's or
    derived by Any3"""
    s = strings(n)
    if s is None:
        return
    a, b, tail = s
    ok = lambda k: all(e in reading[n] or derive(e, reading[n]) for e in RULES[k]['needs'])
    p = bibfs(a, b, len(tail), [e for e in EX if e in reading[n]] + [k for k in LEMMAS if ok(k)], 4)
    if p and any(st.split(':')[0] in LEMMAS for st in p):
        cnt = {}
        for st in p:
            k = st.split(':')[0].split('_')[0]
            k = 'e' if k not in WORD else k
            cnt[k] = cnt.get(k, 0) + 1
        what = ', '.join(f'{NUM.get(c, c)} {WORD[k][c > 1]}' for k, c in sorted(cnt.items(), key=lambda kc: 'tplpe'.index(kc[0][0])))
        yield render(a, b, tail, p), f'`{n}`: {what} (the centre lemmas, `SpineCentre`)'


def candidates(n, done):
    for kind, src, args, call in (('clo', clo, clo_args, clo_call), ('orb', orb, orb_args, orb_call),
                                  ('cor', cor, cor_args, cor_call)):
        if n in src:
            yield kind, retarget(src[n]['body'], args, call), docs[n]
    if n in fcor:
        yield ('frame',) + frame_body(n)
    for body, doc in relabels(n, done):
        yield 'relabel', body, doc
    for body, doc in chain(n):
        yield 'chain', body, doc


KREF = re.compile(r'Kernel\.([\w\']+)')
done, out, rows = [], [], []
pending, relaxed = list(order), False
while pending:
    # a theorem waits for the theorems its first proof over the reading's lines names; only when no theorem can be
    # written so is a later proof taken in place of one that waits
    nxt = []
    for n in pending:
        # a chain through the centre lemmas is taken where it is at most as long as the proof otherwise written, each line
        # read at every word (`(Base6.exch_of ... e)`) counted as the line's name, so that the choice does not turn on
        # the spelling of that reading
        cen = None
        for body, doc in centre(n):
            body2, got = close(n, body)
            if body2 is not None:
                cen = ('centre', body2, got, doc)
        chosen = None
        for kind, body, doc in candidates(n, [m for m in order if m in set(done)]):
            body2, got = close(n, body)
            if body2 is None:
                continue
            if cen is not None and cp.size(cen[1]) <= cp.size(body2):
                chosen = cen
                break
            deps = set(KREF.findall(body2))
            assert n not in deps, n
            if deps <= set(done):
                chosen = (kind, body2, got, doc)
                break
            if not relaxed:
                break
        else:
            chosen = cen
        if chosen is None:
            nxt.append(n)
            continue
        kind, body2, got, doc = chosen
        done.append(n)
        out.append((n, doc, stmt[n][0], stmt[n][1], body2))
        rows.append((n, kind, reading[n], got, len(body2)))
    if len(nxt) == len(pending) and relaxed:
        raise SystemExit(f'FAIL: no proof over the reading\'s lines for {nxt[:10]} ({len(nxt)})')
    relaxed = len(nxt) == len(pending)
    pending = nxt
for _, _, _, _, body in out:
    assert not re.search(r'\b(Clo|Orb|Cor|SixCube3|SixFifth3)\.', body)

sect = clo_src.split('section TriStar\n', 1)[1].split('\ninclude', 1)[0].rstrip('\n')
o = ['module', '', 'prelude', 'public import SpineSix', 'public import SpinePow', 'public import SpineShift', 'public import SpineCentre',
     'public import Any3', '',
     '/-! The kernel\'s theorems as corollaries of the general lemmas (generated by `lemmas/src/gen_six_spine.py`): each '
     'reading of `SixRead`, a theorem of the kernel over the eleven lines, proved from the lemmas '
     'of `Spine`, `SpineSix`, `SpinePow`, `SpineShift` and `SpineCentre`, over exactly the letters and the lines '
     'its reading takes, its statement the reading\'s. A proof is a chain of earlier theorems of this file, each at a '
     'place of the string or read at a relabelling of the letters; a chain of at most four steps through the centre '
     'lemmas (the turn, the pass of a load, the lap) and the exchanges; a theorem read at the frame of the cubes or of '
     'the fifth powers; or a chain of the exchanges at the places of a string. An exchange a proof names and its '
     'reading does not take is its derivation by `Any3` from three it takes. No proof names a theorem of the kernel. A '
     'corollary whose statement is that of a chain written before it, here or in a file built before this one, is that '
     'chain applied (the note below). -/', '',
     'set_option linter.unusedVariables false', 'set_option linter.unusedSectionVars false', '',
     '@[expose] public section', '', 'namespace Tristar3', 'namespace Spine', 'namespace Kernel', '',
     'section TriStar', sect, '']
for n, doc, binders, st, body in out:
    o.append(f'include {" ".join(params(n))} in')
    if doc:
        o.append(f'/-- {doc} -/')
    o.append(f'theorem {n} {binders} :\n    {st} :=\n  {body}\n')
o += ['end TriStar', '', 'end Kernel', 'end Spine', 'end Tristar3', '']
# then through ../../relabel.py, with the files built before SixSpine as earlier: a corollary that a chain written
# before it carries is that chain applied, one application
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
import relabel as rl  # noqa: E402
open(OUT, 'w', encoding='utf-8').write(
    rl.relabel('\n'.join(o), rl.priors_of(*rl.EARLIER[:rl.EARLIER.index('lemmas/SixSpine')]))[0])
with open(TSV, 'w', encoding='utf-8') as f:
    f.write('name\tkind\treading_exchanges\tby_any3\tchars\n')
    for n, k, ls, got, c in rows:
        f.write(f'{n}\t{k}\t{" ".join(v for v in ls if v in EX)}\t{" ".join(got) or "-"}\t{c}\n')
kc = {}
for r in rows:
    kc[r[1]] = kc.get(r[1], 0) + 1
print(f'SIXSPINE:{len(rows)}:' + ':'.join(f'{k}={kc.get(k, 0)}' for k in ('clo', 'orb', 'cor', 'frame', 'relabel', 'chain', 'centre'))
      + f':any3={sum(1 for r in rows if r[3])}:{sum(r[4] for r in rows)}')
