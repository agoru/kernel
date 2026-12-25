#!/usr/bin/env python3
"""Writes ClosingEquiv.lean: derivations from the lines, among them each closing of a pair of three letters with no
collapse form tied to one of four congruences.

Each theorem takes as binders the lines it uses (the prelude's own names and statements) and its tie premises, and
nothing else; no axiom. The chains over closed words are found by breadth-first search (engine.py) and written out
as terms over the lines and the derived rules of Base6.
"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from engine import *
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'common'))
from closed import close_exchanges
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

OUT = []
NAMES = []


def emit(name, doc, lines_used, extra_binders, statement, term):
    """writes the theorem with exactly the letters and the lines its text names; returns the head of its application"""
    import re
    text = statement + ' ' + term + ' ' + ' '.join(extra_binders)
    has = lambda n: re.search(rf'(?<![A-Za-z0-9_.]){n}(?![A-Za-z0-9_])', text) is not None
    letters = [c for c in 'FBT' if has(c)]
    core_names = ['carry', 'pullF', 'pullB', 'meet', 'nest']
    core = [b for n, b in zip(core_names, CORE) if has(n)]
    core_n = [n for n in core_names if has(n)]
    ex = [n for n in sorted(set(lines_used)) if has(n)]
    bs = ([f'({" ".join(letters)} : Word)'] if letters else []) + core + [EXCH_TYPE[n] for n in ex] + list(extra_binders)
    OUT.append(f'/-- {doc} -/\ntheorem {name}\n    ' + '\n    '.join(bs) + f' :\n    {statement} :=\n  {term}\n')
    NAMES.append(name)
    return ' '.join([name] + letters + core_n + ex)


def lemma_front_rule(app, l, r, uses):
    """a compiled lemma `forall w, K (comb (l + [w])) (comb (r + [w]))` used as a rule"""
    def fn(w):
        return P(comb(list(l) + [w]), comb(list(r) + [w]), f'({app} {show(w)})')
    return Rule(app.split()[0], 'front', list(l), list(r), fn=fn, uses=uses)


def uncancel(p, pl, pr, X, Y):
    """p : K (comb (pl + X + pr)) (comb (pl + Y + pr)); the pads cancelled: K (comb X) (comb Y)"""
    pl, pr = list(pl), list(pr)
    while len(pl) >= 2:
        p = pull_front(pl[0], pl[1], p)
        pl = pl[2:]
    while len(pr) >= 2:
        l = tri(comb(pl + list(X) + pr[:-2]), pr[-2], pr[-1])
        r = tri(comb(pl + list(Y) + pr[:-2]), pr[-2], pr[-1])
        p = pull_back(pr[-2], pr[-1], trans(assoc(l, p.l), p, assoc(p.r, r)))
        pr = pr[:-2]
    if pl:
        l, r = tri(pl[0], comb(X), pr[0]), tri(pl[0], comb(Y), pr[0])
        p = cancel_mid(trans(assoc(l, p.l), p, assoc(p.r, r)))
    assert p.l == comb(X) and p.r == comb(Y)
    return p


def used_exch(rules):
    return [n for r in rules for n in r.uses]


PADS = [('', '')] + [(a, b) for a in 'FBT' for b in 'FBT'] + [('', a + b) for a in 'FBT' for b in 'FBT'] \
    + [(a + b, '') for a in 'FBT' for b in 'FBT'] + [(q * 3, a) for q in 'FBT' for a in 'FBT'] + [(a, q * 3) for q in 'FBT' for a in 'FBT']


def padded_chain(X, Y, rules, limit=300000, pads=PADS):
    """K (comb X) (comb Y) by a chain between padded words and the cancellation of the pads"""
    for pl, pr in pads:
        XX, YY = list(pl) + list(X) + list(pr), list(pl) + list(Y) + list(pr)
        p, used = chain(XX, YY, rules, limit)
        if p is None:
            continue
        return uncancel(p, pl, pr, X, Y), used
    return None, None


EX = exchange_rules()

HEADER = '''module

prelude
public import Base6

/-! Derivations from the eleven lines: a pair tied in front of one word is tied in front of and behind every word; and
each pair of words of three letters with no collapse form is tied, in both directions, to one of four closings, at one
pair of each orbit. Each theorem takes the lines it uses and its tie premises as binders; no axiom, no `Init`. Written
by `results/src/equiv/gen_equiv.py`; the chains over closed words were found by search, and Lean checks them. -/

@[expose] public section

namespace Tristar3
namespace ClosingEquiv

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- the middle place cancels (as `PreludePlaces.cancel_2`) -/
theorem mid (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a c u v : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c a _ _ (Base6.trans meet nest pullF (nest a a u c a)
    (Base6.trans meet nest pullF (carry _ _ a a h) (Base6.symm meet nest pullF (nest a a v c a)))))
'''

# ---------------------------------------------------------------------------------------------------------------
# 1. a tie of two "pairs" in front of one word holds behind every word and in front of every word
#    (L, R two-leaf strings; the premise K [l1 l2 w] [r1 r2 w])
def pair_everywhere(prefix, doc_pair, l, r):
    """l, r: two leaves each. hyp h : K [l w] [r w]. emits <prefix>_behind (for every x, K [x l] [x r]) and
    <prefix>_front (for every q, K [l q] [r q])."""
    hyp = Rule('h', 'word', l + ['w'], r + ['w'], proof=P(comb(l + ['w']), comb(r + ['w']), 'h'))
    # behind: flat x l w y at index 1
    X = ['x'] + l + ['w', 'w']
    p = step(X, 1, hyp)
    Xn = ['x'] + r + ['w', 'w']
    lt = tri(comb(['x'] + l), 'w', 'w')
    rt = tri(comb(['x'] + r), 'w', 'w')
    p = pull_back('w', 'w', trans(assoc(lt, p.l), p, assoc(p.r, rt)))
    hb = f'(h : K {show(comb(l + ["w"]))} {show(comb(r + ["w"]))})'
    vars_ = sorted(set(l + r) - set('FBT'))
    vb = (f'({" ".join(vars_ + ["w"])} : Word)')
    app_b = emit(f'{prefix}_behind', f'{doc_pair}, tied in front of one word, is tied behind every word', [], [vb, hb],
         f'∀ x : Word, K {show(p.l)} {show(p.r)}', f'fun x => {p.lean()}')
    # front: the behind proof rebuilt at x = w, then flat w w l q -> pull front
    X2 = ['w'] + l + ['w', 'w']
    p2 = step(X2, 1, hyp)
    lt2 = tri(comb(['w'] + l), 'w', 'w'); rt2 = tri(comb(['w'] + r), 'w', 'w')
    p2 = pull_back('w', 'w', trans(assoc(lt2, p2.l), p2, assoc(p2.r, rt2)))
    behind = Rule('hb', 'word', ['w'] + l, ['w'] + r, proof=p2)
    X3 = ['w', 'w'] + l + ['q']
    p3 = step(X3, 1, behind)
    p3 = pull_front('w', 'w', p3)
    app_f = emit(f'{prefix}_front', f'{doc_pair}, tied in front of one word, is tied in front of every word', [], [vb, hb],
         f'∀ q : Word, K {show(p3.l)} {show(p3.r)}', f'fun q => {p3.lean()}')
    return app_b, app_f


SQ_BEHIND, SQ_FRONT = pair_everywhere('sq', 'the squares of two words', ['u', 'u'], ['v', 'v'])
COMM_BEHIND, COMM_FRONT = pair_everywhere('comm', 'two words in the two orders', ['u', 'v'], ['v', 'u'])

OUT.append('''/-- the palindrome cancellation where both palindromes are braids, `[u x u] ~ [x u x]` and `[v x v] ~ [x v x]`,
is a theorem of the carrier and the centre: the middle place cancels. -/
theorem cuxu_braided
    ''' + binders([], ['(u v x : Word)', '(h : K (tri u x u) (tri v x v))', '(hu : K (tri u x u) (tri x u x))', '(hv : K (tri v x v) (tri x v x))']) + ''' :
    K u v :=
  mid carry pullF pullB meet nest x x u v
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF hu) (Base6.trans meet nest pullF h hv))
''')
NAMES.append('cuxu_braided')

OUT.append('''/-- two frames with the same front and the same cube have the same back: `[p q [q q w]]` tied to `[q q [q r w]]`
and to `[q q [q r' w]]` gives `r ~ r'`. No exchange line is named: `p`, `q`, `r`, `r'` are words. -/
theorem third_load
    ''' + binders([], ['(p q r r\' w : Word)', '(h : K (tri p q (tri q q w)) (tri q q (tri q r w)))', '(h\' : K (tri p q (tri q q w)) (tri q q (tri q r\' w)))']) + ''' :
    K r r' :=
  mid carry pullF pullB meet nest q w r r'
    (pullF q q _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF h) h'))
''')
NAMES.append('third_load')

# ---------------------------------------------------------------------------------------------------------------
# 2b. the shared lap: the sixth powers of two letters are tied in front of every word
LAPS = []
for a, b in (('F', 'B'), ('F', 'T'), ('B', 'T')):
    p, used = padded_chain([a] * 6 + ['w'], [b] * 6 + ['w'], EX)
    print('lap', a, b, p is not None, file=sys.stderr)
    app = emit(f'lap_{a}{b}', f'the shared lap: the sixth powers of `{a}` and `{b}` are tied in front of every word', used_exch(used), [],
               f'∀ w : Word, K {show(comb([a] * 6 + ["w"]))} {show(comb([b] * 6 + ["w"]))}', f'fun w => {p.lean()}')
    LAPS.append(lemma_front_rule(app, [a] * 6, [b] * 6, used_exch(used)))
RL = EX + LAPS

# 3. the cube frame: every three-letter word, each letter read as its cube, is tied to the uniform word of its class
def cube_tree(wd):
    return tri(*[tri(c, c, c) for c in wd])


CLASS_REP = {}
from h_model import word as hword, s3xz
W3 = [''.join(x) for x in itertools.product('FBT', repeat=3)]
by_img = {}
for wd in W3:
    by_img.setdefault(s3xz(hword(wd)), []).append(wd)
for img, ws in by_img.items():
    rep = [x for x in ws if len(set(x)) == 1][0]
    for x in ws:
        CLASS_REP[x] = rep

cube_ok = 0
for wd in W3:
    rep = CLASS_REP[wd]
    if rep == wd:
        continue
    X = [c for ch in wd for c in ch * 3]
    Y = [c for ch in rep for c in ch * 3]
    p, used = chain(X, Y, RL)
    if p is None:
        print('no chain at the cubes for', wd, file=sys.stderr)
        continue
    p = trans(assoc(cube_tree(wd), p.l), p, assoc(p.r, cube_tree(rep)))
    emit(f'cube_{wd}', f'at the cubes `{wd}` is tied to `{rep}`', used_exch(used), [],
         f'K {show(cube_tree(wd))} {show(cube_tree(rep))}', p.lean())
    cube_ok += 1
print('cube frame: chains found for', cube_ok, 'of 24 words', file=sys.stderr)

# ---------------------------------------------------------------------------------------------------------------
# 4. the closing each three-letter tie is: orbit representatives, both directions where a chain is found
def word_rule(name, u, v):
    return Rule(name, 'word', list(u), list(v), proof=P(comb(list(u)), comb(list(v)), name))


def front_rule(name, l, r):
    """the premise `name`, a tie of l and r in front of the one word `w0` (`front_binder`), carried to every word by
    (S1): `sq_front` for two squares, `Spine.Six.tail4` for a row of four"""
    l, r = list(l), list(r)
    if len(l) == 2 and l[0] == l[1] and r[0] == r[1]:
        def fn(w):
            return P(comb(l + [w]), comb(r + [w]), f'({SQ_FRONT} {l[0]} {r[0]} w0 {name} {show(w)})')
    else:
        assert len(l) == len(r) == 4, (l, r)
        def fn(w):
            return P(comb(l + [w]), comb(r + [w]), f'(Spine.Six.tail4 carry pullF pullB meet nest {name} {show(w)})')
    return Rule(name, 'front', l, r, fn=fn)


def front_binder(name, l, r):
    """the binders of the premise of `front_rule`: the word `w0` and the tie in front of it"""
    return f'(w0 : Word) ({name} : K {show(comb(list(l) + ["w0"]))} {show(comb(list(r) + ["w0"]))})'


CLOSINGS = {
    'sq': ('the squares of `F` and `B` tied in front of every word', 'front', 'FF', 'BB'),
    'c54': ('`[F F F] ~ [B T B]`', 'word', 'FFF', 'BTB'),
    'braid': ('the braid `[F B F] ~ [B F B]`', 'word', 'FBF', 'BFB'),
    'tb': ('`[F B T] ~ [T B F]`', 'word', 'FBT', 'TBF'),
}


def closing_binder(key, name='hc'):
    doc, kind, l, r = CLOSINGS[key]
    if kind == 'front':
        return front_binder(name, l, r)
    return f'({name} : K {show(comb(list(l)))} {show(comb(list(r)))})'


def premise_doc(key):
    """the closing read as a premise: a closing in front of every word is a premise in front of one word"""
    doc, kind, l, r = CLOSINGS[key]
    return doc.replace('in front of every word', 'in front of one word') if kind == 'front' else doc


def closing_rule(key, name='hc'):
    doc, kind, l, r = CLOSINGS[key]
    return front_rule(name, l, r) if kind == 'front' else word_rule(name, l, r)


def perm_apply(pm, wd):
    return ''.join(pm.get(c, c) for c in wd)


SWAPS = {q: {a: b for a, b in zip('FBT', [q if c == q else [x for x in 'FBT' if x not in (q, c)][0] for c in 'FBT'])} for q in 'FBT'}


def relabelled(tag, u, v, hbinder, hname='h', base_uses=()):
    """the tie of u and v at the six relabellings, each a lemma from the tie itself: a relabelling is the passage of
    a letter's cube through the word, so [q q q] u' [q q q] ~ [q q q] v' [q q q] by the tie, and the cubes cancel"""
    ident = (('F', 'F'), ('B', 'B'), ('T', 'T'))
    rules = {ident: Rule(hname, 'word', list(u), list(v), proof=P(comb(list(u)), comb(list(v)), hname), uses=base_uses)}
    words = {ident: (u, v)}
    frontier = [ident]
    while frontier:
        pi = frontier.pop(0)
        for q in 'FBT':
            sg = tuple((a, SWAPS[q][b]) for a, b in pi)
            if sg in rules:
                continue
            u2, v2 = perm_apply(SWAPS[q], words[pi][0]), perm_apply(SWAPS[q], words[pi][1])
            X, Y = list(q * 3 + u2 + q * 3), list(q * 3 + v2 + q * 3)
            p, used = chain(X, Y, RL + [rules[pi]])
            if p is None:
                print('no relabelling chain', tag, u2, v2, file=sys.stderr)
                continue
            p = uncancel(p, q * 3, q * 3, list(u2), list(v2))
            ux = used_exch(used)
            app = emit(f'{tag}_{u2}_{v2}', f'the tie relabelled: `[{" ".join(u2)}] ~ [{" ".join(v2)}]`', ux, [hbinder],
                       f'K {show(comb(list(u2)))} {show(comb(list(v2)))}', p.lean())
            rules[sg] = Rule(f'{tag}_{u2}_{v2}', 'word', list(u2), list(v2), proof=P(comb(list(u2)), comb(list(v2)), f'({app} {hname})'), uses=ux)
            words[sg] = (u2, v2)
            frontier.append(sg)
    return list(rules.values())


def tieb(u, v, name='h'):
    return f'({name} : K {show(comb(list(u)))} {show(comb(list(v)))})'


# the squares of one pair of letters tied give the squares of F and B tied
SQ_TO_FB = {}
for x, y in itertools.permutations('FBT', 2):
    if (x, y) == ('F', 'B'):
        continue
    r = front_rule('h', x * 2, y * 2)
    p, used = padded_chain(list('FF') + ['w'], list('BB') + ['w'], RL + [r])
    print('sq', x, y, '-> sq F B', p is not None, file=sys.stderr)
    if p is not None:
        hb = front_binder('h', x * 2, y * 2)
        SQ_TO_FB[(x, y)] = emit(f'sqFB_of_sq{x}{y}', f'the squares of `{x}` and `{y}` tied in front of one word give those of `F` and `B` in front of every word',
                                used_exch(used), [hb], f'∀ w : Word, K {show(comb(["F", "F", "w"]))} {show(comb(["B", "B", "w"]))}', f'fun w => {p.lean()}'), used_exch(used)

ORBITS = {  # orbit representatives of the 108, by the closing each generates
    'sq': ['FFF~FBB', 'FFB~BFF', 'FFB~TTB', 'FFF~BFT', 'FBF~FTB', 'FFB~FBT', 'FFB~FTF', 'FFB~TFT'],
    'c54': ['FFF~BTB', 'FFB~TBF'],
    'braid': ['FBF~BFB', 'FFB~BTT'],
    'tb': ['FBT~TBF'],
}


def _orbit(u, v):
    """the pair's orbit under the six relabellings of the letters"""
    out = set()
    for pm in itertools.permutations('FBT'):
        m = dict(zip('FBT', pm))
        out.add(tuple(sorted((''.join(m[c] for c in u), ''.join(m[c] for c in v)))))
    return frozenset(out)


# the mirrors: a pair read backwards generates the same closing; where its orbit under the relabellings is a new one
# it is a representative of its own, so that every one of the 108 is a representative up to the names of the letters
_seen = {_orbit(*rep.split('~')) for reps in ORBITS.values() for rep in reps}
for key in list(ORBITS):
    for rep in list(ORBITS[key]):
        u, v = rep.split('~')
        o = _orbit(u[::-1], v[::-1])
        if o not in _seen:
            _seen.add(o)
            ORBITS[key].append(u[::-1] + '~' + v[::-1])
print('representatives:', {k: len(v) for k, v in ORBITS.items()}, '; pairs in their orbits:', sum(len(o) for o in _seen),
      file=sys.stderr)
found = {}
SUFF = ['w', 'BBw', 'FFw', 'TTw']
for key, reps in ORBITS.items():
    doc, kind, cl, cr = CLOSINGS[key]
    for rep in reps:
        u, v = rep.split('~')
        tie = f'K {show(comb(list(u)))} {show(comb(list(v)))}'
        if kind == 'word' and (u, v) == (cl, cr):
            continue
        # from the tie to the closing
        hrules = relabelled(f'rl_{u}_{v}', u, v, tieb(u, v))
        ok = False
        if kind == 'front':
            for (x, y) in [('F', 'B')] + [k for k in SQ_TO_FB]:
                for suf in SUFF:
                    p, used = padded_chain(list(x * 2 + suf), list(y * 2 + suf), RL + hrules, limit=120000)
                    if p is None:
                        continue
                    # the squares of x and y tied in front of the one word comb(suf): in front of every word by sq_front
                    one = comb(list(suf))
                    assert p.l == tri(x, x, one) and p.r == tri(y, y, one)
                    ux = used_exch(used)
                    if (x, y) == ('F', 'B'):
                        term = f'fun w => {SQ_FRONT} F B {show(one)} {p.lean()} w'
                    else:
                        app, ux2 = SQ_TO_FB[(x, y)]
                        ux = ux + ux2
                        term = f'{app} {show(one)} {p.lean()}'
                    emit(f'{key}_of_{u}_{v}', f'`[{" ".join(u)}] ~ [{" ".join(v)}]` gives {doc}', ux, [tieb(u, v)],
                         f'∀ w : Word, K {show(comb(list(cl) + ["w"]))} {show(comb(list(cr) + ["w"]))}', term)
                    ok = True
                    break
                if ok:
                    break
        else:
            p, used = padded_chain(list(cl), list(cr), RL + hrules)
            if p is not None:
                emit(f'{key}_of_{u}_{v}', f'`[{" ".join(u)}] ~ [{" ".join(v)}]` gives {doc}', used_exch(used), [tieb(u, v)],
                     f'K {show(comb(list(cl)))} {show(comb(list(cr)))}', p.lean())
                ok = True
        found[(rep, 'to')] = ok
        # from the closing to the tie
        if kind == 'front':
            crules = [closing_rule(key)]
        else:
            crules = relabelled(f'rl_{key}_for_{u}_{v}', cl, cr, closing_binder(key, 'hc'), hname='hc')
        p, used = padded_chain(list(u), list(v), RL + crules)
        if p is not None:
            emit(f'{u}_{v}_of_{key}', f'{premise_doc(key)} gives `[{" ".join(u)}] ~ [{" ".join(v)}]`', used_exch(used), [closing_binder(key)], tie, p.lean())
        found[(rep, 'from')] = p is not None
for k, v in found.items():
    print('closing form', k, 'chain found' if v else 'NO CHAIN FOUND', file=sys.stderr)

# which closing holds in which (lattice.g): the squares give c54 and tb, c54 gives the braid
for name, key, u, v in (('c54_of_sq', 'sq', 'FFF', 'BTB'), ('tb_of_sq', 'sq', 'FBT', 'TBF'), ('braid_of_c54', 'c54', 'FBF', 'BFB')):
    doc, kind, cl, cr = CLOSINGS[key]
    if kind == 'front':
        crules = [closing_rule(key)]
    else:
        crules = relabelled(f'rl_{key}_for_{name}', cl, cr, closing_binder(key, 'hc'), hname='hc')
    p, used = padded_chain(list(u), list(v), RL + crules)
    print(name, p is not None, file=sys.stderr)
    if p is not None:
        emit(name, f'{premise_doc(key)} gives `[{" ".join(u)}] ~ [{" ".join(v)}]`', used_exch(used), [closing_binder(key)],
             f'K {show(comb(list(u)))} {show(comb(list(v)))}', p.lean())

# the squares of two letters pass each other, from the braid
brules = relabelled('rl_braid', 'FBF', 'BFB', tieb('FBF', 'BFB'))
p, used = padded_chain(list('FFBB') + ['w'], list('BBFF') + ['w'], RL + brules)
print('sqcomm_of_braid', p is not None, file=sys.stderr)
if p is not None:
    emit('sqcomm_of_braid', 'the braid `[F B F] ~ [B F B]` gives the squares of `F` and `B` passing each other in front of every word',
         used_exch(used), [tieb('FBF', 'BFB')],
         f'∀ w : Word, K {show(comb(list("FFBB") + ["w"]))} {show(comb(list("BBFF") + ["w"]))}', f'fun w => {p.lean()}')
hyp2 = front_rule('h', 'FFBB', 'BBFF')
p, used = padded_chain(list('FBF'), list('BFB'), RL + [hyp2])
print('braid_of_sqcomm', p is not None, file=sys.stderr)
if p is not None:
    emit('braid_of_sqcomm', 'the squares of `F` and `B` passing each other in front of one word give the braid `[F B F] ~ [B F B]`',
         used_exch(used), [front_binder('h', 'FFBB', 'BBFF')],
         'K (tri F B F) (tri B F B)', p.lean())

# ---------------------------------------------------------------------------------------------------------------
# 6. "every word" as a base and a step: the lap in front of a word is the lap behind it
def lap_front(u):
    return comb(['F'] * 6 + [u])


def lap_behind(u):
    return comb([u] + ['F'] * 6)


for q in 'BT':
    p, used = padded_chain(['F'] * 6 + [q], [q] + ['F'] * 6, RL)
    print('lap base', q, p is not None, file=sys.stderr)
    if p is not None:
        emit(f'lap_base_{q}', f'the base at the letter `{q}`: the lap in front of it is the lap behind it', used_exch(used), [],
             f'K {show(lap_front(q))} {show(lap_behind(q))}', p.lean())
rs = [Rule(f'h{x}', 'word', ['F'] * 6 + [x], [x] + ['F'] * 6, proof=P(lap_front(x), lap_behind(x), f'h{x}')) for x in 'uvw']
X = ['F'] * 6 + ['u', 'v', 'w']
p = trans(step(X, 0, rs[0]), step(['u'] + ['F'] * 6 + ['v', 'w'], 1, rs[1]), step(['u', 'v'] + ['F'] * 6 + ['w'], 2, rs[2]))
t = tri('u', 'v', 'w')
p = trans(assoc(lap_front(t), p.l), p, assoc(p.r, lap_behind(t)))
emit('lap_step', 'the step at the act: where the lap in front of each of three words is the lap behind it, the same holds of their act. With `lap_base_B`, `lap_base_T` and reflexivity at `F` this is "the lap passes every word built from the letters" as a base and a step; the closure over all such words is not stated',
     [], ['(u v w : Word)'] + [f'(h{x} : K {show(lap_front(x))} {show(lap_behind(x))})' for x in 'uvw'],
     f'K {show(lap_front(t))} {show(lap_behind(t))}', p.lean())

FOOTER = '\nend ClosingEquiv\nend Tristar3\n\n' + '\n'.join(f'#print axioms Tristar3.ClosingEquiv.{n}' for n in ['mid'] + NAMES) + '\n'
BODY = '\n'.join(OUT)
if 'Spine.Six.' in BODY:
    HEADER = HEADER.replace('public import Base6\n', 'public import Base6\npublic import SpineSix\n')
open(sys.argv[1] if len(sys.argv) > 1 else 'ClosingEquiv.lean', 'w').write(relabel(close_exchanges(HEADER + '\n' + BODY + FOOTER), priors_of(*EARLIER))[0])
print('theorems written:', len(NAMES) + 1, file=sys.stderr)
