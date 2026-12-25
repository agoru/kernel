#!/usr/bin/env python3
"""A small generator of Lean proof terms over the lines.

A word is a tree: a leaf (the Lean name of a word) or ('tri', a, b, c). A proof is (left, right, term): the Lean term
proves `K left right`. The terms use the lines by the names of the prelude's section (carry, pullF, pullB, meet, nest,
the six exchanges) and the derived rules of `Base6` (refl, symm, trans, n23, glue_of, c1_of, c3_of).

`norm` ties a word to the right comb of its leaves by the nest alone; `step` applies a rule inside a flat word;
`search` finds a chain of steps between two flat words by breadth-first search.
"""
from collections import deque

B6 = 'Base6'
MNP = 'meet nest pullF'
ALL5 = 'carry pullF pullB meet nest'


def tri(a, b, c):
    return ('tri', a, b, c)


def show(t):
    if isinstance(t, str):
        return t
    return f'(tri {show(t[1])} {show(t[2])} {show(t[3])})'


def leaves(t):
    if isinstance(t, str):
        return [t]
    return leaves(t[1]) + leaves(t[2]) + leaves(t[3])


def comb(ls):
    ls = list(ls)
    assert len(ls) % 2 == 1, ls
    if len(ls) == 1:
        return ls[0]
    return tri(ls[0], ls[1], comb(ls[2:]))


class P:
    """a proof of K l r; term None stands for reflexivity"""

    def __init__(self, l, r, term):
        self.l, self.r, self.term = l, r, term

    @property
    def is_refl(self):
        return self.term is None

    def lean(self):
        if self.term is None:
            return f'({B6}.refl {MNP} {show(self.l)})'
        return self.term


def refl(t):
    return P(t, t, None)


def symm(p):
    if p.is_refl:
        return p
    return P(p.r, p.l, f'({B6}.symm {MNP} {p.lean()})')


def trans(*ps):
    ps = [p for p in ps]
    acc = ps[0]
    for q in ps[1:]:
        assert acc.r == q.l, ('trans mismatch', show(acc.r), show(q.l))
        if acc.is_refl:
            acc = q
        elif q.is_refl:
            pass
        else:
            acc = P(acc.l, q.r, f'({B6}.trans {MNP} {acc.lean()} {q.lean()})')
    return acc


def c1(p, b, c):
    if p.is_refl:
        return refl(tri(p.l, b, c))
    return P(tri(p.l, b, c), tri(p.r, b, c), f'({B6}.c1_of {ALL5} {show(p.l)} {show(p.r)} {show(b)} {show(c)} {p.lean()})')


def c2(p, a, c):
    if p.is_refl:
        return refl(tri(a, p.l, c))
    return P(tri(a, p.l, c), tri(a, p.r, c), f'(carry {show(p.l)} {show(p.r)} {show(a)} {show(c)} {p.lean()})')


def c3(p, a, b):
    if p.is_refl:
        return refl(tri(a, b, p.l))
    return P(tri(a, b, p.l), tri(a, b, p.r), f'({B6}.c3_of {ALL5} {show(p.l)} {show(p.r)} {show(a)} {show(b)} {p.lean()})')


def n23(a, b, c, d, e):
    return P(tri(a, tri(b, c, d), e), tri(a, b, tri(c, d, e)), f'({B6}.n23 {ALL5} {show(a)} {show(b)} {show(c)} {show(d)} {show(e)})')


def glue(a, b, c, d, e):
    return P(tri(tri(a, b, c), d, e), tri(a, b, tri(c, d, e)), f'({B6}.glue_of {ALL5} {show(a)} {show(b)} {show(c)} {show(d)} {show(e)})')


def pull_front(a, b, p):
    assert p.l[1] == a and p.l[2] == b and p.r[1] == a and p.r[2] == b
    return P(p.l[3], p.r[3], f'(pullF {show(a)} {show(b)} {show(p.l[3])} {show(p.r[3])} {p.lean()})')


def pull_back(a, b, p):
    assert p.l[2] == a and p.l[3] == b and p.r[2] == a and p.r[3] == b
    return P(p.l[1], p.r[1], f'(pullB {show(a)} {show(b)} {show(p.l[1])} {show(p.r[1])} {p.lean()})')


def cancel_mid(p):
    """K [a u c] [a v c] gives K u v (the header lemma `mid`)"""
    a, u, c = p.l[1], p.l[2], p.l[3]
    assert p.r[1] == a and p.r[3] == c
    v = p.r[2]
    return P(u, v, f'(mid {ALL5} {show(a)} {show(c)} {show(u)} {show(v)} {p.lean()})')


def flat3(A, Bt, C):
    """A, Bt, C right combs: K [A Bt C] (the comb of their leaves)"""
    if isinstance(A, str):
        if isinstance(Bt, str):
            return refl(tri(A, Bt, C))
        b1, b2, Br = Bt[1], Bt[2], Bt[3]
        first = n23(A, b1, b2, Br, C)
        inner = flat3(b2, Br, C)
        return trans(first, c3(inner, A, b1))
    a1, a2, Ar = A[1], A[2], A[3]
    first = glue(a1, a2, Ar, Bt, C)
    inner = flat3(Ar, Bt, C)
    return trans(first, c3(inner, a1, a2))


def norm(t):
    """K t (the right comb of the leaves of t)"""
    if isinstance(t, str):
        return refl(t)
    a, b, c = t[1], t[2], t[3]
    pa, pb, pc = norm(a), norm(b), norm(c)
    step1 = c1(pa, b, c)
    step2 = c2(pb, pa.r, c)
    step3 = c3(pc, pa.r, pb.r)
    return trans(step1, step2, step3, flat3(pa.r, pb.r, pc.r))


def assoc(t1, t2):
    assert leaves(t1) == leaves(t2), (leaves(t1), leaves(t2))
    return trans(norm(t1), symm(norm(t2)))


class Rule:
    """kind 'word': a tie of two words, L and R their leaves, `proof` a P between any trees with those leaves.
    kind 'front': for every word w, K (comb (L + [w])) (comb (R + [w])); `fn` maps the tree of w to a P."""

    def __init__(self, name, kind, L, R, proof=None, fn=None, uses=()):
        self.name, self.kind, self.L, self.R, self.proof, self.fn, self.uses = name, kind, tuple(L), tuple(R), proof, fn, tuple(uses)

    def word_proof(self):
        p = self.proof
        return trans(assoc(comb(self.L), p.l), p, assoc(p.r, comb(self.R)))


def wrap_prefix(p, prefix):
    """prefix of even length in front of a comb: carry the proof to the third place, pair by pair"""
    assert len(prefix) % 2 == 0
    for k in range(len(prefix) - 2, -1, -2):
        p = c3(p, prefix[k], prefix[k + 1])
    return p


def step(X, i, rule, back=False):
    """one rule applied in the flat word X at index i: a proof K (comb X) (comb X')"""
    X = list(X)
    L, R = (rule.R, rule.L) if back else (rule.L, rule.R)
    m = len(L)
    assert tuple(X[i:i + m]) == tuple(L), (X, i, L)
    Xn = X[:i] + list(R) + X[i + m:]
    Pre, S = X[:i], X[i + m:]
    if rule.kind == 'front':
        if i % 2 == 0 and len(S) % 2 == 1:
            w = comb(S)
            p = rule.fn(w)
            if back:
                p = symm(p)
            assert p.l == comb(list(L) + S) and p.r == comb(list(R) + S), (show(p.l), show(comb(list(L) + S)))
            return wrap_prefix(p, Pre)
        # pad in front and behind, apply, cancel in the middle
        y, z = X[0], X[0]
        inner = step([y] + X + [z], i + 1, rule, back)
        l = tri(y, comb(X), z)
        r = tri(y, comb(Xn), z)
        return cancel_mid(trans(assoc(l, inner.l), inner, assoc(inner.r, r)))
    # a tie of two words, carried to its place
    wp = rule.word_proof()
    if back:
        wp = symm(wp)
    if i % 2 == 0:
        if len(S) == 0:
            p = wp
        else:
            s1, Sr = S[0], comb(S[1:])
            p = c1(wp, s1, Sr)
            p = trans(assoc(comb(list(L) + S), p.l), p, assoc(p.r, comb(list(R) + S)))
        return wrap_prefix(p, Pre)
    a = Pre[-1]
    p = c2(wp, a, comb(S))
    p = trans(assoc(comb([a] + list(L) + S), p.l), p, assoc(p.r, comb([a] + list(R) + S)))
    return wrap_prefix(p, Pre[:-1])


def _moves(cur, rules):
    for rule in rules:
        for back in (False, True):
            L, R = (rule.R, rule.L) if back else (rule.L, rule.R)
            m = len(L)
            Ls, Rs = ''.join(L), ''.join(R)
            i = cur.find(Ls)
            while i >= 0:
                yield cur[:i] + Rs + cur[i + m:], i, rule, back
                i = cur.find(Ls, i + 1)


def search(X, Y, rules, limit=400000):
    """a shortest chain of rule steps from the flat word X to the flat word Y (leaves are single characters), by a
    search from both ends; None if none within the limit"""
    X, Y = ''.join(X), ''.join(Y)
    if X == Y:
        return []
    prev = {X: None}      # reached from X: state -> (parent, i, rule, back) with parent -> state
    nxt_ = {Y: None}      # reached from Y: state -> (child, i, rule, back) with state -> child
    fa, fb = [X], [Y]
    meet_at = None
    while fa and fb and meet_at is None:
        if len(prev) + len(nxt_) > limit:
            return None
        if len(fa) <= len(fb):
            new = []
            for cur in fa:
                for st, i, rule, back in _moves(cur, rules):
                    if st not in prev:
                        prev[st] = (cur, i, rule, back)
                        new.append(st)
                        if st in nxt_:
                            meet_at = st
                            break
                if meet_at:
                    break
            fa = new
        else:
            new = []
            for cur in fb:
                for st, i, rule, back in _moves(cur, rules):
                    if st not in nxt_:
                        # st -> cur by the same rule read the other way, at the same index
                        nxt_[st] = (cur, i, rule, not back)
                        new.append(st)
                        if st in prev:
                            meet_at = st
                            break
                if meet_at:
                    break
            fb = new
    if meet_at is None:
        return None
    path = []
    k = meet_at
    while prev[k] is not None:
        c, i2, r2, b2 = prev[k]
        path.append((tuple(c), i2, r2, b2))
        k = c
    path = path[::-1]
    k = meet_at
    while nxt_[k] is not None:
        c, i2, r2, b2 = nxt_[k]
        path.append((tuple(k), i2, r2, b2))
        k = c
    return path


def chain(X, Y, rules, limit=400000):
    """a proof K (comb X) (comb Y) and the rules it uses, by search; None if no chain is found"""
    path = search(X, Y, rules, limit)
    if path is None:
        return None, None
    p = refl(comb(X))
    used = []
    for cur, i, rule, back in path:
        p = trans(p, step(cur, i, rule, back))
        if rule not in used:
            used.append(rule)
    assert p.l == comb(X) and p.r == comb(Y)
    return p, used


# the six exchanges as front rules: e<p><q><r> : for every w, K [p q [q q w]] [q q [q r w]]
def exchange_rules():
    import itertools
    out = []
    for p, q, r in itertools.permutations('FBT'):
        name = f'e{p}{q}{r}'

        def fn(w, name=name, p=p, q=q, r=r):
            return P(tri(p, q, tri(q, q, w)), tri(q, q, tri(q, r, w)), f'({name} {show(w)})')
        out.append(Rule(name, 'front', (p, q, q, q), (q, q, q, r), fn=fn, uses=(name,)))
    return out


EXCH_TYPE = {}
for _p, _q, _r in __import__('itertools').permutations('FBT'):
    EXCH_TYPE[f'e{_p}{_q}{_r}'] = f'(e{_p}{_q}{_r} : ∀ w : Word, K (tri {_p} {_q} (tri {_q} {_q} w)) (tri {_q} {_q} (tri {_q} {_r} w)))'

CORE = ['(carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))',
        '(pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)',
        '(pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)',
        '(meet : ∀ a b c : Word, K a c → K b c → K a b)',
        '(nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))']


def binders(used_exchanges, extra=()):
    bs = list(CORE) + [EXCH_TYPE[n] for n in sorted(set(used_exchanges))] + list(extra)
    return '\n    '.join(bs)
