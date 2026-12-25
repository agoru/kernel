"""Certificates in E = Z3*Z3 = <a, r> (the even part of G0), found by a beam search over van Kampen derivations.

A relator is a cyclically reduced word of E; a proof of a relator W over items is a list of (c, i, s), c a word of E,
i an item, s = +1 or -1, with W = prod_j c_j item_{i_j}^{s_j} c_j^-1 in E. The search multiplies a current relator by
a cyclic conjugate of an item at a common piece, keeps the shortest products (a beam), and adds the first short new
relator as an item; each item so has a proof of a few conjugates of earlier items with short conjugators. Every proof
is checked by free reduction in E. The search finds certificates; what is proved rests on the check and on the chains
written from them, not on the search.
"""
from q6grp import ered as red, einv as inv, eshow as sh


def cred(w, pf):
    """the cyclic reduction of a reduced word, with the proof conjugated along"""
    w = list(w)
    while len(w) >= 2 and w[0][0] == w[-1][0]:
        y = w[-1]
        pf = conj(pf, [y])
        w = red([y] + w[:-1])
    return w, pf


def conj(pf, g): return [(red(list(g) + list(c)), i, s) for c, i, s in pf]
def pinv(pf): return [(c, i, -s) for c, i, s in reversed(pf)]


def key(w):
    n = len(w)
    if n == 0: return ()
    return min(tuple(w[i:] + w[:i]) for i in range(n))


def variants(w, pf):
    out = []
    for ww, pp in ((w, pf), (inv(w), pinv(pf))):
        for i in range(len(ww)):
            p = ww[:i]; q = ww[i:]
            out.append((q + p, conj(pp, inv(p))))
    return out


def evaluate(pf, words):
    acc = []
    for c, i, s in pf:
        b = words[i] if s == 1 else inv(words[i])
        acc = red(acc + list(c) + list(b) + inv(c))
    return acc


def items_search(base, width=100, steps=14, maxlen=40, keep=24, rounds=30, target=1, log=None):
    """items: the base relators, then relators derived, each with a proof over the earlier items, until one of
    length at most `target` is derived"""
    items = []
    for b in base:
        w, _ = cred(red(b), [])
        assert w == red(b), 'base relators are given cyclically reduced'
        items.append((w, None))
    known = set(key(w) for w, _ in items) | set(key(inv(w)) for w, _ in items)
    for rd in range(rounds):
        byfirst = {}
        for idx, (w, _) in enumerate(items):
            for B, pb in variants(w, [([], idx, 1)]):
                byfirst.setdefault(B[0], []).append((B, pb))
        cur = [(w, [([], i, 1)]) for i, (w, _) in enumerate(items)]
        seen = set(known); found = []
        for st in range(steps):
            new = []
            for W, pw in cur:
                for i in range(len(W)):
                    A = W[i:] + W[:i]; pa = conj(pw, inv(W[:i]))
                    last = A[-1]; need = (last[0], (3 - last[1]) % 3)
                    for B, pb in byfirst.get(need, ()):
                        X = red(A + B); pf = pa + pb
                        X, pf = cred(X, pf)
                        if len(X) == 0 or len(X) > maxlen: continue
                        kk = key(X)
                        if kk in seen: continue
                        seen.add(kk); seen.add(key(inv(X)))
                        new.append((X, pf))
                        if len(X) <= keep and kk not in known: found.append((X, pf))
            new.sort(key=lambda x: (len(x[0]), len(x[1]), max(len(c) for c, _, _ in x[1])))
            cur = new[:width]
            if found: break
        if not found: return items
        found.sort(key=lambda x: (len(x[0]), len(x[1]), max(len(c) for c, _, _ in x[1])))
        X, pf = found[0]
        assert evaluate(pf, [w for w, _ in items]) == X
        if log: log('item %d: length %d, %d conjugates, conjugators at most %d: %s'
                    % (len(items), len(X), len(pf), max(len(c) for c, _, _ in pf), sh(X)))
        items.append((X, pf)); known.add(key(X)); known.add(key(inv(X)))
        if len(X) <= target: return items
    return items


def reduce_to_empty(Wstart, base, width=200, steps=40, maxlen=60):
    """a proof of Wstart over the base relators: Wstart * prod(conjugates) reduced to the empty word, solved for Wstart"""
    byfirst = {}
    for idx, b in enumerate(base):
        w, pf = cred(red(b), [([], idx, 1)])
        for B, pb in variants(w, pf):
            byfirst.setdefault(B[0], []).append((B, pb))
    W0, p0 = cred(red(Wstart), [([], -1, 1)])
    cur = [(W0, p0)]; seen = {key(W0)}
    for st in range(steps):
        new = []
        for W, pw in cur:
            for i in range(len(W)):
                A = W[i:] + W[:i]; pa = conj(pw, inv(W[:i]))
                last = A[-1]; need = (last[0], (3 - last[1]) % 3)
                for B, pb in byfirst.get(need, ()):
                    X = red(A + B); pf = pa + pb
                    X, pf = cred(X, pf)
                    if len(X) == 0:
                        return solve(pf, Wstart, base)
                    if len(X) > maxlen: continue
                    kk = key(X)
                    if kk in seen: continue
                    seen.add(kk); new.append((X, pf))
        new.sort(key=lambda x: (len(x[0]), len(x[1])))
        cur = new[:width]
    return None


def solve(pf, Wstart, base):
    k = [j for j, (c, i, s) in enumerate(pf) if i == -1]
    assert len(k) == 1
    j = k[0]; c, i, s = pf[j]
    A = pf[:j]; B = pf[j + 1:]
    rest = pinv(A) + pinv(B)
    if s == -1: rest = pinv(rest)
    out = conj(rest, inv(c))
    assert evaluate(out, [red(b) for b in base]) == red(Wstart)
    return out
