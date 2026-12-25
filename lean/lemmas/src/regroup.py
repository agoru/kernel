"""The regrouping of a word, per instance: two words with the same letters in the same order are tied by a written
chain of nestings, and this module writes the chain (a proof term over the lines). Each chain is compiled where it is
used; that every two words with the same letters are tied is the coherence of the nesting, a statement about all
words that this module does not prove.

A word is a tree: ('tri', a, b, c) or an atom (a letter or a variable, a string). `comb(t)` is the right comb of the
letters of t, `[l1 l2 [l3 l4 [... [l(n-2) l(n-1) ln]]]]`. `to_comb(t)` is a proof of `K t comb(t)` (or None when t is
the comb): a word in the first place is glued into the comb (`Base6.glue_of`), a word in the middle place is moved
into the third (`Base6.n23`), and the third place is regrouped under the congruence (`Base6.c3_of`)."""

R6 = '(Base6.refl meet nest pullF)'
B5 = 'carry pullF pullB meet nest'

def leaves(t):
    return [t] if not isinstance(t, tuple) else leaves(t[1]) + leaves(t[2]) + leaves(t[3])

def comb_of(ls):
    assert len(ls) % 2 == 1, ls
    t = ls[-1]
    for i in range(len(ls) - 3, -1, -2):
        t = ('tri', ls[i], ls[i + 1], t)
    return t

def comb(t):
    return comb_of(leaves(t))

def trans(a, b):
    if a is None: return b
    if b is None: return a
    return f'(Spine.trans {R6} meet {a} {b})'

def symm(h):
    return None if h is None else f'(Spine.symm {R6} meet {h})'

def to_comb(t, show):
    """a proof of K t (comb t), or None if t is already the comb"""
    if not isinstance(t, tuple): return None
    _, a, b, c = t
    if isinstance(a, tuple):
        _, a1, a2, a3 = a
        step = f'(Base6.glue_of {B5} _ _ _ _ _)'
        return trans(step, to_comb(('tri', a1, a2, ('tri', a3, b, c)), show))
    if isinstance(b, tuple):
        _, b1, b2, b3 = b
        step = f'(Base6.n23 {B5} _ _ _ _ _)'
        return trans(step, to_comb(('tri', a, b1, ('tri', b2, b3, c)), show))
    p = to_comb(c, show)
    return None if p is None else f'(Base6.c3_of {B5} _ _ _ _ {p})'

def regroup(t1, t2, show):
    """a proof of K t1 t2 for two words with the same letters in the same order (None if they are equal)"""
    assert leaves(t1) == leaves(t2), (t1, t2)
    if t1 == t2: return None
    return trans(to_comb(t1, show), symm(to_comb(t2, show)))
