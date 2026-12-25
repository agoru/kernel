"""The chains of the exchange chi and of the twin, written with the chain writer of ../common/native.py.

  python3 -I chains.py kernel OUT.lean     over the eleven lines (the kernel's lines)

kernel (ChiKernel): three families of closed ties, each instance written out, none quantified over a string.
  chi5_*, chi7_*   every step of the twin at the lengths 5 and 7 (each twin relation and each sixth-power relation at
                   every place, between every letters), carried by chi: the tie of the two chi-images, which is one
                   exchange line, or one lap, at its place. This is the per-instance form of "chi carries equality in
                   the twin into the tie of the kernel", the half of the exchange that lands in the kernel.
  cubetw_*         the twin's clauses and its sixth-power relation at the frame of the cubes, a -> aaa, in front of
                   every word: the kernel holds the twin there.
  rev2_*, rev3_*   chi read at the frame of the cubes is the reading backwards: s_3(chi(s)) ~ s_3(reverse(s)), at the
                   nine strings of two letters in front of every word and the 27 of three.
"""
import sys, os, re, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import native as N
from closed import close_exchanges
from native import Gen, Pf, comb, t, refl, symm, trans, chain
sys.path.insert(0, os.path.join(HERE, '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

LET = 'TFB'
def sw(q, p): return N.SW[q][p]


def chi(w):
    """chi(a_1...a_n): each letter read through the product of the exchanges of the letters before it"""
    g = {a: a for a in LET}
    out = []
    for a in w:
        out.append(g[a])
        g = {p: g[sw(a, p)] for p in LET}            # g o tau_a
    return out


def s3(w): return [a for a in w for _ in range(3)]


# ---------------------------------------------------------------- the kernel side

def kernel(path):
    g = Gen()
    def exch(P, Q, R):
        assert R == sw(Q, P)
        return lambda w: Pf(comb([P, Q, Q, Q, w]), comb([Q, Q, Q, R, w]), '(e%s%s%s %s)' % (P, Q, R, t(w)))
    def lap6(a, b):
        def one(x):
            if x == 'T': return lambda w: refl(comb(['T'] * 6 + [w]))
            return g.lap(x)[2]
        la, lb = one(a), one(b)
        return lambda w: trans(la(w), symm(lb(w)))
    rels = []
    for a in LET:
        for b in LET:
            if a != b: rels.append(([a, b, b, b], [sw(a, b)] * 3 + [a]))
    rels += [(['T'] * 6, ['F'] * 6), (['F'] * 6, ['B'] * 6)]
    counts = {}
    for n in (5, 7):
        k = 0
        for s, tt in rels:
            m = len(s)
            for i in range(n - m + 1):
                for pre in itertools.product(LET, repeat=i):
                    for suf in itertools.product(LET, repeat=n - i - m):
                        u = list(pre) + s + list(suf); v = list(pre) + tt + list(suf)
                        cu, cv = chi(u), chi(v)
                        assert cu[:i] == cv[:i] and cu[i + m:] == cv[i + m:]
                        a_, b_ = cu[i:i + m], cv[i:i + m]
                        if m == 4:
                            P, Q = a_[0], a_[1]
                            assert a_ == [P, Q, Q, Q] and b_ == [Q, Q, Q, sw(Q, P)], (a_, b_)
                            law = exch(P, Q, sw(Q, P))
                        else:
                            assert len(set(a_)) == 1 and len(set(b_)) == 1
                            law = lap6(a_[0], b_[0])
                        p, X = g.at(cu, i, a_, b_, law)
                        assert X == cv
                        k += 1
                        name = 'chi%d_%04d' % (n, k)
                        g.out.append('theorem %s : K %s %s :=\n  %s\n' % (name, t(p.lhs), t(p.rhs), p.s))
                        g.names.append(name)
        counts[n] = k
    # the twin at the frame of the cubes
    for a in LET:
        for b in LET:
            if a == b: continue
            c = sw(a, b)
            assert g.tie('cubetw_%s%s' % (a, b), comb(s3([a] + [b] * 3) + ['w']), comb(s3([c] * 3 + [a]) + ['w']),
                         ('w',)) is not None
    for a in 'FB':
        assert g.tie('cubelap_%s' % a, comb([a] * 18 + ['w']), comb(['T'] * 18 + ['w']), ('w',)) is not None
    # chi at the frame of the cubes is the reading backwards
    for s in itertools.product(LET, repeat=2):
        s = list(s)
        assert g.tie('rev2_%s' % ''.join(s), comb(s3(chi(s)) + ['w']), comb(s3(s[::-1]) + ['w']), ('w',)) is not None
    for s in itertools.product(LET, repeat=3):
        s = list(s)
        assert g.tie('rev3_%s' % ''.join(s), comb(s3(chi(s))), comb(s3(s[::-1]))) is not None
    # and it is not the reading backwards at the letters: chi(TF) = TB, apart from FT in the kernel
    assert g.tie('no', comb(chi(['T', 'F']) + ['w']), comb(['F', 'T', 'w']), ('w',)) is None
    doc = ('/-! The exchange chi, step by step, over the eleven lines (generated by\n'
           '`results/src/twin/chains.py kernel`). `chi5_*`, `chi7_*`: each step of the twin on strings of five and of\n'
           'seven letters, carried by chi, is one clause or one sixth-power relation at its place. `cubetw_*`, `cubelap_*`:\n'
           "the twin's clauses and its sixth-power relation hold at the frame of the cubes. `rev2_*`, `rev3_*`: chi read at\n"
           'the frame of the cubes is the reading backwards, at the strings of two and of three letters. No axiom. -/')
    text = g.text().replace(N.HEAD.split('/-!')[1].split('-/')[0].join(['/-!', '-/']), doc, 1)
    open(path, 'w', encoding='utf-8').write(relabel(close_exchanges(text.replace('namespace Chains', 'namespace ChiKernel').replace('end Chains', 'end ChiKernel')),
                                                     priors_of(*EARLIER, 'results/HostBonds', 'results/Hosts'))[0])
    print('kernel: %d steps of the twin carried by chi into the kernel (%d at length 5, %d at length 7), each one line '
          'or one lap at its place; %d theorems by name in all, %d lemmas'
          % (counts[5] + counts[7], counts[5], counts[7], len(g.names), len(g.out) - 1 - len(g.names)))


if __name__ == '__main__':
    if sys.argv[1] == 'kernel': kernel(sys.argv[2])
