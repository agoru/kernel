"""The chain writer of chain.py with its target a pair of words in place of the letters T and F: `ProvedT` runs the
same closure until the target pair is tied, and `emit_to` is chain.py's `emit` with its last tie and theorem name
changed."""
import io, itertools, re, sys, textwrap
from chain import Proved, enc, dec, L3, deque, tree, show, tr, sy, conv, unconv, B5, B6
from closed import close_exchanges


class ProvedT(Proved):
    def __init__(self, lmax, prem, target):
        self.lmax = lmax; self.done = False
        self.uf = {n: list(range(3 ** n)) for n in range(1, lmax + 1, 2)}
        self.adj = {n: {} for n in self.uf}; self.ev = []; self.up = deque()
        for p, q, r in itertools.permutations(L3):
            for z in L3: self.union(5, enc(p + q * 3 + z), enc(q * 3 + r + z), ('ex', p + q + r, z))
        self.union(len(prem[0]), enc(prem[0]), enc(prem[1]), ('prem',))
        self.flush()
        a, b = target
        while not self.tied(a, b):
            before = len(self.ev)
            self.down(); self.flush()
            if self.tied(a, b): break
            if len(self.ev) == before: return
        self.done = True


def emit_to(P, name, prem, target, out):
    ARGS = 'carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h'
    need = {}; order = []
    def chain(n, a, b):
        terms = None
        for e, fwd in P.path(n, a, b):
            want(e); t = f'(e{e} {ARGS})'; terms = tr(terms, t if fwd else sy(t))
        if terms is None: terms = f'(Base6.refl {B6} {show(tree(dec(a, n)))})'
        return terms
    def want(e):
        if e in need: return
        need[e] = None
        n, a, b, why = P.ev[e]; sa, sb = dec(a, n), dec(b, n)
        if why[0] == 'ex': t = f'(e{why[1]} {why[2]})'
        elif why[0] == 'prem': t = 'h'
        elif why[0] == 'up':
            _, kind, x, y, src = why; want(src); x, y = L3[x], L3[y]
            m, sa0, sb0, _ = P.ev[src]; ta, tb = tree(dec(sa0, m)), tree(dec(sb0, m)); s = f'(e{src} {ARGS})'
            if kind == 0: t = conv(f'(carry _ _ {x} {y} {s})', ('tri', x, ta, y), ('tri', x, tb, y))
            elif kind == 1: t = f'(Base6.c3_of {B5} _ _ {x} {y} {s})'
            else: t = conv(f'(Base6.c1_of {B5} _ _ {x} {y} {s})', ('tri', ta, x, y), ('tri', tb, x, y))
        elif why[0] == 'down':
            _, kind, big, w1, w2 = why; s1, s2 = dec(w1, big), dec(w2, big); p = chain(big, w1, w2)
            ta, tb = tree(sa), tree(sb)
            if kind == 0:
                x, y = s1[0], s1[-1]
                t = f'(Interp.pullMid {B5} _ _ {x} {y} {unconv(p, ("tri", x, ta, y), ("tri", x, tb, y))})'
            elif kind == 1: t = f'(pullF {s1[0]} {s1[1]} _ _ {p})'
            else:
                x, y = s1[-2], s1[-1]
                t = f'(pullB {x} {y} _ _ {unconv(p, ("tri", ta, x, y), ("tri", tb, x, y))})'
        else: raise AssertionError(why)
        need[e] = (show(tree(sa)), show(tree(sb)), t); order.append(e)
    sys.setrecursionlimit(1000000)
    final = chain(len(target[0]), enc(target[0]), enc(target[1]))
    tu, tv = show(tree(prem[0])), show(tree(prem[1]))
    num = {e: i + 1 for i, e in enumerate(order)}
    def lay(t):   # the theorems numbered in the order written, the term wrapped
        t = re.sub(r'\(e(\d+) ', lambda m: f'(e{num[int(m.group(1))]} ', t)
        return textwrap.fill(t, 118, initial_indent='  ', subsequent_indent='    ', break_long_words=False,
                             break_on_hyphens=False)
    with io.StringIO() as f:
        f.write(f'''module

prelude
public import Base6
public import Interp

/-! Written by `results/src/mirror/chain_to.py`. Over the eleven lines, `{" ".join(prem[0])} ~ {" ".join(prem[1])}` ties `{" ".join(target[0])}` and `{" ".join(target[1])}`.
Each theorem `eN` is one tie between two written words, each word as its canonical tree `[x1 x2 [x3 x4 [...]]]`, by one
instance of a line: an exchange, the premise `h`, a context around an earlier tie (the push inside, in front, behind),
a pull of a context off a chain of earlier ties; the regroupings are the nesting (`Base6`). No axiom. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace {name}

section Chain
variable {{Word : Type}} {{tri : Word → Word → Word → Word}} {{K : Word → Word → Prop}} {{F B T : Word}}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))
  (eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))
  (eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))
  (eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))
  (eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))
  (eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (h : K {tu} {tv})
include {ARGS}

''')
        for e in order:
            a, b, t = need[e]; f.write(f'theorem e{num[e]} : K {a} {b} :=\n{lay(t)}\n')
        f.write(f'''
/-- the pair tied -/
theorem pair : K {show(tree(target[0]))} {show(tree(target[1]))} :=
{lay(final)}

end Chain
end {name}
end Tristar3

#print axioms Tristar3.{name}.pair
''')
        open(out, 'w').write(close_exchanges(f.getvalue()))
    return len(order)
