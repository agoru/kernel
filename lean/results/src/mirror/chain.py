# A Lean chain for  K u v -> K T F  over the eleven lines, written from a closure of the words of odd length up to
# LMAX letters with the reason of every merge kept: every merge is one instance of a line (an exchange, the premise, a
# context, a pull), and the merges that the tie of T and F rests on are written as Lean theorems over canonical trees
# (a word x1 x2 ... as [x1 x2 [x3 x4 [...]]]), the regroupings by the nesting.  With `A/B` the tie reached is that of
# the words A and B (theorem `pulled`) in place of T and F (theorem `collapse`).
# usage: chain.py LMAX U V OUT.lean [NAME [A/B]]
import io, os, sys, itertools, re, textwrap
from collections import deque
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'common'))
from closed import close_exchanges
L3 = 'TFB'
def enc(w):
    r = 0
    for c in w: r = r * 3 + L3.index(c)
    return r
def dec(x, n):
    s = []
    for _ in range(n): s.append(L3[x % 3]); x //= 3
    return ''.join(reversed(s))
class Proved:
    def __init__(self, lmax, prem, goal=('T', 'F')):
        self.lmax = lmax; self.done = False; self.goal = goal; self.uf = {n: list(range(3 ** n)) for n in range(1, lmax + 1, 2)}
        self.adj = {n: {} for n in self.uf}; self.ev = []; self.up = deque()
        for p, q, r in itertools.permutations(L3):
            for z in L3: self.union(5, enc(p + q * 3 + z), enc(q * 3 + r + z), ('ex', p + q + r, z))
        self.union(len(prem[0]), enc(prem[0]), enc(prem[1]), ('prem',))
        self.flush()
        while not self.tied(*goal):
            before = len(self.ev)
            self.down(); self.flush()
            if self.tied(*goal): break
            if len(self.ev) == before: return
        self.done = True
    def find(self, n, x):
        u = self.uf[n]
        while u[x] != x:
            u[x] = u[u[x]]; x = u[x]
        return x
    def tied(self, a, b): return self.find(len(a), enc(a)) == self.find(len(b), enc(b))
    def union(self, n, a, b, why):
        ra, rb = self.find(n, a), self.find(n, b)
        if ra == rb: return
        if ra > rb: ra, rb = rb, ra
        self.uf[n][rb] = ra; e = len(self.ev); self.ev.append((n, a, b, why))
        self.adj[n].setdefault(a, []).append((b, e)); self.adj[n].setdefault(b, []).append((a, e))
        self.up.append(e)
    def flush(self):
        while self.up:
            e = self.up.popleft(); n, a, b, _ = self.ev[e]
            if n + 2 > self.lmax: continue
            p = 3 ** n
            for x in range(3):
                for y in range(3):
                    self.union(n + 2, x * 3 * p + a * 3 + y, x * 3 * p + b * 3 + y, ('up', 0, x, y, e))
                    self.union(n + 2, (x * 3 + y) * p + a, (x * 3 + y) * p + b, ('up', 1, x, y, e))
                    self.union(n + 2, a * 9 + x * 3 + y, b * 9 + x * 3 + y, ('up', 2, x, y, e))
    def down(self):
        for n in range(3, self.lmax + 1, 2):
            p1, p2 = 3 ** (n - 1), 3 ** (n - 2); seen = {}
            for w in range(3 ** n):
                r = self.find(n, w)
                for key, u in (((r, 0, w // p1, w % 3), (w // 3) % p2), ((r, 1, w // p2), w % p2), ((r, 2, w % 9), w // 9)):
                    f = seen.setdefault(key, (u, w))
                    if f[0] != u: self.union(n - 2, f[0], u, ('down', key[1], n, f[1], w))
    def path(self, n, a, b):
        # the events along the one path from a to b in the forest of merges: (event, forward?)
        if a == b: return []
        par = {a: None}; q = deque([a])
        while q:
            x = q.popleft()
            if x == b: break
            for y, e in self.adj[n].get(x, ()):
                if y not in par: par[y] = (x, e); q.append(y)
        out = []; x = b
        while par[x]: y, e = par[x]; out.append((e, self.ev[e][1] == y)); x = y
        return out[::-1]
# ---- Lean terms
def tree(s): return s if len(s) == 1 else ('tri', s[0], s[1], tree(s[2:]))
def show(t): return t if isinstance(t, str) else f'(tri {show(t[1])} {show(t[2])} {show(t[3])})'
def leaves(t): return t if isinstance(t, str) else leaves(t[1]) + leaves(t[2]) + leaves(t[3])
B6 = 'meet nest pullF'; B5 = 'carry pullF pullB meet nest'
def tr(p, q): return q if p is None else p if q is None else f'(Base6.trans {B6} {p} {q})'
def sy(p): return None if p is None else f'(Base6.symm {B6} {p})'
def norm(t):
    # a proof of K t (the canonical tree of t's word), None when t is canonical already
    if isinstance(t, str): return None
    _, a, b, c = t
    if not isinstance(a, str):
        _, a1, a2, a3 = a
        return tr(f'(Base6.glue_of {B5} {show(a1)} {show(a2)} {show(a3)} {show(b)} {show(c)})', norm(('tri', a1, a2, ('tri', a3, b, c))))
    if not isinstance(b, str):
        _, b1, b2, b3 = b
        return tr(f'(Base6.n23 {B5} {show(a)} {show(b1)} {show(b2)} {show(b3)} {show(c)})', norm(('tri', a, b1, ('tri', b2, b3, c))))
    p = norm(c)
    return None if p is None else f'(Base6.c3_of {B5} {show(c)} {show(tree(leaves(c)))} {a} {b} {p})'
def conv(p, t1, t2):   # from p : K t1 t2 to K canon(t1) canon(t2)
    return tr(sy(norm(t1)), tr(p, norm(t2)))
def unconv(p, t1, t2):  # from p : K canon(t1) canon(t2) to K t1 t2
    return tr(norm(t1), tr(p, sy(norm(t2))))
def emit(P, name, prem, out):
    ARGS = 'carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h'
    need = {}; order = []; cuts = []; CUT = 64
    def chain(n, a, b):
        # the ties along the path from a to b, one `trans` after another; a long path is cut into pieces of CUT
        # ties, each piece a theorem of its own with its two words stated, so that no term is deep
        path = P.path(n, a, b); ts = []; x = a; x0 = a; piece = None; k = 0
        if not path: return f'(Base6.refl {B6} {show(tree(dec(a, n)))})'
        for i, (e, fwd) in enumerate(path):
            want(e); t = f'(e{e} {ARGS})'; piece = tr(piece, t if fwd else sy(t)); k += 1
            x = P.ev[e][2] if fwd else P.ev[e][1]
            if k == CUT and len(path) > CUT:
                h = len(P.ev) + len(cuts); cuts.append(h)
                need[h] = (show(tree(dec(x0, n))), show(tree(dec(x, n))), piece); order.append(h)
                ts.append(f'(e{h} {ARGS})'); piece = None; k = 0; x0 = x
        if piece is not None: ts.append(piece)
        if len(ts) > CUT: raise AssertionError('a path of more than CUT pieces')
        out = None
        for t in ts: out = tr(out, t)
        return out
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
    g0, g1 = P.goal; letters = P.goal == ('T', 'F')
    final = chain(len(g0), enc(g0), enc(g1))
    what = 'the letters `T` and `F`' if letters else f'`{" ".join(g0)}` and `{" ".join(g1)}`'
    thm = 'collapse' if letters else 'pulled'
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

/-! Written by `results/src/mirror/chain.py`. Over the eleven lines, `{" ".join(prem[0])} ~ {" ".join(prem[1])}` ties {what}.
Each theorem `eN` is one tie between two written words, each word as its canonical tree `[x1 x2 [x3 x4 [...]]]`, by one
instance of a line (or, where a chain of ties is long, a piece of that chain): an exchange, the premise `h`, a context around an earlier tie (the push inside, in front, behind),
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
/-- {"the letters tied" if letters else "the two words tied"} -/
theorem {thm} : K {show(tree(g0))} {show(tree(g1))} :=
{lay(final)}

end Chain
end {name}
end Tristar3

#print axioms Tristar3.{name}.{thm}
''')
        open(out, 'w').write(close_exchanges(f.getvalue()))
    return len(order) - len(cuts)
if __name__ == '__main__':
    lmax, u, v, out = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
    name = sys.argv[5] if len(sys.argv) > 5 else 'Chain'
    goal = next((tuple(a.split('/')) for a in sys.argv[6:] if '/' in a), ('T', 'F'))
    P = Proved(lmax, (u, v), goal)
    if not P.done: raise SystemExit(f'{u} ~ {v}: no tie of {goal[0]} and {goal[1]} among the words to {lmax}')
    n = emit(P, name, (u, v), out)
    print(f'{u} ~ {v}: {goal[0]} ~ {goal[1]} among the words to {lmax}; {len(P.ev)} merges, {n} of them in the chain; written to {out}')
