"""Writes `NativeSelfPlace.lean`, `NativeOutNest.lean` and `NativeNestOne.lean`: the nesting at every word from one
rule at one letter (OUT), and one nesting rule from the other. Run by `gen.py`, which sets `g` to itself before this
file runs; it is no script of its own.

`NativeSelfPlace.lean` is written as it stands below (`SELFPLACE`): five chains, each a few steps. The other two files
are written from the chains of a bounded closure of the law at one letter with free words: terms are the bracketings
of `l^p v^k l^q` (`brackets`), and the closure joins two terms by a rule at the top (`top_moves`), by the congruence,
or by a pull-back along the doubled letter in front, behind, or through the self-dual place. Each tie the goals need
is read off the closure as a path of single steps, and each pull-back on the way is a theorem of its own
(`out_step_*`, `one_step_*`). Nothing found here is trusted: Lean checks every term.
"""
from collections import deque
from functools import lru_cache

@lru_cache(None)
def brackets(seq):
    """every bracketing of the sequence of leaves `seq` as acts of three"""
    if len(seq) == 1:
        return (seq[0],)
    out, n = [], len(seq)
    for i in range(1, n - 1, 2):
        for j in range(i + 1, n, 2):
            if (n - j) % 2 == 1:
                for u in brackets(seq[:i]):
                    for c in brackets(seq[i:j]):
                        for v in brackets(seq[j:]):
                            out.append((u, c, v))
    return tuple(out)

VARS = 'abcde'
def top_moves(t, mode):
    X, Y, Z = t
    if mode == 'OUT':
        if isinstance(Y, tuple) and Y[1] == 'l': yield (X, Y[0], ('l', Y[2], Z)), ('N23', (X, Y[0], Y[2], Z))
        if isinstance(X, tuple) and X[2] == 'l': yield (X[0], (X[1], 'l', Y), Z), ('N12', (X[0], X[1], Y, Z))
        if isinstance(X, tuple) and X[0] == 'l' and Z == 'l': yield ('l', (X[1], X[2], Y), 'l'), ('OUT12', (X[1], X[2], Y))
        if X == 'l' and Z == 'l' and isinstance(Y, tuple): yield ('l', Y[0], (Y[1], Y[2], 'l')), ('OUT23', (Y[0], Y[1], Y[2]))
    if mode == 'ONE':    # the first of the two nesting rules, at every word
        if isinstance(X, tuple): yield (X[0], (X[1], X[2], Y), Z), ('NEST12', (X[0], X[1], X[2], Y, Z))

class Proofs:
    def __init__(self, nmax, mode):
        self.mode = mode
        wins = [()] + [tuple(VARS[i:j]) for i in range(5) for j in range(i + 1, 6)]
        self.seqs = [('l',) * p + w + ('l',) * q for w in wins for p in range(nmax + 1) for q in range(nmax + 1)
                     if (p + len(w) + q) % 2 == 1 and p + len(w) + q <= nmax]
        self.par, self.adj, self.time = {}, {}, 0
        for s in self.seqs:
            for b in brackets(s): self.par[b] = b; self.adj[b] = []
        self.run()
    def find(self, x):
        while self.par[x] != x: x = self.par[x]
        return x
    def union(self, a, b, just):
        ra, rb = self.find(a), self.find(b)
        if ra == rb: return False
        self.par[ra] = rb
        self.time += 1
        self.adj[a].append((b, just, self.time, +1)); self.adj[b].append((a, just, self.time, -1))
        return True
    def run(self):
        pads = [('F', lambda t: ('l', 'l', t)), ('B', lambda t: (t, 'l', 'l')), ('M', lambda t: ('l', t, 'l'))]
        while True:
            ch = False
            for t in list(self.par):
                if isinstance(t, str): continue
                for m, j in top_moves(t, self.mode): ch |= self.union(t, m, ('move',) + j)
                n = tuple(self.find(p) for p in t)
                if n != t: ch |= self.union(t, n, ('cong',))
            for s in self.seqs:
                bs = brackets(s)
                for nm, pad in pads:
                    if pad(bs[0]) not in self.par: continue
                    seen = {}
                    for b in bs:
                        r = self.find(pad(b))
                        if r in seen: ch |= self.union(b, seen[r], ('pb', nm))
                        else: seen[r] = b
            if not ch: break
    def path(self, a, b, tmax):
        """the steps from a to b along edges older than tmax"""
        if a == b: return []
        prev, q = {a: None}, deque([a])
        while q:
            u = q.popleft()
            if u == b: break
            for w, j, tm, sg in self.adj[u]:
                if tm < tmax and w not in prev:
                    prev[w] = (u, j, tm, sg); q.append(w)
        assert b in prev, ('no path', a, b)
        out, u = [], b
        while prev[u] is not None:
            p, j, tm, sg = prev[u]; out.append((p, u, j, tm, sg)); u = p
        return out[::-1]

def L(t):
    return 'x' if t == 'l' else t if isinstance(t, str) else '(Word.tri %s %s %s)' % tuple(L(p) for p in t)
def S(t):
    return 'x' if t == 'l' else t if isinstance(t, str) else '[%s]' % ' '.join(S(p) for p in t)

class Emit:
    HYP = ['tie_refl', 'tie_meet', 'tie_cong', 'tie_N12_x', 'tie_N23_x', 'tie_pbF_x', 'tie_pbB_x', 'out12', 'out23', 'nest12']
    def __init__(self, P, prefix):
        self.P, self.lemmas, self.memo, self.prefix = P, [], {}, prefix
    def chain(self, a, b, tmax):
        """(Lean term of R a b, set of hypotheses used)"""
        steps = self.P.path(a, b, tmax)
        if not steps: return 'tie_refl %s' % L(a), {'tie_refl'}
        terms, used = [], set()
        for u, w, j, tm, sg in steps:
            src, dst = (u, w) if sg > 0 else (w, u)          # the edge was recorded as src ~ dst
            t, us = self.edge(src, dst, j, tm)
            if sg < 0: t, us = '(tie_back tie_refl tie_meet %s)' % t, us | {'tie_refl', 'tie_meet'}
            terms.append(t); used |= us
        out = terms[-1]
        for t in reversed(terms[:-1]):
            out = '(tie_trans tie_refl tie_meet %s %s)' % (t, out); used |= {'tie_refl', 'tie_meet'}
        return out, used
    def edge(self, src, dst, j, tm):
        if j[0] == 'move':
            rule, args = j[1], j[2]
            name = {'N12': 'tie_N12_x', 'N23': 'tie_N23_x', 'OUT12': 'out12', 'OUT23': 'out23', 'NEST12': 'nest12'}[rule]
            return '(%s %s)' % (name, ' '.join(L(a) for a in args)), {name}
        if j[0] == 'cong':
            parts, used = [], {'tie_cong'}
            for p, q in zip(src, dst):
                t, us = self.chain(p, q, tm); parts.append('(%s)' % t if not t.startswith('(') else t); used |= us
            return '(tie_cong %s)' % ' '.join(parts), used
        return self.lemma(src, dst, j[1], tm)
    def lemma(self, src, dst, kind, tm):
        key = (src, dst)
        if key not in self.memo:
            pad = {'F': lambda t: ('l', 'l', t), 'B': lambda t: (t, 'l', 'l'), 'M': lambda t: ('l', t, 'l')}[kind]
            inner, used = self.chain(pad(src), pad(dst), tm)
            if kind == 'F': body, used = 'tie_pbF_x %s' % inner, used | {'tie_pbF_x'}
            elif kind == 'B': body, used = 'tie_pbB_x %s' % inner, used | {'tie_pbB_x'}
            else:
                one = self.P.mode == 'ONE'
                used |= {'tie_refl', 'tie_meet', 'tie_cong', 'tie_pbF_x', 'tie_pbB_x', 'nest12' if one else 'out12'}
                at = '(nest12 x x %s x x)' if one else '(out12 x %s x)'
                body = ('self_pull_at tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x %s %s %s'
                        % (at % L(src), at % L(dst), inner))
            vs = [v for v in VARS if v in S(src)]
            name = '%s_step_%d' % (self.prefix, len(self.lemmas) + 1)
            self.memo[key] = (name, vs, used)
            self.lemmas.append((name, vs, used, src, dst, body, kind))
        name, vs, used = self.memo[key]
        hy = [h for h in self.HYP if h in used]
        return '(%s %s)' % (name, ' '.join(hy + vs)), set(used)

HEAD = {'OUT': '''module

prelude
public import NativeSelfPlace

/-!
# The nesting with one letter at the two dual places gives the nesting at every word

The word is read as the 3+1: the act is the centre, outside its three places; the first and last places are the
dual legs and the middle place is the self-dual leg. `out12`, `out23`: the nesting at any word `c`, with any words
`b`, `d` beside it in the string and the letter `x` at the two dual places of the outer act,
`[[x b c] d x] ~ [x [b c d] x] ~ [x b [c d x]]`. With the law's rules at the one letter `x` (its nesting, its two
pull-backs, the congruence), this gives the nesting at every word with every four words beside it in the string,
`nest12_of_out` and `nest23_of_out`. The steps `out_step_*` are the ties pulled back on the way, each along a doubled
letter in front (`F`), behind (`B`) or through the self-dual place (`M`, by `self_pull_at`).
The chains were found by a bounded closure and written by `gen_out.py`; Lean checks them.

OUT is a hypothesis here, not a rule of the law: the law nests at its three letters alone, and OUT is not derived from
it here, and no separation of the two is stated here. So these theorems are conditionals: OUT, with the law's
rules at one letter, gives the nesting at every word.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

section out
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (Word.tri (Word.tri a b x) d e) (Word.tri a (Word.tri b x d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e)))
  (tie_pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)
  (out12 : ∀ (b c d : Word), R (Word.tri (Word.tri x b c) d x) (Word.tri x (Word.tri b c d) x))
  (out23 : ∀ (b c d : Word), R (Word.tri x (Word.tri b c d) x) (Word.tri x b (Word.tri c d x)))
''', 'ONE': '''module

prelude
public import NativeSelfPlace

/-!
# One of the two nesting rules gives the other

`nest12`: the first nesting rule at every word, `[[a b c] d e] ~ [a [b c d] e]`. With the law's two pull-backs
along the doubled letter `x` and the congruence, and with no nesting rule of the law, this gives the second
nesting rule at every word, `nest23_of_nest12`: five steps of `nest12` inside the self-dual place of `[x _ x]`, the
act with the letter `x` at its two dual places, then the pull-back through the self-dual place (`self_pull_at`).
The chain was found by a bounded closure and written by `gen_out.py`; Lean checks it.

`nest12` at every word is a hypothesis here, not a rule of the law, which nests at its three letters alone: the
theorem is a conditional, one nesting rule at every word from the other.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

section one
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)
  (nest12 : ∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e))
'''}

def write(mode, prefix, fname, section, goals):
    P = Proofs(9, mode)
    E = Emit(P, prefix)
    finals = []
    for name, doc, l, r in goals:
        assert P.find(l) == P.find(r), 'not derived within the bound'
        t, used = E.chain(l, r, P.time + 1)
        finals.append((name, doc, l, r, t, used))
    out = [HEAD[mode]]
    kinds = {'F': 'pulled back along the doubled letter in front', 'B': 'pulled back along the doubled letter behind',
             'M': 'pulled back through the self-dual place'}
    for name, vs, used, src, dst, body, kind in E.lemmas:
        hy = [h for h in E.HYP if h in used]
        out.append('include %s in\n/-- `%s ~ %s`, %s -/\ntheorem %s%s :\n    R %s %s :=\n  %s\n'
                   % (' '.join(hy), S(src), S(dst), kinds[kind], name, (' (%s : Word)' % ' '.join(vs)) if vs else '', L(src), L(dst), body))
    for name, doc, l, r, t, used in finals:
        hy = [h for h in E.HYP if h in used]
        same = [n for n, vs, u, src, dst, *_ in E.lemmas if L(src) == L(l) and L(dst) == L(r)]
        if same:
            doc += ', the same statement as `%s`, named for what it gives' % same[0]
        out.append('include %s in\n/-- %s: `%s ~ %s` -/\ntheorem %s (a b c d e : Word) :\n    R %s %s :=\n  %s\n'
                   % (' '.join(hy), doc, S(l), S(r), name, L(l), L(r), t))
    out.append('end %s\n\nend Tristar3' % section)
    text = '\n'.join(out) + '\n'
    g.FILES[fname] = text
    return [n for n, *_ in E.lemmas] + [n for n, *_ in finals]

SELFPLACE = """module

prelude
public import NativeSteps

/-!
# The self-dual place of the act: what the law proves with a word that is no letter

The word is read as the 3+1: the act is the centre, outside its three places; the first and last places are the
dual legs and the middle place is the self-dual leg. The law nests at the three letters alone. Its two pull-backs
run along a doubled letter in front, `[c c _]`, and behind, `[_ c c]`. It has no pull-back through the self-dual
place, `[c _ c]`, with the letter at the two dual places. This file states what holds with a word `c` that is no
letter, in three strengths. Each rule used is a hypothesis; each proof is a chain.

* `mid_lift`: from the nesting at two letters alone. Inside the self-dual place of an act `[a _ f]`, the letters
  `y`, `x` and a word `c` re-bracket: `[a [[p y c] x e] f] ~ [a [p y [c x e]] f]`, at every `c`.
* `top_lift`, `front_behind`: the same outside any act, `[[p y c] x e] ~ [p y [c x e]]`, and the doubled letter in
  front and behind in either order, `[[x x c] x x] ~ [x x [c x x]]`. Both take one more rule, the pull-back
  through the self-dual place at a letter (`self_x`: `[x u x] ~ [x v x]` gives `u ~ v`), which is not a rule of
  the law.
* `self_pull_at`: the nesting at the two words `u`, `v`, each at one writing, gives that pull-back at `u` and `v`.
  `self_pull_of_nest`: so the nesting at every word gives the pull-back through the self-dual place.

The pull-back through the self-dual place (`self_x`) and the nesting at every word (`nest12`) are hypotheses here,
not rules of the law: `top_lift`, `front_behind` and `self_pull_of_nest` are conditionals on them.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

/-! ## From the nesting at two letters: the re-bracketing with every word, inside the self-dual place -/

section mid
variable {R : Word → Word → Prop} {x y : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_N23_x : ∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (Word.tri a (Word.tri b y d) e) (Word.tri a b (Word.tri y d e)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- inside the self-dual place of `[a _ f]`, the letters `y`, `x` and any word `c` re-bracket: both sides go to
`[a p [y c [x e f]]]` -/
theorem mid_lift (a p c e f : Word) :
    R (Word.tri a (Word.tri (Word.tri p y c) x e) f) (Word.tri a (Word.tri p y (Word.tri c x e)) f) :=
  tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_x a (Word.tri p y c) e f) (tie_N23_y a p c (Word.tri x e f)))
    (tie_back tie_refl tie_meet
      (tie_trans tie_refl tie_meet (tie_N23_y a p (Word.tri c x e) f)
        (tie_push tie_refl tie_cong (tie_N23_x y c e f))))

end mid

/-! ## With the pull-back through the self-dual place at a letter: the same outside any act -/

section top
variable {R : Word → Word → Prop} {x y : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_N23_x : ∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (Word.tri a (Word.tri b y d) e) (Word.tri a b (Word.tri y d e)))
  (self_x : ∀ {u v : Word}, R (Word.tri x u x) (Word.tri x v x) → R u v)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y self_x in
/-- the re-bracketing of the letters `y`, `x` and any word `c`, outside any act -/
theorem top_lift (p c e : Word) :
    R (Word.tri (Word.tri p y c) x e) (Word.tri p y (Word.tri c x e)) :=
  self_x (mid_lift tie_refl tie_meet tie_cong tie_N23_x tie_N23_y x p c e x)

include tie_refl tie_meet tie_cong tie_N23_x self_x in
/-- the doubled letter in front and behind, in either order, with any word `c` -/
theorem front_behind (c : Word) :
    R (Word.tri (Word.tri x x c) x x) (Word.tri x x (Word.tri c x x)) :=
  self_x (mid_lift tie_refl tie_meet tie_cong tie_N23_x tie_N23_x x x c x x)

end top

/-! ## From the nesting at two words: the pull-back through the self-dual place at those two -/

section self
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)
  (nest12 : ∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e))

include tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x in
/-- the nesting at the word `u` and at the word `v`, each with the letter `x` at the four other places of its string,
gives the pull-back through the self-dual place at `u` and `v` -/
theorem self_pull_at {u v : Word}
    (nu : R (Word.tri (Word.tri x x u) x x) (Word.tri x (Word.tri x u x) x))
    (nv : R (Word.tri (Word.tri x x v) x x) (Word.tri x (Word.tri x v x) x))
    (h : R (Word.tri x u x) (Word.tri x v x)) : R u v :=
  tie_pbF_x (tie_pbB_x
    (tie_trans tie_refl tie_meet nu
      (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) h (tie_refl x)) (tie_back tie_refl tie_meet nv))))

include tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x nest12 in
/-- the nesting at every word gives the pull-back through the self-dual place at a letter -/
theorem self_pull_of_nest {u v : Word} (h : R (Word.tri x u x) (Word.tri x v x)) : R u v :=
  self_pull_at tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x (nest12 x x u x x) (nest12 x x v x x) h

end self

end Tristar3
"""

g.FILES['NativeSelfPlace.lean'] = SELFPLACE
THEOREMS = ['mid_lift', 'top_lift', 'front_behind', 'self_pull_at', 'self_pull_of_nest']
_a, _b, _c, _d, _e = VARS
_n12, _n23 = (((_a, _b, _c), _d, _e), (_a, (_b, _c, _d), _e)), ((_a, (_b, _c, _d), _e), (_a, _b, (_c, _d, _e)))
THEOREMS += write('OUT', 'out', 'NativeOutNest.lean', 'out',
                  [('nest12_of_out', 'the nesting at every word, first bracket to second') + _n12,
                   ('nest23_of_out', 'the nesting at every word, second bracket to third') + _n23])
THEOREMS += write('ONE', 'one', 'NativeNestOne.lean', 'one',
                  [('nest23_of_nest12', 'the second nesting rule at every word from the first') + _n23])
