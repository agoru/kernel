"""Three TriStars at a host, over the eleven lines (section "Why three" of the article).

It writes, as chains, the frames, the middle ties, the clauses, the return, the half-turn and the shared frame of the
cubes, and, as derived rules (a tie as a binder, not chains), the slots of a host (two tied give the third).

At the host of the letter q the frame F_k^q has the loads q^k a^3 q^(6-k), a = F, B, T, each a word of nine letters (the
right comb). For k = 0, 2, 4 each frame holds its six clauses in front of every word, one per assignment of the roles
front, pivot and back to its loads: the star table of that TriStar. The steps: the middle tie b^3 q^6 a^3 ~ a^3 q^6 c^3
(c the third letter beside a and b), a chain of exchanges and laps found by a search over strings of twelve letters;
the tie carried in front of q^k; the regroupings between the frame's words and the comb of their letters; the clause
from two passes. The slots: a premise tying the load a of F_k^q to that of F_(k+2)^q, carried behind q^2 and pulled off
behind, ties the load a of F_(k+2)^q to that of F_(k+4)^q (indices modulo 6, the return q^6 a^3 ~ a^3 q^6 closing them).

usage: gen_hosts.py OUT.lean   (Python 3, standard library)"""
import os
import sys
from collections import deque
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

L = 'FBT'
def third(a, b): return next(c for c in L if c not in (a, b))
B5 = 'carry pullF pullB meet nest'
B3 = 'meet nest pullF'
def trn(p, q): return f'(Base6.trans {B3} {p} {q})'
def sym(p): return f'(Base6.symm {B3} {p})'
def refl(t): return f'(Base6.refl {B3} {t})'

# terms: a letter 'F', the variable name in a list ['V'], or a tuple (a, b, c)
def show(t):
    if isinstance(t, str): return t
    if isinstance(t, list): return t[0]
    return f'(tri {show(t[0])} {show(t[1])} {show(t[2])})'
def comb(s, end):
    """the right comb of the letters s (any length) in front of the term end"""
    assert len(s) % 2 == 0
    t = end
    for i in range(len(s) - 2, -1, -2): t = (s[i], s[i + 1], t)
    return t
def word(s):
    assert len(s) % 2 == 1
    return comb(s[:-1], s[-1])
def leaf(t): return not isinstance(t, tuple)

def flat(t):
    """a proof of t ~ the right comb of its leaves, and that comb"""
    steps = []
    cur = t
    def go(t):
        # returns (proof of t ~ flat t, flat t)
        if leaf(t): return None, t
        a, b, c = t
        if not leaf(a):
            a1, a2, a3 = a
            nxt = (a1, a2, (a3, b, c))
            p0 = f'(Base6.glue_of {B5} {show(a1)} {show(a2)} {show(a3)} {show(b)} {show(c)})'
            p1, f = go(nxt)
            return (p0 if p1 is None else trn(p0, p1)), f
        if not leaf(b):
            b1, b2, b3 = b
            nxt = (a, b1, (b2, b3, c))
            p0 = f'(Base6.n23 {B5} {show(a)} {show(b1)} {show(b2)} {show(b3)} {show(c)})'
            p1, f = go(nxt)
            return (p0 if p1 is None else trn(p0, p1)), f
        p1, f = go(c)
        if p1 is None: return None, t
        return f'(Base6.c3_of {B5} _ _ {show(a)} {show(b)} {p1})', (a, b, f)
    return go(t)

# rules on strings in front of every word: name -> (lhs, rhs, lean term of type forall W, K (comb lhs W) (comb rhs W))
RULES = []
for p in L:
    for b in L:
        if b == p: continue
        c = third(p, b)
        RULES.append((b + p * 3, p * 3 + c, f'(Base6.exch_of {B5} e{b}{p}{c})', f'x{b}{p}{c}'))
for q in L:
    for p in L:
        if p == q: continue
        r = third(p, q)
        RULES.append((q * 6, p * 6,
                      f'(Spine.Centre.lap {B5} (Base6.exch_of {B5} e{r}{q}{p}) (Base6.exch_of {B5} e{r}{p}{q}) '
                      f'(Base6.exch_of {B5} e{q}{r}{p}))', f'lap{q}{p}'))

def neighbours(s):
    for lhs, rhs, term, name in RULES:
        n = len(lhs)
        for i in range(len(s) - n + 1):
            if s[i:i + n] == lhs: yield s[:i] + rhs + s[i + n:], (i, lhs, rhs, term, name, False)
            if s[i:i + n] == rhs: yield s[:i] + lhs + s[i + n:], (i, rhs, lhs, term, name, True)

def search(a, b):
    """a shortest chain of rule applications from string a to string b (breadth first, both ends)"""
    if a == b: return []
    pa, pb = {a: None}, {b: None}
    qa, qb = deque([a]), deque([b])
    while qa and qb:
        for (q, pp, other, forward) in ((qa, pa, pb, True), (qb, pb, pa, False)):
            for _ in range(len(q)):
                s = q.popleft()
                for t, st in neighbours(s):
                    if t in pp: continue
                    pp[t] = (s, st)
                    if t in other:
                        x = t
                        left = []
                        m = x
                        while pa[m] is not None:
                            s0, st0 = pa[m]; left.append((s0, m, st0)); m = s0
                        left.reverse()
                        right = []
                        m = x
                        while pb[m] is not None:
                            s0, st0 = pb[m]
                            i, l, r, term, name, inv = st0
                            right.append((m, s0, (i, r, l, term, name, not inv))); m = s0
                        return left + right
                    q.append(t)
    raise ValueError((a, b))

def step_proof(s, t, st, end):
    """a proof of comb(s, end) ~ comb(t, end) for one rule application st"""
    i, l, r, term, name, inv = st
    n = len(l)
    h = (lambda W: sym(f'({term} {W})')) if inv else (lambda W: f'({term} {W})')
    if i % 2 == 0:
        p = h(show(comb(s[i + n:], end)))
        start = i
    else:
        a, nn = s[i - 1], s[i + n]
        R = comb(s[i + n + 1:], end)
        X = (a, comb(l, nn), R); Xp = (a, comb(r, nn), R)
        fx, _ = flat(X); fxp, _ = flat(Xp)
        p = trn(sym(fx), trn(f'(carry _ _ {a} {show(R)} {h(nn)})', fxp))
        start = i - 1
    for j in range(start - 2, -1, -2):
        p = f'(Base6.c3_of {B5} _ _ {s[j]} {s[j + 1]} {p})'
    return p

def chain_proof(chain, end):
    p = None
    for s, t, st in chain:
        q = step_proof(s, t, st, end)
        p = q if p is None else trn(p, q)
    return p

HEAD = '''module

prelude
public import SpineCentre

/-! Three TriStars at a host, over the eleven lines (generated by `results/src/hosts/gen_hosts.py`).

The host of the letter `q` (a coset of `⟨q⟩` in the tree of the amalgam, the group of Q6 modulo the lap) carries the
frames `F k q`, `k = 0, 2, 4`, with the loads `q^k a³ q^(6-k)`, `a` each letter, words of nine letters; `F 0 q` is the
frame of the cubes with the lap behind each load. Each frame holds its six clauses in front of every word, one for each
assignment of the roles front, pivot and back to its three loads (`clause_k_q_a_b`: pivot `a`, front `b`): the star table
of that TriStar. The three share the load `q⁹`. The step `q²` carries each frame to the next and the third step returns
(`ret_q_a`); the step `q³` keeps `F 0 q` and exchanges its two other loads (`half_q_a`), the half-turn of Fig. 1; `F 0 q`
is one frame at the three hosts (`frame0_a_q_p`). The slots (`slot_k_q_a`, derived rules, not chains): a tie of the load
`a` at two of the three frames gives its tie at the third. The count, that a host of a quotient of the tree keeps one or
three slots, never two, is a statement about models, the amalgam's metatheorem, not a theorem here. The three frames are
different in Q6 at a letter `a` other than `q`, where their loads are pairwise apart (the normal form of the amalgam): a
separation in a model, never a theorem here. The middle ties `mid_q_a_b`, `b³ q⁶ a³ ~ a³ q⁶ c³` in front of every word,
are chains of exchanges and laps. Every theorem names the lines it uses and depends on no axiom. -/

@[expose] public section

namespace Tristar3
namespace Hosts

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

'''
ALLX = 'eBTF eFTB eTFB eBFT eTBF eFBT'
def inc(used): return f'include tri F B T K carry pullF pullB {" ".join(used)} meet nest in\n'
USED = {}

def load(q, k, a): return q * k + a * 3 + q * (6 - k)

def main(out):
    lean = [HEAD]
    log = []
    names = []
    # the middle ties
    for q in L:
        for a in L:
            for b in L:
                if b == a: continue
                c = third(a, b)
                s0, s1 = b * 3 + q * 6 + a * 3, a * 3 + q * 6 + c * 3
                ch = search(s0, s1)
                log.append(f'mid_{q}_{a}_{b} {s0} -> {s1} : ' + ' '.join(
                    f'{st[4]}{"-" if st[5] else "+"}@{st[0]}' for _, _, st in ch))
                W = ['W']
                pr = chain_proof(ch, W) if ch else refl(show(comb(s0, W)))
                nm = f'mid_{q}_{a}_{b}'; names.append(nm)
                USED[nm] = [e for e in ALLX.split() if e in pr]
                lean.append(inc(USED[nm]) + f'/-- `{s0} ~ {s1}` in front of every word: {len(ch)} steps -/\n'
                            f'theorem {nm} (W : Word) :\n    K {show(comb(s0, W))} {show(comb(s1, W))} :=\n  {pr}\n\n')
    # the clauses at the frames F k q, k = 0, 2, 4
    for q in L:
        for k in (0, 2, 4):
            for a in L:
                for b in L:
                    if b == a: continue
                    c = third(a, b)
                    A, Bw, C = word(load(q, k, a)), word(load(q, k, b)), word(load(q, k, c))
                    V = ['V']
                    def pass_(front, back):
                        # [front A V] ~ [A back V] at every V: flatten, the middle tie carried in front of q^k, back
                        f1, _ = flat((word(load(q, k, front)), A, V))
                        f2, _ = flat((A, word(load(q, k, back)), V))
                        end = comb(q * (6 - k), V)
                        m = f'mid_{q}_{a}_{front}'
                        inner = f'({m} tri F B T K carry pullF pullB {" ".join(USED[m])} meet nest {show(end)})'
                        for j in range(k - 2, -1, -2):
                            inner = f'(Base6.c3_of {B5} _ _ {q} {q} {inner})'
                        return trn(f1, trn(inner, sym(f2)))
                    w = ['w']
                    h1 = f'(fun V : Word => {pass_(b, c)})'
                    h2 = f'(fun V : Word => {pass_(c, b)})'
                    sA, sB, sC = show(A), show(Bw), show(C)
                    body = (f'  have h1 : ∀ V : Word, K (tri {sB} {sA} V) (tri {sA} {sC} V) := {h1}\n'
                            f'  have h2 : ∀ V : Word, K (tri {sC} {sA} V) (tri {sA} {sB} V) := {h2}\n'
                            f'  {trn("(h1 _)", trn(sym(f"(Base6.n23 {B5} {sA} {sC} {sA} {sA} w)"), trn(f"(carry _ _ {sA} w (h2 {sA}))", trn(f"(Base6.n23 {B5} {sA} {sA} {sB} {sA} w)", f"(Base6.c3_of {B5} _ _ {sA} {sA} (h1 w))"))))}\n')
                    nm = f'clause_{k}_{q}_{a}_{b}'; names.append(nm)
                    log.append(f'{nm} front {load(q, k, b)} pivot {load(q, k, a)} back {load(q, k, c)} : passes mid_{q}_{a}_{b} mid_{q}_{a}_{c}')
                    used = [e for e in ALLX.split() if e in USED[f'mid_{q}_{a}_{b}'] + USED[f'mid_{q}_{a}_{c}']]
                    lean.append(inc(used) + f'/-- the clause at the frame `F {k} {q}`, pivot `{a}`, front `{b}`, back `{c}` -/\n'
                                f'theorem {nm} (w : Word) :\n    K (tri {sB} {sA} (tri {sA} {sA} w)) (tri {sA} {sA} (tri {sA} {sC} w)) :=\n' + body + '\n')
    # closed words: u ~ v from the row u p ~ v p in front of the word p, through [u p p] ~ [v p p] and the pull behind
    def leaves(t):
        return [t] if isinstance(t, str) else leaves(t[0]) + leaves(t[1]) + leaves(t[2])
    def closed(nm, doc, u, v, p='F'):
        s0, s1 = ''.join(leaves(u)) + p, ''.join(leaves(v)) + p
        ch = search(s0, s1)
        log.append(f'{nm} {s0} -> {s1} : ' + ' '.join(f'{st[4]}{"-" if st[5] else "+"}@{st[0]}' for _, _, st in ch))
        fu, _ = flat((u, p, p)); fv, _ = flat((v, p, p))
        mid = chain_proof(ch, p) if ch else refl(show(comb(s0, p)))
        pr = f'(pullB {p} {p} _ _ {trn(fu, trn(mid, sym(fv)))})'
        used = [e for e in ALLX.split() if e in pr]
        USED[nm] = used
        names.append(nm)
        lean.append(inc(used) + f'/-- {doc}: {len(ch)} steps -/\ntheorem {nm} :\n    K {show(u)} {show(v)} :=\n  {pr}\n\n')
    for q in L:
        for a in L:
            if a == q: continue
            c = third(q, a)
            closed(f'ret_{q}_{a}', f'the third step `{q}²` returns: `{q*6+a*3} ~ {a*3+q*6}`', word(q * 6 + a * 3), word(a * 3 + q * 6))
            closed(f'half_{q}_{a}', f'the step `{q}³` keeps the frame and exchanges the loads other than `{q*9}`: '
                   f'`{q*3+a*3+q*3} ~ {c*3+q*6}`', word(q * 3 + a * 3 + q * 3), word(c * 3 + q * 6))
    for a in L:
        for q, p in __import__('itertools').combinations(L, 2):
            closed(f'frame0_{a}_{q}_{p}', f'the frame `F 0` is one at the letters `{q}` and `{p}`: `{a*3+q*6} ~ {a*3+p*6}`',
                   word(a * 3 + q * 6), word(a * 3 + p * 6))
    # the slots: a tie of the load a at F_k and F_(k+2) gives it at F_(k+2) and F_(k+4), indices modulo 6
    for q in L:
        for a in L:
            if a == q: continue
            ret = f'(ret_{q}_{a} tri F B T K carry pullF pullB {" ".join(USED[f"ret_{q}_{a}"])} meet nest)'
            G = word(q * 6 + a * 3)                      # the return of F_0: q^6 a^3
            Fr = {k: word(load(q, k, a)) for k in (0, 2, 4)}
            for k in (0, 2, 4):
                k2, k4 = (k + 2) % 6, (k + 4) % 6
                c = f'(Base6.c3_of {B5} _ _ {q} {q} h)'     # the premise carried behind q q
                lo = Fr[k2] if k != 4 else G                # q q load(k) is lo q q
                hi = Fr[k4] if k != 2 else G                # q q load(k+2) is hi q q
                assert ''.join(leaves(lo)) + q + q == q + q + load(q, k, a)
                assert ''.join(leaves(hi)) + q + q == q + q + load(q, k2, a)
                fl, _ = flat((lo, q, q)); fh, _ = flat((hi, q, q))
                core = f'(pullB {q} {q} _ _ {trn(fl, trn(c, sym(fh)))})'   # lo ~ hi, the q q pulled off behind
                if k == 0: pr = core
                elif k == 2: pr = trn(core, ret)
                else: pr = trn(sym(ret), core)
                nm = f'slot_{k}_{q}_{a}'; names.append(nm)
                used = [e for e in ALLX.split() if e in pr]
                head = inc(used) if used else ('include tri ' + ' '.join(x for x in L if x in (q, a))
                                               + ' K carry pullF pullB meet nest in\n')
                lean.append(head + f'/-- the slot rule at the host `{q}`: the load `{a}` tied at `F {k} {q}` and '
                            f'`F {k2} {q}` is tied at `F {k2} {q}` and `F {k4} {q}` -/\n'
                            f'theorem {nm} (h : K {show(Fr[k])} {show(Fr[k2])}) :\n    K {show(Fr[k2])} {show(Fr[k4])} :=\n  {pr}\n\n')
    lean.append('end TriStar\n\n' + ''.join(f'#print axioms {n}\n' for n in names) + '\nend Hosts\nend Tristar3\n')
    open(out, 'w').write(relabel(''.join(lean), priors_of(*EARLIER))[0])
    print(len(names), 'theorems:', ', '.join(f'{k} {sum(n.startswith(k + "_") for n in names)}'
                                            for k in ('mid', 'clause', 'ret', 'half', 'frame0', 'slot')))

if __name__ == '__main__':
    main(sys.argv[1])
