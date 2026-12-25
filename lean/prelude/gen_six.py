"""Write the Lean of the prelude's derived rules and of the kernel's theorems read over it. Usage: gen_six.py SCAN OUTDIR

RGRules.lean   the tie's rules from meet, glue, pullF (refl, symm, trans, one_meet, mid, cong)
Orb3.lean      from the twist both ways at the T cube (twist, yxxx) and the twist at the B cube (xzzz): the other three
               exchanges and both laps
TriB.lean, TriC.lean  the other two kinds of non-cyclic triple of exchanges: the other three exchanges
Any3.lean      the six exchanges: every non-cyclic triple gives the other three (Orb3, TriB and TriC relabelled)
SixRead.lean   every theorem of the kernel read over the prelude's eleven lines: carry, pullF, pullB,
               the six exchanges, meet, nest

SCAN is the scan of the kernel's theorems compiled over a variable sort of words (gen_kernel.py, then
../axioms/ScanPrelude.lean): one line per theorem, its module, its name and its binders in order. Each derivation of
Orb3, TriB and TriC is read off the proof forest of a bounded saturation of the laws on odd words (sat.py): a step is a
law in context, a derived tie in context, or a pull. The saturation finds the derivations; Lean checks each one.
"""
import itertools, os, re, sys, types
sys.setrecursionlimit(20000)
# the saturation, read as source by its path: no folder of the tree is put on `sys.path`, so no module planted beside
# `sat.py` and no bytecode cache of it is loaded in its place
_SAT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sat.py')
_sat = types.ModuleType('sat')
_sat.__file__ = _SAT
exec(compile(open(_SAT, encoding='utf-8').read(), _SAT, 'exec'), _sat.__dict__)
saturate = _sat.saturate
# relabel.py of lean/, read so too: Any3 goes through it, with the files of the prelude built before Any3 as earlier
_REL = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'relabel.py')
_rel = types.ModuleType('relabel')
_rel.__file__ = _REL
exec(compile(open(_REL, encoding='utf-8').read(), _REL, 'exec'), _rel.__dict__)
SCAN, OUT = sys.argv[1], sys.argv[2]

LAWTYPE = {
    'c1': '(c1 : ∀ u v b c : Word, K u v → K (tri u b c) (tri v b c))',
    'c2': '(c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))',
    'c3': '(c3 : ∀ u v a b : Word, K u v → K (tri a b u) (tri a b v))',
    'pullF': '(pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)',
    'pullB': '(pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)',
    'twist': '(twist : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))',
    'meet': '(meet : ∀ a b c : Word, K a c → K b c → K a b)',
    'glue': '(glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))',
    'nest': '(nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))',
    'yxxx': '(yxxx : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))',
    'xyyy': '(xyyy : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))',
    'zyyy': '(zyyy : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))',
    'xzzz': '(xzzz : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))',
    'yzzz': '(yzzz : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))',
    'lapF': '(lapF : ∀ w : Word, K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))))',
    'lapB': '(lapB : ∀ w : Word, K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))))',
    'sq': '(sq : ∀ w : Word, K (tri F F w) (tri T T w))',
    'ft': '(ft : K (tri F T F) (tri T F T))',
    'lapTB': '(lapTB : ∀ w : Word, K (tri T T (tri T T (tri T T w))) (tri B B (tri B B (tri B B w))))',
}
ORDER = ['c1', 'c2', 'c3', 'pullF', 'pullB', 'twist', 'meet', 'glue', 'nest',
         'yxxx', 'xyyy', 'zyyy', 'xzzz', 'yzzz', 'lapF', 'lapB', 'sq', 'ft', 'lapTB']
LAWS = {'twist': ('BTTT', 'TTTF', 1), 'yxxx': ('FTTT', 'TTTB', 1), 'xyyy': ('TFFF', 'FFFB', 1),
        'zyyy': ('BFFF', 'FFFT', 1), 'xzzz': ('TBBB', 'BBBF', 1), 'yzzz': ('FBBB', 'BBBT', 1),
        'lapF': ('FFFFFF', 'TTTTTT', 1), 'lapB': ('BBBBBB', 'TTTTTT', 1), 'sq': ('FF', 'TT', 1), 'ft': ('FTF', 'TFT', 0),
        'lapTB': ('TTTTTT', 'BBBBBB', 1)}
STMT = {'cubeT': ('BBBTTTw', 'TTTFFFw'), 'cubeB': ('TTTBBBw', 'BBBFFFw'), 'yxxx': ('FTTTw', 'TTTBw'), 'xyyy': ('TFFFw', 'FFFBw'), 'zyyy': ('BFFFw', 'FFFTw'), 'xzzz': ('TBBBw', 'BBBFw'),
        'yzzz': ('FBBBw', 'BBBTw'), 'lapF': ('FFFFFFw', 'TTTTTTw'), 'lapB': ('BBBBBBw', 'TTTTTTw'), 'ft': ('FTF', 'TFT')}
LETS = {'twist': 'FBT', 'yxxx': 'FBT', 'xyyy': 'FBT', 'zyyy': 'FBT', 'xzzz': 'FBT', 'yzzz': 'FBT', 'lapF': 'FT',
        'lapB': 'BT', 'sq': 'FT', 'ft': 'FT', 'lapTB': 'BT'}

TR, SY = 'Rules.trans (T := T) meet glue pullF', 'Rules.symm (T := T) meet glue pullF'
MID = 'Rules.mid (T := T) meet glue pullF nest'
def R(e):
    return e[0] if len(e) == 1 else f'(tri {e[0]} {e[1]} {R(e[2:])})'
def trans(p, q):
    if p is None: return q
    if q is None: return p
    return f'({TR} {p} {q})'
def symm(p): return None if p is None else f'({SY} {p})'
def expose(s, j, m):
    """K R(s) R(s with the window s[j:j+m] as one subterm)"""
    if j >= 2:
        p = expose(s[2:], j - 2, m)
        return None if p is None else f'(c3 _ _ {s[0]} {s[1]} {p})'
    if m == 1: return None
    if j == 0:
        beta = s[m:]
        if not beta: return None
        p = expose(s[2:], 0, m - 2)
        inner = None if p is None else f'(c3 _ _ {s[0]} {s[1]} {p})'
        return trans(inner, f'({SY} (glue {s[0]} {s[1]} {R(s[2:m])} {beta[0]} {R(beta[1:])}))')
    beta = s[1 + m:]
    p = expose(s[2:], 1, m - 2)
    inner = None if p is None else f'(c3 _ _ {s[0]} {s[1]} {p})'
    return trans(inner, f'({SY} ({MID} {s[0]} {s[1]} {s[2]} {R(s[3:1 + m])} {R(beta)}))')
def carry(alpha, beta, h):
    if len(alpha) >= 2: return f'(c3 _ _ {alpha[0]} {alpha[1]} {carry(alpha[2:], beta, h)})'
    if len(alpha) == 1: return f'(c2 _ _ {alpha[0]} {R(beta)} {h})'
    if not beta: return h
    return f'(c1 _ _ {beta[0]} {R(beta[1:])} {h})'
def block(s, i, m, sub, law):
    """K R(s) R(s[:i] + sub + s[i+m:]) from law : K R(s[i:i+m]) R(sub)"""
    t = s[:i] + sub + s[i + m:]
    return trans(expose(s, i, m), trans(carry(s[:i], s[i + m:], law), symm(expose(t, i, len(sub)))))
def assoc_back(u, p, q):
    """K (tri R(u) p q) R(u + [p, q])"""
    if len(u) == 1: return None
    inner = assoc_back(u[2:], p, q)
    g = f'(glue {u[0]} {u[1]} {R(u[2:])} {p} {q})'
    return trans(g, None if inner is None else f'(c3 _ _ {u[0]} {u[1]} {inner})')

def derive(mod, ns, laws, goals, N, doc):
    """write MOD.lean: each goal a theorem over the base lines and `laws`, from a saturation at length N"""
    rules = [(nm,) + LAWS[nm] for nm in laws]
    find, path = saturate(N, rules, [STMT[g] for g in goals], proofs=True)
    for g in goals: assert find(STMT[g][0]) == find(STMT[g][1]), (mod, g)
    RULE = {nm: LAWS[nm] for nm in laws}
    name, thms, uses, letters = {}, [], {}, {}
    def call(L, ab):
        hasw = 'w' in ab
        return f'(@{L} Word tri K {" ".join(letters[L])} {" ".join(uses[L])}{" w" if hasw else ""})'
    def lemma(a, b):
        if (a, b) in name: return name[(a, b)]
        p = path(a, b); assert p is not None, (a, b)
        term, deps = None, set()
        for s0, s1, why in p:
            rev = why[0] == 'rev'
            w = why[1] if rev else why
            x, y = (s1, s0) if rev else (s0, s1)
            if w[0] == 'law':
                nm, i = w[1], w[2]; A, Bq, fol = RULE[nm]
                law = f'({nm} {x[i + len(A)]})' if fol else nm
                st = block(list(x), i, len(A) + fol, list(y[i:i + len(Bq) + fol]), law)
            elif w[0] == 'win':
                i, xx, rr = w[1], w[2], w[3]
                L = lemma(xx, rr); deps.add(L)
                st = block(list(x), i, len(xx), list(rr), call(L, xx + rr))
            elif w[0] == 'pF':
                s1_, s2_ = w[1], w[2]
                L = lemma(s1_, s2_); deps.add(L)
                st = f'(pullF {s1_[0]} {s1_[1]} _ _ {call(L, s1_ + s2_)})'
            else:
                s1_, s2_ = w[1], w[2]
                L = lemma(s1_, s2_); deps.add(L)
                pq = list(s1_[-2:])
                h = call(L, s1_ + s2_)
                inner = trans(assoc_back(list(x), pq[0], pq[1]), trans(h, symm(assoc_back(list(y), pq[0], pq[1]))))
                st = f'(pullB {pq[0]} {pq[1]} _ _ {inner})'
            st = symm(st) if rev else st
            term = trans(term, st)
        nm = f'L{len(name)}'; name[(a, b)] = nm
        hasw = 'w' in a + b
        stmt = (f'∀ w : Word, K {R(list(a))} {R(list(b))}' if hasw else f'K {R(list(a))} {R(list(b))}')
        used = {l for l in ORDER if re.search(rf'\b{l}\b', term)} | {l for d in deps for l in uses[d]}
        uses[nm] = [l for l in ORDER if l in used]
        lets = set('T') | {c for c in a + b if c in 'FBT'} | {c for l in uses[nm] for c in LETS.get(l, '')} | \
            {c for d in deps for c in letters[d]}
        letters[nm] = [c for c in 'FBT' if c in lets]
        thms.append((nm, stmt, ('fun w => ' if hasw else '') + term, a, b))
        return nm
    gl = {g: lemma(*STMT[g]) for g in goals}
    out = ['module', '', 'prelude', 'public import RGRules', '', f'/-! {doc} -/', '', '@[expose] public section', '',
           'namespace Tristar3', 'namespace RG', f'namespace {ns}', '']
    for nm, stmt, term, a, b in thms:
        out.append(f'/-- `{a}` ~ `{b}` -/\ntheorem {nm} {{Word : Type}} {{tri : Word → Word → Word → Word}} '
                   f'{{K : Word → Word → Prop}} {{{" ".join(letters[nm])} : Word}}\n    ' +
                   ' '.join(LAWTYPE[l] for l in uses[nm]) + f' :\n    {stmt} :=\n  {term}\n')
    for g, L in gl.items():
        a, b = STMT[g]
        hasw = 'w' in a + b
        stmt = (f'∀ w : Word, K {R(list(a))} {R(list(b))}' if hasw else f'K {R(list(a))} {R(list(b))}')
        gls = ' '.join(c for c in 'FBT' if c in set(letters[L]) | set(a + b))
        out.append(f'/-- `{g}` -/\ntheorem {g} {{Word : Type}} {{tri : Word → Word → Word → Word}} '
                   f'{{K : Word → Word → Prop}} {{{gls} : Word}}\n    ' + ' '.join(LAWTYPE[l] for l in uses[L]) +
                   f' :\n    {stmt} :=\n  @{L} Word tri K {" ".join(letters[L])} {" ".join(uses[L])}\n')
    out += [f'end {ns}', 'end RG', 'end Tristar3', '']
    open(f'{OUT}/{mod}.lean', 'w').write('\n'.join(out))
    return {g: uses[L] for g, L in gl.items()}

RULES = '''module

prelude

/-! The tie's rules from the meet, the glue and the pull in front, each a theorem over the lines it names (no
axiom). -/

@[expose] public section

namespace Tristar3
namespace RG
namespace Rules

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- the tie of a word with itself: the glue met with itself, pulled along `[T T T]` and `T` -/
theorem refl {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (w : Word) : K w w :=
  pullF (tri T T T) T w w (meet _ _ _ (glue T T T T w) (glue T T T T w))
theorem symm {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b : Word} (h : K a b) : K b a :=
  meet b a b (refl (T := T) meet glue pullF b) h
theorem trans {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b c : Word} (h1 : K a b) (h2 : K b c) :
    K a c :=
  meet a c b h1 (symm (T := T) meet glue pullF h2)
theorem one_meet {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {s a c : Word} (h1 : K s a) (h2 : K s c) :
    K a c :=
  trans (T := T) meet glue pullF (symm (T := T) meet glue pullF h1) h2
theorem mid {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  trans (T := T) meet glue pullF (symm (T := T) meet glue pullF (nest a b c d e)) (glue a b c d e)
theorem cong {T : Word} (c1 : ∀ u v b c : Word, K u v → K (tri u b c) (tri v b c))
    (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (c3 : ∀ u v a b : Word, K u v → K (tri a b u) (tri a b v))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') : K (tri u c v) (tri u' c' v') :=
  trans (T := T) meet glue pullF (c1 _ _ c v h1)
    (trans (T := T) meet glue pullF (c2 _ _ u' v h2) (c3 _ _ u' c' h3))

end Rules
end RG
end Tristar3
'''
open(f'{OUT}/RGRules.lean', 'w').write(RULES)

u1 = derive('Orb3', 'Orb3', ['twist', 'yxxx', 'xzzz'], ['xyyy', 'zyyy', 'yzzz', 'lapF', 'lapB'], 9,
            'The core lines (the carry at each place, the pulls, the meet, the glue, the nest) with the twist both ways at the '
            '`T` cube (`twist`, `yxxx`) and the twist at the `B` cube '
            '(`xzzz`): the other three exchanges and both laps, each a theorem over the lines it names (no axiom).')
u5 = derive('TriB', 'TriB', ['twist', 'yxxx', 'zyyy'], ['xyyy', 'xzzz', 'yzzz'], 9,
            'The core lines with the twist both ways at the `T` cube and `zyyy` (`[B F [F F w]] ~ [F F [F T w]]`): the other '
            'three exchanges, each a theorem over the lines it names (no axiom). A non-cyclic triple of the second kind.')
u6 = derive('TriC', 'TriC', ['twist', 'zyyy', 'xzzz'], ['yxxx', 'xyyy', 'yzzz'], 9,
            'The core lines with one exchange at each cube, `twist`, `zyyy`, `xzzz` (not a cyclic triple): the other three '
            'exchanges, each a theorem over the lines it names (no axiom). A non-cyclic triple of the third kind.')

# the readings of the 830 at the frame (x, y, z) = (T, F, B)
RC = 'meet glue pullF'
mods = ['Q6', 'Q6Braid', 'Q6Colour', 'Q6Scale', 'Q6Levels5', 'Q6Cubes', 'Q6Frame5', 'Q6Rows', 'Q6Hub', 'Q6Meet9',
        'Q6Merge', 'Q6Quot', 'Q6Tower', 'Q6Turns']
rows = [l.rstrip('\n').split('|') for l in open(SCAN)]
LET = {'x': 'T', 'y': 'F', 'z': 'B'}
def readings(fname, ns, extra, laws, doc, imports):
    DER = {'tie_refl': f'(RG.Rules.refl (T := T) {RC})', 'tie_meet': f'(RG.Rules.one_meet (T := T) {RC})',
           'tie_cong': f'(RG.Rules.cong (T := T) c1 c2 c3 {RC})'}
    DER.update(extra)
    for l, w in LET.items():
        DER[f'tie_pbF_{l}'] = f'(pullF {w} {w} _ _)'
        DER[f'tie_pbB_{l}'] = f'(pullB {w} {w} _ _)'
        DER[f'tie_N12_{l}'] = f'(fun a b d e => nest a b {w} d e)'
        DER[f'tie_N23_{l}'] = f'(fun a b d e => RG.Rules.mid (T := T) {RC} nest a b {w} d e)'
    out = ['module', '', 'prelude'] + [f'public import {m}' for m in imports + mods] + [
        '', '/-! ' + doc + ' Each kernel theorem whose rules all derive is read by a `def` over the variables its',
        'body uses. -/', '', 'set_option linter.defProp false', '', '@[expose] public noncomputable section', '',
        'namespace Tristar3', 'namespace RG', f'namespace {ns}', '', 'section TriStar', '-- signature',
        'variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)',
        '-- pf: carry at each place', 'variable ' + '\n  '.join(LAWTYPE[l] for l in ('c1', 'c2', 'c3')),
        '-- pb: pull at each end', 'variable ' + '\n  '.join(LAWTYPE[l] for l in ('pullF', 'pullB')),
        '-- centre', 'variable ' + '\n  '.join(LAWTYPE[l] for l in ('meet', 'glue', 'nest')),
        '-- twist', 'variable ' + '\n  '.join(LAWTYPE[l] for l in ['twist'] + laws), '']
    n = 0
    for mod, name, bs in rows:
        bl = [b.split(':')[0] for b in bs.split()]
        if not all(b in DER for b in bl if b.startswith('tie_')): continue
        args = []
        for b in bl:
            if b == 'Word': args.append('Word')
            elif b == 'tri': args.append('tri')
            elif b in LET: args.append(LET[b])
            elif b == 'R': args.append('K')
            elif b in DER: args.append(DER[b])
            else: break
        out.append(f'def {name.split(".")[-1]} := @{name} ' + ' '.join(args))
        n += 1
    out += ['', 'end TriStar', f'end {ns}', 'end RG', 'end Tristar3', '']
    open(f'{OUT}/{fname}.lean', 'w').write('\n'.join(out))
    return n
# the twist as all six exchanges: every non-cyclic triple gives the other three, read off the
# three kinds (Orb3, TriB, TriC) by relabelling the letters; no basis is written
EXL = {'twist': 'BTF', 'yxxx': 'FTB', 'xyyy': 'TFB', 'zyyy': 'BFT', 'xzzz': 'TBF', 'yzzz': 'FBT'}
BASE6 = {'c1': '(Base6.c1_of carry pullF pullB meet nest)', 'c3': '(Base6.c3_of carry pullF pullB meet nest)',
         'glue': '(Base6.glue_of carry pullF pullB meet nest)', 'c2': 'carry'}
def extype(e): p, q, r = e; return f'∀ w : Word, K (tri {p} {q} (tri {q} {q} w)) (tri {q} {q} (tri {q} {r} w))'
# the prelude's exchange: one closed tie at its pivot q;
# its form at every word is Base6.exch_of, a theorem of the tie and the five letter-free lines
def tietype(e): p, q, r = e; return f'K (tri {p} {q} (tri {q} {q} {q})) (tri {q} {q} (tri {q} {r} {q}))'
def exopen(e): return f'(Base6.exch_of carry pullF pullB meet nest e{e})'
BASEB = ('(carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) '
         '(pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) '
         '(pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) '
         '(meet : ∀ a b c : Word, K a c → K b c → K a b) '
         '(nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))')
def any3():
    reps = [('Orb3', ['twist', 'yxxx', 'xzzz'], u1), ('TriB', ['twist', 'yxxx', 'zyyy'], u5),
            ('TriC', ['twist', 'zyyy', 'xzzz'], u6)]
    out = ['module', '', 'prelude', 'public import Base6', 'public import Orb3', 'public import TriB', 'public import TriC', '',
           '/-! The twist as the six closed ties `[p q [q q q]] ~ [q q [q r q]]` (front `p`, cube `q`, back `r`; `eBTF` is',
           'the twist), the lines of the prelude: every non-cyclic triple gives the other three. One theorem for each of the 18',
           'non-cyclic triples and each tie it gives, each read off `Orb3`, `TriB` or `TriC` with the letters relabelled, the',
           'three ties passed as the exchanges at every word (`Base6.exch_of`) and the exchange given read at its pivot; `c1`,',
           '`c3`, `glue` are the',
           'derivations of `Base6`. No triple is singled out. The two cyclic triples give no other exchange, a fact of a model, not proved here. -/', '', '@[expose] public section', '',
           'namespace Tristar3', 'namespace RG', 'namespace Any3', '']
    seen = set(); n = 0
    for perm in itertools.permutations('FBT'):
        sg = dict(zip('FBT', perm)); ap = lambda e: ''.join(sg[c] for c in e)
        for rep_, laws, uses in reps:
            tri3 = sorted(ap(EXL[l]) for l in laws)
            assert tuple(tri3) not in seen; seen.add(tuple(tri3))
            for g in ['yxxx', 'xyyy', 'zyyy', 'xzzz', 'yzzz']:
                if g in laws: continue
                tgt = ap(EXL[g])
                args = ' '.join(f'({c} := {sg[c]})' for c in 'FBT')
                for l in uses[g]:
                    if l in EXL: args += f' ({l} := {exopen(ap(EXL[l]))})'
                    elif l in BASE6: args += f' ({l} := {BASE6[l]})'
                    else: args += f' ({l} := {l})'
                hyps = ' '.join(f'(e{e} : {tietype(e)})' for e in tri3)
                out.append(f'/-- `{" ".join(tri3)}` give `{tgt}` -/\ntheorem of_{"_".join(tri3)}_{tgt} {{Word : Type}} '
                           f'{{tri : Word → Word → Word → Word}} {{K : Word → Word → Prop}} {{F B T : Word}}\n    {BASEB}\n'
                           f'    {hyps} :\n    {tietype(tgt)} :=\n  {rep_}.{g} {args} {tgt[1]}\n')
                n += 1
    out += ['end Any3', 'end RG', 'end Tristar3', '']
    order = _rel.built('prelude')
    text = _rel.relabel('\n'.join(out), _rel.priors_of(*order[:order.index('prelude/Any3')]))[0]
    open(f'{OUT}/Any3.lean', 'w').write(text)
    return len(seen), n
nt, na = any3()
assert (nt, na) == (18, 54), (nt, na)

def transform(src, dst, ns_old, ns_new, varsblock, sub, imports, doc):
    t = open(f'{OUT}/{src}.lean').read()
    a, rest = t.split('-- pf: carry at each place\n', 1)
    _, defs = rest.split('\n\n', 1)
    out = []
    for line in defs.split('\n'):
        if line.startswith('def '):
            pre, r = line.split(' := @', 1)
            thm, _, args = r.partition(' ')
            args = re.sub(r'\b(' + '|'.join(sub) + r')\b', lambda m: sub[m.group(1)], args)
            line = f'{pre} := @{thm} {args}'
        out.append(line)
    a = re.sub(r'/-! .*?-/', '/-! ' + doc + ' -/', a, count=1, flags=re.S)
    t = a + varsblock + '\n' + '\n'.join(out)
    for im in imports: t = t.replace('public import RGRules\n', f'public import RGRules\npublic import {im}\n', 1)
    t = t.replace(f'namespace {ns_old}\n', f'namespace {ns_new}\n').replace(f'end {ns_old}\n', f'end {ns_new}\n')
    open(f'{OUT}/{dst}.lean', 'w').write(t)
    return sum(1 for l in out if l.startswith('def '))

SIXVARS = ('-- carrier: push inside, pull outside\nvariable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))\n'
           '  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)\n'
           '  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)\n'
           '-- exchanges: the twist at every cube, both ways, each one closed tie at the cube\'s letter (at every word: Base6.exch_of);\n'
           '-- every non-cyclic triple gives the rest (Any3)\nvariable ' +
           '\n  '.join(f'(e{e} : {tietype(e)})' for e in ['BTF', 'FTB', 'TFB', 'BFT', 'TBF', 'FBT']) + '\n'
           '-- centre (glue derived, Base6.glue_of)\nvariable (meet : ∀ a b c : Word, K a c → K b c → K a b)\n'
           '  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))\n')
exS = {f'tie_F_{k}': ('twist' if k == 'zxxx' else k) for k in ['zxxx', 'yxxx', 'xyyy', 'zyyy', 'xzzz', 'yzzz']}
readings('SixRaw', 'SixRaw', exS, ['yxxx', 'xyyy', 'zyyy', 'xzzz', 'yzzz'], 'raw', ['RGRules'])
subS = dict(BASE6); subS.update({k: exopen(v) for k, v in EXL.items()})
n5 = transform('SixRaw', 'SixRead', 'SixRaw', 'Six', SIXVARS, subS, ['Base6'],
               'The kernel\'s theorems read over the prelude\'s eleven lines: carry, pullF, pullB; the six '
               'exchanges, the twist; meet, nest. '
               '`c1`, `c3`, `glue` are the derivations of `Base6`. Each kernel theorem whose rules all derive is read by a '
               '`def` over the variables its body uses.')
os.remove(f'{OUT}/SixRaw.lean')

print(f'SIX:{n5} ANY3:{na}')
for nm, u in (('Orb3', u1), ('TriB', u5), ('TriC', u6)):
    print(nm, {g: ' '.join(l) for g, l in u.items()})
