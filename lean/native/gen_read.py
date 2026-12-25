#!/usr/bin/env python3
"""Writes the readings of the theorems of `native/` over the prelude's lines, as `prelude/SixRead.lean` reads the
kernel's theorems: `LinesLaws.lean` and one file `Lines<M>.lean` for each module `Native<M>` with a reading.

A theorem of `native/` takes the rules of the law it is stated at as hypotheses, each a binder named `tie_*` (the names
of the kernel's block of variables), and its own premises, under other names. The scan (`axioms/ScanForms.lean`, run
by `native/check.sh` on the built modules) gives each theorem's binders with their names and forms. Each rule (a
binder named `tie_*`) that is one of the forms below is passed as its derivation from the eleven lines (carry, pullF, pullB; the six exchanges, closed ties at their pivots; meet, nest), by the laws of
`prelude/Base6.lean` and `LinesLaws.lean`:

    a tie of a word with itself              Base6.refl
    s ~ a and s ~ c give a ~ c               LinesLaw.tie;  a ~ c and b ~ c give a ~ b: the line meet
    a ~ b gives b ~ a; a ~ b, b ~ c give a ~ c                 Base6.symm, Base6.trans
    the congruence at the three places       LinesLaw.cong
    [[a b c] d e] ~ [a [b c d] e]            the line nest, at any words
    [a [b c d] e] ~ [a b [c d e]]            Base6.n23;  [[a b c] d e] ~ [a b [c d e]]: Base6.glue_of
    the pull in front, behind, in the middle the lines pullF, pullB; LinesLaw.mid
    the pull in front or behind of a meet    LinesLaw.pmF, LinesLaw.pmB
    the carry at each place                  the line carry; Base6.c1_of, Base6.c3_of
    [p q [q q w]] ~ [q q [q r w]]            Base6.exch_of of the line e<pqr>, at three distinct letters

The theorem's own premises are never discharged, whatever their form (a premise that is a nesting or a pull-back at a
word is a premise, not a rule): each is kept as a premise of the reading.

An exchange is a line only at three distinct letters, so the word variables an exchange rule names are read at
the letters: at every assignment of `T`, `F`, `B` to them under which each such rule names three distinct
letters, one assignment for each class up to relabelling the letters (the first variable in the order of the binders
`T`, the next with another letter `F`, then `B`; for the frame `(x, y, z)` this is `T`, `F`, `B`, the frame of
`SixRead`). Since `T`, `F`, `B` are variables of the readings and the six lines are closed under relabelling the
letters, every other member of a class is an instance of its reading. Every other word variable stays a variable. A
theorem is read when each hypothesis left over (a premise, or a rule of no form above) is a tie (no quantifier, no
implication): its reading is a `def` over the lines its body uses, a derivation from the lines at word variables (a
CHAIN) when no hypothesis is left, a derived rule whose premises are ties otherwise. A theorem with a hypothesis left
over that is no tie (a rule of another law: the twin, the braid law; a quantified premise, such as a nesting or a
pull-back at every word) is not read.

    python3 -I gen_read.py SCAN           write the files
    python3 -I gen_read.py SCAN --check   compare the files with what would be written
"""
import itertools, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LETTERS = 'TFB'
# the section variables of the readings: the signature and the eleven lines (Prelude.lean)
SEC = {'Word', 'tri', 'F', 'B', 'T', 'K', 'carry', 'pullF', 'pullB', 'eBTF', 'eFTB', 'eTFB', 'eBFT', 'eTBF', 'eFBT',
       'meet', 'nest'}
L5 = 'carry pullF pullB meet nest'
MNP = 'meet nest pullF'

LAWS = '''module

prelude
public import Base6

/-! The laws that the readings of `native/` over the prelude's lines (the files `Lines*.lean`, written by `gen_read.py`)
pass beside those of `Base6`: the tie of two words tied to a third (`tie`), the congruence at the three places
(`cong`), the pull in the middle place (`mid`), and the pull in front or behind of two ties to one word (`pmF`, `pmB`).
Each a theorem over the letter-free lines it names, with no axiom. -/

@[expose] public section

namespace Tristar3
namespace LinesLaw

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- `s ~ a` and `s ~ c` give `a ~ c` -/
theorem tie (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {s a c : Word} (h1 : K s a) (h2 : K s c) : K a c :=
  Base6.trans meet nest pullF (Base6.symm meet nest pullF h1) h2
/-- the congruence at the three places: the carry at the first, the middle and the third place -/
theorem cong (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') : K (tri u c v) (tri u' c' v') :=
  Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest u u' c v h1)
    (Base6.trans meet nest pullF (carry c c' u' v h2) (Base6.c3_of carry pullF pullB meet nest v v' u' c' h3))
/-- the pull in the middle place: `[a [a u c] a]` by the carry, nested to `[[a a u] c a]`, pulled behind along `c a`
and in front along `a a` -/
theorem mid (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a c u v : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c a _ _ (Base6.trans meet nest pullF (nest a a u c a)
    (Base6.trans meet nest pullF (carry _ _ a a h) (Base6.symm meet nest pullF (nest a a v c a)))))
/-- the pull in front of two ties to one word -/
theorem pmF (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (a b : Word) {s u v : Word}
    (h1 : K s (tri a b u)) (h2 : K s (tri a b v)) : K u v :=
  pullF a b u v (tie meet nest pullF h1 h2)
/-- the pull behind of two ties to one word -/
theorem pmB (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (a b : Word) {s u v : Word}
    (h1 : K s (tri u a b)) (h2 : K s (tri v a b)) : K u v :=
  pullB a b u v (tie meet nest pullF h1 h2)

end LinesLaw
end Tristar3
'''

VARS = '''section Lines
-- signature
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
-- carrier: push inside, pull outside
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
-- exchanges: the twist at every cube, both ways, each one closed tie at the cube's letter (at every word: Base6.exch_of)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
-- centre
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
'''

# ---------------------------------------------------------------- the scan
def sexp(s):
    toks = re.findall(r'\(|\)|[^\s()]+', s); pos = 0
    def p():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t != '(': return t
        out = []
        while toks[pos] != ')': out.append(p())
        pos += 1
        return tuple(out)
    r = p(); assert pos == len(toks), s
    return r

def read_scan(path):
    rows = []
    for line in open(path, encoding='utf-8').read().split('\n'):
        if not line: continue
        p = line.split('\t')
        assert p[0] == 'ROW' and p[-1].startswith('=>'), line[:80]
        bs = []
        for b in p[3:-1]:
            n, k, f = b.split('|', 2); bs.append((n, k, sexp(f)))
        # the act and the relation by their forms, named `tri` and `R` in every form
        ren = {n: ('tri' if f == ACT else 'R') for n, k, f in bs if f in (ACT, REL)}
        assert sorted(ren.values()) in (['R'], ['R', 'tri']), line[:80]
        def rn(f): return tuple(rn(g) for g in f) if isinstance(f, tuple) else ren.get(f, f)
        rows.append((p[1], p[2], [(ren.get(n, n), k, rn(f)) for n, k, f in bs], rn(sexp(p[-1][2:]))))
    return rows

WORD = 'Word#0'
ACT = ('→', WORD, ('→', WORD, ('→', WORD, WORD)))
REL = ('→', WORD, ('→', WORD, 'Sort'))

def peel(f):
    seq = []
    while isinstance(f, tuple) and f[0] in ('∀', '→'):
        if f[0] == '∀': seq.append(('A', f[1], f[2])); f = f[4]
        else: seq.append(('H', f[1])); f = f[2]
    return seq, f

def is_tie(f): return isinstance(f, tuple) and len(f) == 3 and f[0] == 'R'
def tr(t): return t[1:] if isinstance(t, tuple) and len(t) == 4 and t[0] == 'tri' else None

def classify(f):
    """the law that derives a hypothesis of form f, with its words, or None"""
    seq, end = peel(f)
    if not is_tie(end): return None
    kinds = [s[0] for s in seq]
    if 'H' in kinds and 'A' in kinds[kinds.index('H'):]: return None
    H = [s[1] for s in seq if s[0] == 'H']
    if not all(is_tie(h) for h in H): return None
    H = [(h[1], h[2]) for h in H]
    _, x, y = end
    tx, ty = tr(x), tr(y)
    if not H:
        if x == y: return ('refl', (x,))
        if not (tx and ty): return None
        if tr(tx[0]) and tr(ty[1]):
            a, b, c = tr(tx[0])
            if ty[0] == a and tr(ty[1]) == (b, c, tx[1]) and ty[2] == tx[2]: return ('nest', (a, b, c, tx[1], tx[2]))
        if tr(tx[1]) and tr(ty[2]):
            b, c, d = tr(tx[1])
            if ty[0] == tx[0] and ty[1] == b and tr(ty[2]) == (c, d, tx[2]): return ('n23', (tx[0], b, c, d, tx[2]))
        if tr(tx[0]) and tr(ty[2]):
            a, b, c = tr(tx[0])
            if ty[0] == a and ty[1] == b and tr(ty[2]) == (c, tx[1], tx[2]): return ('glue', (a, b, c, tx[1], tx[2]))
        if tr(tx[2]) and tr(ty[2]):
            p, q = tx[0], tx[1]; i = tr(tx[2]); o = tr(ty[2])
            if i[0] == q and i[1] == q and ty[0] == q and ty[1] == q and o[0] == q and o[2] == i[2]:
                return ('exch', (p, q, o[1], i[2]))
        return None
    if len(H) == 1:
        (a, b), = H
        ta, tb = tr(a), tr(b)
        if ta and tb:
            if ta[:2] == tb[:2] and (ta[2], tb[2]) == (x, y): return ('pullF', (ta[0], ta[1], x, y))
            if ta[1:] == tb[1:] and (ta[0], tb[0]) == (x, y): return ('pullB', (ta[1], ta[2], x, y))
            if ta[0] == tb[0] and ta[2] == tb[2] and (ta[1], tb[1]) == (x, y): return ('mid', (ta[0], ta[2], x, y))
        if tx and ty:
            if (tx[0], ty[0]) == (a, b) and tx[1:] == ty[1:]: return ('c1', (a, b, tx[1], tx[2]))
            if (tx[1], ty[1]) == (a, b) and tx[0] == ty[0] and tx[2] == ty[2]: return ('carry', (a, b, tx[0], tx[2]))
            if (tx[2], ty[2]) == (a, b) and tx[:2] == ty[:2]: return ('c3', (a, b, tx[0], tx[1]))
        if (a, b) == (y, x): return ('symm', (a, b))
        return None
    if len(H) == 2:
        (s1, a), (s2, c) = H
        if s1 == s2 and (a, c) == (x, y): return ('tie', (s1, a, c))
        if a == c and (s1, s2) == (x, y): return ('meet', (s1, s2, a))
        if a == s2 and (s1, c) == (x, y): return ('trans', (s1, a, c))
        if s1 == s2:
            ta, tc = tr(a), tr(c)
            if ta and tc and ta[:2] == tc[:2] and (ta[2], tc[2]) == (x, y): return ('pmF', (ta[0], ta[1], s1, x, y))
            if ta and tc and ta[1:] == tc[1:] and (ta[0], tc[0]) == (x, y): return ('pmB', (ta[1], ta[2], s1, x, y))
        return None
    if len(H) == 3:
        (u, u2), (c, c2), (v, v2) = H
        if tx and ty and tx == (u, c, v) and ty == (u2, c2, v2): return ('cong', (u, u2, c, c2, v, v2))
    return None

# ---------------------------------------------------------------- the readings
def lean_name(n):
    """a binder's name, `name#i`, as Lean writes it; a name bound in a form, `name%d`, is renamed by the caller"""
    return n.split('#')[0]

def term(t, val):
    if isinstance(t, tuple):
        assert t[0] == 'tri', t
        return '(tri ' + ' '.join(term(s, val) for s in t[1:]) + ')'
    return val[t]

def derivation(f, law, val):
    """the term of a hypothesis of form f derived by law (law, words); val maps every name to its Lean term"""
    name, ws = law
    seq, end = peel(f)
    loc = dict(val); binders = []; hs = []
    for i, s in enumerate(seq):
        if s[0] == 'A':
            v = f'w_{i}'; loc[s[2]] = v; binders.append('{' + v + '}' if s[1] == 'i' else v)
        else:
            v = f'h_{i}'; hs.append(v); binders.append(v)
    W = [term(w, loc) for w in ws]
    allimp = all(s[1] == 'i' for s in seq if s[0] == 'A')
    nA = sum(1 for s in seq if s[0] == 'A')
    # a partial application where the law's own binders give the form
    if name == 'refl' and [s[:2] for s in seq] == [('A', 'e')] and end[1] == seq[0][2]:
        return f'(Base6.refl {MNP})'
    if name == 'tie' and allimp and nA == 3 and len(hs) == 2:
        return f'(LinesLaw.tie {MNP})'
    if name == 'cong' and allimp and nA == 6 and len(hs) == 3:
        return f'(LinesLaw.cong {L5})'
    if name in ('pullF', 'pullB') and allimp and nA == 2 and len(hs) == 1:
        return f'({name} {W[0]} {W[1]} _ _)'
    if name == 'exch' and [s[:2] for s in seq] == [('A', 'e')] and ws[3] == seq[0][2]:
        return f'(Base6.exch_of {L5} e{W[0]}{W[1]}{W[2]})'
    body = {
        'refl': lambda: f'Base6.refl {MNP} {W[0]}',
        'nest': lambda: 'nest ' + ' '.join(W),
        'n23': lambda: f'Base6.n23 {L5} ' + ' '.join(W),
        'glue': lambda: f'Base6.glue_of {L5} ' + ' '.join(W),
        'exch': lambda: f'Base6.exch_of {L5} e{W[0]}{W[1]}{W[2]} {W[3]}',
        'pullF': lambda: f'pullF {" ".join(W)} {hs[0]}',
        'pullB': lambda: f'pullB {" ".join(W)} {hs[0]}',
        'mid': lambda: f'LinesLaw.mid {L5} {" ".join(W)} {hs[0]}',
        'c1': lambda: f'Base6.c1_of {L5} {" ".join(W)} {hs[0]}',
        'carry': lambda: f'carry {" ".join(W)} {hs[0]}',
        'c3': lambda: f'Base6.c3_of {L5} {" ".join(W)} {hs[0]}',
        'symm': lambda: f'Base6.symm {MNP} {hs[0]}',
        'tie': lambda: f'LinesLaw.tie {MNP} {hs[0]} {hs[1]}',
        'meet': lambda: f'meet {" ".join(W)} {hs[0]} {hs[1]}',
        'trans': lambda: f'Base6.trans {MNP} {hs[0]} {hs[1]}',
        'pmF': lambda: f'LinesLaw.pmF {MNP} {W[0]} {W[1]} {hs[0]} {hs[1]}',
        'pmB': lambda: f'LinesLaw.pmB {MNP} pullB {W[0]} {W[1]} {hs[0]} {hs[1]}',
        'cong': lambda: f'LinesLaw.cong {L5} {hs[0]} {hs[1]} {hs[2]}',
    }[name]()
    return f'(fun {" ".join(binders)} => {body})' if binders else f'({body})'

def classes(V, ex):
    """the assignments of the letters to the variables V under which every exchange names three distinct letters, one
    for each class up to relabelling: the first variable `T`, the next with another letter `F`, then `B`"""
    out = set()
    for vals in itertools.product(range(3), repeat=len(V)):
        a = dict(zip(V, vals))
        if not all(len({a[e[0]], a[e[1]], a[e[2]]}) == 3 for e in ex): continue
        ren = {}
        for v in V: ren.setdefault(a[v], len(ren))
        out.add(tuple(LETTERS[ren[a[v]]] for v in V))
    return sorted(out, key=lambda c: [LETTERS.index(l) for l in c])

def readings(rows):
    """for each module, its readings; and the counts"""
    by = {}; stats = {'chain': 0, 'rule': 0, 'unread': 0, 'trivial': 0, 'merged': 0}
    for mod, name, bs, end in rows:
        laws = {}; left = []
        for nm, k, f in bs:
            if f in ('Sort', WORD, ACT, REL): continue
            c = classify(f) if lean_name(nm).startswith('tie_') else None   # a rule of the law, never a premise
            if c: laws[nm] = c
            else: left.append((nm, f))
        if any(not is_tie(f) for _, f in left): stats['unread'] += 1; continue
        ex = [c[1][:3] for c in laws.values() if c[0] == 'exch']
        if any(not all(isinstance(w, str) and '#' in w for w in e) or len(set(e)) < 3 for e in ex):
            stats['unread'] += 1; continue
        order = [nm for nm, _, _ in bs]
        V = sorted({w for e in ex for w in e}, key=order.index)
        cls = classes(V, ex) if V else [()]
        if not cls: stats['unread'] += 1; continue
        for c in cls:
            asg = dict(zip(V, c))
            val = {}; binders = []; args = []; used = set(); nleft = 0
            for nm, k, f in bs:
                ln = lean_name(nm)
                if ln in used: ln = f'{ln}_{nm.split("#")[1]}'
                used.add(ln)
                if f == 'Sort': args.append('Word'); val[nm] = 'Word'; continue
                if f == ACT: args.append('tri'); val[nm] = 'tri'; continue
                if f == REL: args.append('K'); val[nm] = 'K'; continue
                if f == WORD and nm in asg: args.append(asg[nm]); val[nm] = asg[nm]; continue
                assert ln not in SEC and not re.fullmatch(r'[wh]_\d+', ln), (name, ln)
                if f == WORD:
                    val[nm] = ln; args.append(ln)
                    binders.append(('{' + ln + ' : Word}') if k == 'i' else f'({ln} : Word)')
                elif nm in laws:
                    args.append(derivation(f, laws[nm], val))
                else:
                    assert k == 'e', (name, nm)
                    val[nm] = ln; args.append(ln); binders.append(ln); nleft += 1
            if term(end[1], val) == term(end[2], val): stats['trivial'] += 1; continue
            dn = name.split('.', 1)[1] + ('_' + ''.join(c) if len(cls) > 1 else '')
            lam = f'fun {" ".join(binders)} => ' if binders else ''
            by.setdefault(mod, []).append(f'def {dn} := {lam}@{name} {" ".join(args)}')
            stats['rule' if nleft else 'chain'] += 1
            if len(set(c)) < len(c): stats['merged'] += 1
    return by, stats

def files(rows):
    by, stats = readings(rows)
    out = {'LinesLaws.lean': LAWS}
    for mod, defs in by.items():
        assert mod.startswith('Native')
        fn = 'Lines' + mod[len('Native'):]
        out[fn + '.lean'] = '\n'.join([
            'module', '', 'prelude', 'public import LinesLaws', f'public import {mod}', '',
            *([f'/-! "Shell" here as in `{mod}`. -/', ''] if 'Shell' in mod else []),
            f'/-! The theorems of `{mod}` read over the prelude\'s eleven lines, written by `gen_read.py`:',
            'each rule of the law the theorem is stated at passed as its derivation from the lines (`Base6`, `LinesLaw`), the',
            'word variables an exchange names read at the letters, and the theorem\'s own premises kept as premises. Each reading',
            'is a `def` over the lines its body uses. -/', '',
            'set_option linter.defProp false', 'set_option linter.unusedVariables false', '', '@[expose] public noncomputable section', '', 'namespace Tristar3',
            'namespace Lines', '', VARS] + defs + ['', 'end Lines', 'end Lines', 'end Tristar3', ''])
    names = [f'Tristar3.LinesLaw.{t}' for t in re.findall(r'^theorem (\w+)', LAWS, flags=re.M)]
    for mod, defs in by.items():
        names += ['Tristar3.Lines.' + d.split()[1] for d in defs]
    out['AxiomsLines.lean'] = '\n'.join(['module', ''] + [f'import all {f[:-5]}' for f in sorted(out) if f != 'AxiomsLines.lean']
                                        + [f'#print axioms {n}' for n in names] + [''])
    return out, stats

def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    rows = read_scan(args[0])
    out, stats = files(rows)
    check = '--check' in sys.argv
    bad = 0
    have = {f for f in os.listdir(HERE) if f.startswith('Lines') and f.endswith('.lean')} | {'AxiomsLines.lean'}
    for fn, text in sorted(out.items()):
        path = os.path.join(HERE, fn)
        if check:
            if not os.path.exists(path) or open(path, encoding='utf-8').read() != text:
                print('FAIL gen_read.py:', fn, 'is not what gen_read.py writes'); bad = 1
        else:
            open(path, 'w', encoding='utf-8').write(text)
    for fn in sorted(f for f in have - set(out) if os.path.exists(os.path.join(HERE, f))):
        if check: print('FAIL gen_read.py:', fn, 'is no file gen_read.py writes'); bad = 1
        else: os.remove(os.path.join(HERE, fn))
    print(f"readings: {stats['chain'] + stats['rule']} ({stats['chain']} with no premise left, {stats['rule']} with ties "
          f"for premises; {stats['merged']} with two variables at one letter), files {len(out) - 2}; theorems not read: "
          f"{stats['unread']}; readings left out, a word tied to itself: {stats['trivial']}")
    sys.exit(bad)

if __name__ == '__main__':
    main()
