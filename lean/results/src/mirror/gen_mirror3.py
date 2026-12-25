"""Mirror cancellation at every pair of words of three letters, as compiled chains.

Mirror cancellation is the pull at the frame of the fifth powers: K s5(u) s5(v) gives K u v, with s5 the word read
with every letter raised to the fifth power. Two routes, both pair by pair, no map on words and no recursor:

* At the pairs with a collapse form (a chain from K u v to K T F over the eleven lines, written by chain.py from
  the closure to seven letters). The collapse chain names no letter but in the six exchanges, and its frame is the
  section variables F B T, so read at the fifth powers (T^5, F^5, B^5) it is one application, from K s5(u) s5(v) to K T^5 F^5, with the six exchanges there the chains
  `fifth_e*` of prelude/ENative.lean. Then T^5 ~ F^5 gives T ~ F (`five_TF`), T ~ F gives B ~ T (`BT_of_TF`), and
  the letters tied give u ~ v (`tie3`).
* The reversal, at the pairs with none and at the pairs whose two words read backwards are the same two words.
  K s5(u) s5(v) gives K rev(u) rev(v) through rev(w) s5(w) T ~ T^19, a chain at each written w (the reduction of mirror cancellation to reading backwards). Where {rev(u), rev(v)} = {u, v}
  that is the pair. Otherwise a closure (chain_to.py) finds a chain from the reversed pair to the pair, and that chain
  is written out.

usage: gen_mirror3.py OUT    writes OUT/P_<u>_<v>.lean (collapse chains, chain.py), OUT/Q_<u>_<v>.lean (chains from
                             the reversed pair, chain_to.py), OUT/Mirror3Ties.lean (closed ties, ../common/native.py),
                             OUT/Mirror3.lean (the mirror theorems) and OUT/pairs.tsv; prints a summary.
"""
import itertools, os, re, subprocess, sys

out = sys.argv[1]
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
sys.path.insert(0, HERE)
import native  # noqa: E402
import chain_to  # noqa: E402
from closed import close_exchanges  # noqa: E402
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402

LET = 'TFB'
words = [''.join(w) for w in itertools.product(LET, repeat=3)]
pairs = list(itertools.combinations(words, 2))
assert len(pairs) == 351
rev = lambda w: w[::-1]


def hc(w):
    """the heap reading: the alternating sum of the letters, T, F, B = 0, 1, 2"""
    return sum((1 if i % 2 == 0 else -1) * LET.index(c) for i, c in enumerate(w)) % 3


def tree(w):
    """the canonical tree [x1 x2 [x3 x4 [...]]] of chain.py, at the letters"""
    if len(w) == 1: return w
    if len(w) == 3: return '(tri %s %s %s)' % tuple(w)
    return '(tri %s %s %s)' % (w[0], w[1], tree(w[2:]))


FIVE = {a: '(tri %s %s (tri %s %s %s))' % ((a,) * 5) for a in LET}


def tree5(w):
    """the same tree with every letter read as its fifth power [a a [a a a]]"""
    if len(w) == 3: return '(tri %s %s %s)' % tuple(FIVE[c] for c in w)
    return '(tri %s %s %s)' % (FIVE[w[0]], FIVE[w[1]], tree5(w[2:]))


def br(w, five=False):
    """the same trees written for native.py"""
    leaf = (lambda c: '[%s %s [%s %s %s]]' % ((c,) * 5)) if five else (lambda c: c)
    if len(w) == 3: return '[%s %s %s]' % tuple(leaf(c) for c in w)
    return '[%s %s %s]' % (leaf(w[0]), leaf(w[1]), br(w[2:], five))


LN = 'carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest'
N = lambda s: 'ThmEN.%s %s' % (s, LN)   # a lemma of ENative, the eleven lines passed
os.makedirs(out, exist_ok=True)

# 1. the collapse chains, over the eleven lines, where the closure to seven letters finds one
selfrev = [(u, v) for u, v in pairs if {rev(u), rev(v)} == {u, v}]
collapse, shell, nocol = [], [], []
for u, v in pairs:
    if hc(u) == hc(v):
        shell.append((u, v)); continue
    name = 'P_%s_%s' % (u, v)
    path = os.path.join(out, name + '.lean')
    lmax = 7
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'chain.py'), str(lmax), u, v, path, name],
                       capture_output=True, text=True)
    if 'written to' not in r.stdout:
        if (u, v) not in selfrev: sys.exit('no collapse chain for %s ~ %s' % (u, v))
        nocol.append((u, v)); continue
    m = re.search(r'(\d+) of them in the chain', r.stdout)
    collapse.append((u, v, name, lmax, int(m.group(1))))

# 2. the pairs read backwards: alone where they are the pair, else with a chain from the reversed pair
revp = []
for u, v in shell:
    if (u, v) in selfrev: continue
    name = 'Q_%s_%s' % (u, v)
    lmax = 7
    Pq = chain_to.ProvedT(lmax, (rev(u), rev(v)), (u, v))
    if not Pq.done: sys.exit('no chain from %s ~ %s to %s ~ %s' % (rev(u), rev(v), u, v))
    steps = chain_to.emit_to(Pq, name, (rev(u), rev(v)), (u, v), os.path.join(out, name + '.lean'))
    revp.append((u, v, name, lmax, steps))

# 3. the closed ties, written by native.py
g = native.Gen()
P = native.parse
assert g.tie('t7', P('[T [T T [T T T]] T]'), P('[F [F F [F F F]] T]')) is not None
comb19 = 'T'
for _ in range(9): comb19 = '[T T %s]' % comb19
revwords = sorted({x for p in selfrev for x in p} | {x for c in revp for x in c[:2]})
for w in revwords:
    assert g.tie('r_%s' % w, P('[%s %s T]' % (br(rev(w)), br(w, True))), P(comb19)) is not None, w
txt = g.text().replace(native.DOC, '/-! The closed ties of the mirror at length three, over the eleven lines (generated by\n'
    '`results/src/mirror/gen_mirror3.py`): `t7`, `T T^5 T ~ F F^5 T`, and `r_<w>`, `rev(w) s5(w) T ~ T^19`, at the words `w`\n'
    'the mirror theorems read backwards. No axiom. -/')
txt = txt.replace('namespace Chains', 'namespace Mirror3Ties').replace('end Chains', 'end Mirror3Ties')
open(os.path.join(out, 'Mirror3Ties.lean'), 'w', encoding='utf-8').write(relabel(close_exchanges(txt), priors_of(*EARLIER))[0])

# 4. the mirror theorems
selfrev_shell = [p for p in selfrev if p in shell]
selfrev_col = [p for p in selfrev if p not in shell]
VARS = '''variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)))
  (eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)))
  (eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)))
  (eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)))
  (eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)))
  (eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
'''
H = '''module

prelude
public import Base6
public import Interp
public import ENative
public import Mirror3Ties
%s

/-! Mirror cancellation at every pair of words of three letters (%d pairs), each a chain (generated by
`results/src/mirror/gen_mirror3.py`); the lines are section variables.

Section `Lines`, the eleven lines:
* `m_<u>_<v>` at the %d pairs with a collapse chain: that chain (`P_<u>_<v>.collapse`, written by
  `results/src/mirror/chain.py`) applied at the frame of the fifth powers, its six lines there the chains
  `fifth_e*` of `ENative` at the fifth power of each pivot; then `five_TF`, `BT_of_TF` and the letters carried into the two words (`tie3`).
* `rev_<u>_<v>` at the %d pairs whose two words read backwards are the same two words: `K s5(u) s5(v)` gives
  `K rev(u) rev(v)` through `rev(w) s5(w) T ~ T^19` (`Mirror3Ties.r_<w>`), and that is `K u v` or `K v u`.
* `m_<u>_<v>` at the %d other pairs with no collapse form: the same step (`rv_<u>_<v>`), then the chain
  `Q_<u>_<v>.pair` from the pair read backwards to the pair.

No axiom, no `Init`, no inductive type, no recursor. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace Mirror3

section Lines
%sinclude %s

/-- the letters from their fifth powers: `T T^5 T ~ F F^5 T` (seven letters each, a lap and `T`), so the premise
carried into `[T _ T]` and the pull behind give `T ~ F` -/
theorem five_TF (h : K %s %s) : K T F :=
  pullB %s T T F (%s (%s (carry _ _ T T h)) (Mirror3Ties.t7 %s))

/-- two letters tied tie the third: the exchange `B T [T T T] ~ T T [T F T]` and `F ~ T` give `B T [T T T] ~ T T [T T T]` -/
theorem BT_of_TF (h : K T F) : K B T :=
  pullB T (tri T T T) B T (%s (eBTF T) (%s T T (carry F T T T (%s h))))

/-- a word of three letters carried letter by letter -/
theorem tie3 {a1 a2 a3 b1 b2 b3 : Word} (h1 : K a1 b1) (h2 : K a2 b2) (h3 : K a3 b3) :
    K (tri a1 a2 a3) (tri b1 b2 b3) :=
  %s (%s a2 a3 h1) (%s (carry _ _ b1 a3 h2) (%s b1 b2 h3))

''' % ('\n'.join('public import %s' % c[2] for c in collapse + revp), len(pairs), len(collapse), len(selfrev), len(revp),
       VARS, LN, FIVE['T'], FIVE['F'], FIVE['F'], N('trans'), N('symm'), LN,
       N('trans'), N('c3'), N('symm'), N('trans'), N('c1'), N('trans'), N('c3'))
body = [H]
FRAME = '(F := %s) (B := %s) (T := %s)' % (FIVE['F'], FIVE['B'], FIVE['T'])
# each line at the frame of the fifth powers, a closed tie there: the clause `fifth_e*` at the fifth power of its pivot
F5EX = ' '.join('(%s %s)' % (N('fifth_e' + e), FIVE[e[1]]) for e in ('BTF', 'FTB', 'TFB', 'BFT', 'TBF', 'FBT'))


def lt(a, b, hTF):
    """`K a b` for two letters, from `K T F`"""
    hBT = '(BT_of_TF %s %s)' % (LN, hTF)
    if a == b: return '(%s %s)' % (N('refl'), a)
    return {('T', 'F'): hTF, ('F', 'T'): '(%s %s)' % (N('symm'), hTF),
            ('B', 'T'): hBT, ('T', 'B'): '(%s %s)' % (N('symm'), hBT),
            ('F', 'B'): '(%s (%s %s) (%s %s))' % (N('trans'), N('symm'), hTF, N('symm'), hBT),
            ('B', 'F'): '(%s %s %s)' % (N('trans'), hBT, hTF)}[(a, b)]


def a1(u, v, name, steps):
    c, m = 'c_%s_%s' % (u, v), 'm_%s_%s' % (u, v)
    body.append('/-- `s5(%s) ~ s5(%s)` gives `T ~ F`: the collapse chain of the pair (%d ties) read at '
                'the fifth powers -/\ntheorem %s (h5 : K %s %s) : K T F :=\n  five_TF %s (%s.collapse %s carry pullF '
                'pullB %s meet nest h5)\n' % (u, v, steps, c, tree5(u), tree5(v), LN, name, FRAME, F5EX))
    h = '(%s %s h5)' % (c, LN)
    body.append('/-- mirror cancellation at `%s`, `%s` -/\ntheorem %s (h5 : K %s %s) : K %s %s :=\n  tie3 %s %s %s %s\n'
                % (u, v, m, tree5(u), tree5(v), tree(u), tree(v), LN, lt(u[0], v[0], h), lt(u[1], v[1], h),
                   lt(u[2], v[2], h)))
    return [c, m]


def core(u, v):
    """`K rev(u) rev(v)` from `h5 : K s5(u) s5(v)`: rev(u) s5(u) T ~ T^19 ~ rev(v) s5(v) T, the premise carried into
    [rev(u) _ T], and the pull behind"""
    return ('pullB %s T %s %s (meet _ _ _ (%s (%s (carry _ _ %s T h5)) (Mirror3Ties.r_%s %s)) (Mirror3Ties.r_%s %s))'
            % (tree5(v), tree(rev(u)), tree(rev(v)), N('trans'), N('symm'), tree(rev(u)), u, LN, v, LN))


names = ['five_TF', 'BT_of_TF', 'tie3']
for u, v, name, lmax, steps in collapse:
    names += a1(u, v, name, steps)
for u, v in selfrev:
    ru, rv = rev(u), rev(v)
    pf = core(u, v) if (ru, rv) == (u, v) else '%s (%s)' % (N('symm'), core(u, v))   # (rev u, rev v) = (v, u)
    body.append('/-- mirror cancellation at `%s`, `%s`, which read backwards are `%s`, `%s` -/\ntheorem rev_%s_%s '
                '(h5 : K %s %s) : K %s %s :=\n  %s\n' % (u, v, ru, rv, u, v, tree5(u), tree5(v), tree(u), tree(v), pf))
    names.append('rev_%s_%s' % (u, v))
for u, v, name, lmax, steps in revp:
    ru, rv = rev(u), rev(v)
    body.append('/-- `s5(%s) ~ s5(%s)` gives `%s ~ %s`, the pair read backwards -/\ntheorem rv_%s_%s (h5 : K %s %s) : '
                'K %s %s :=\n  %s\n' % (u, v, ru, rv, u, v, tree5(u), tree5(v), tree(ru), tree(rv), core(u, v)))
    body.append('/-- mirror cancellation at `%s`, `%s`: the pair read backwards, then its chain to the pair (%d ties) -/\n'
                'theorem m_%s_%s (h5 : K %s %s) : K %s %s :=\n  %s.pair %s (rv_%s_%s %s h5)\n'
                % (u, v, steps, u, v, tree5(u), tree5(v), tree(u), tree(v), name, LN, u, v, LN))
    names += ['rv_%s_%s' % (u, v), 'm_%s_%s' % (u, v)]
body.append('end Lines\nend Mirror3\nend Tristar3\n')
body += ['#print axioms Tristar3.Mirror3.%s' % n for n in names]
open(os.path.join(out, 'Mirror3.lean'), 'w', encoding='utf-8').write(close_exchanges('\n'.join(body) + '\n'))

# 5. the record
done = {}
for u, v, name, lmax, steps in collapse:
    done[(u, v)] = ['collapse form', 'fifth powers: eleven lines, closure to %d letters, %d ties' % (lmax, steps)]
for u, v in selfrev:
    done.setdefault((u, v), ['no collapse form'])
    done[(u, v)].append('reversal: the pair itself')
for u, v, name, lmax, steps in revp:
    done[(u, v)] = ['no collapse form', 'reversal, then the reversed pair: eleven lines, closure to %d letters, %d ties'
                    % (lmax, steps)]
with open(os.path.join(out, 'pairs.tsv'), 'w', encoding='utf-8') as f:
    for u, v in pairs:
        f.write('%s\t%s\t%s\n' % (u, v, '\t'.join(done[(u, v)])))
assert len(done) == 351
print('pairs of three letters: %d, each with a mirror theorem, over the eleven lines. Collapse form at seven letters: %d; '
      'none: %d (%d in the heap class, of which %d the pair read backwards and %d by a chain from it; %d the pair read '
      'backwards with none at seven letters).'
      % (len(pairs), len(collapse), len(shell) + len(nocol), len(shell), len(selfrev_shell), len(revp), len(nocol)))
