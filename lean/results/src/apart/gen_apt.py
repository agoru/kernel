# Writes AptChains.lean: the dual apartness # (written `Apt`) beside the eleven lines, as section
# variables, and # chains over them.  The ties the chains use are written by ../common/native.py, each a term over
# the eleven lines.  The # lines are the duals of the lines that have premises (pullF, pullB, carry, meet twice), the
# seed T # F, and the mixed line (a tie and its # give two letters tied).  The exchanges and nest have no premise, so
# no dual.  usage: gen_apt.py OUT.lean
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import native as N
from closed import close_exchanges
LN = N.LN
g = N.Gen()
P = N.parse
TIES = [
    ('kTB', '[T T [T T F]]', '[T B [T T T]]'),            # T # B: TTTTF ~ TBTTT
    ('kBF', '[T B [F F F]]', '[T F [F F T]]'),            # B # F: TBFFF ~ TFFFT
    ('kM1', '[T F [F F T]]', '[T [F F F] T]'),            # FFF # FTF: regrouping TFFFT
    ('kM2', '[T F [T F T]]', '[T [F T F] T]'),            # regrouping TFTFT
    ('kS7', '[T T [T T [T T F]]]', '[F F [F F [F F F]]]'),  # sigma_7: T^6 F ~ F^7 (the lap)
    ('kFT1', '[T B [B B T]]', '[T F [B B B]]'),           # F # T kept in orientation: TBBBT ~ TFBBB
    ('kFT2', '[T B [B B F]]', '[T T [B B B]]'),           # TBBBF ~ TTBBB
]

SEEDARGS = 'LN Apt aptTF aptF aptC aptM1'
def swap3(tag, name, x, y, z, seed):
    """x # y (the term seed) gives y # x, z the third letter: three rounds of push in front (aptF), one tie on the right
    (aptM1), pull of the middle (aptC).  At (x, y, z) = (T, F, B): TTT # BTT, TTFFF # FFBBB, F # T."""
    def r(t): return t.replace('x', x).replace('y', y).replace('z', z)
    ties = [('k%s1' % tag, r('[x [x x x] y]'), r('[x [z x x] x]')),
            ('k%s2' % tag, r('[x [x x [y y y]] [z x x]]'), r('[x [y y [z z z]] [x x x]]')),
            ('k%s3' % tag, r('[x y [y y [z z z]]]'), r('[x x [x x [y y y]]]'))]
    u1, v1 = r('(tri x x x)'), r('(tri z x x)')
    u2, v2 = r('(tri x x (tri y y y))'), r('(tri y y (tri z z z))')
    lean = r('''
/-- xxx # zxx: the pair pushed behind x xxx, the right side tied, pulled out of x _ x -/
theorem apt_%(t)s1 : Apt %(one_l)s %(one_r)s :=
  aptC %(one_l)s %(one_r)s x x (aptM1 _ _ _ (aptF x (tri x x x) x y %(seed)s) K%(t)s1)

/-- xxyyy # yyzzz: pushed behind x xxyyy, the right side tied, pulled out of x _ xxx -/
theorem apt_%(t)s2 : Apt %(two_l)s %(two_r)s :=
  aptC %(two_l)s %(two_r)s x (tri x x x)
    (aptM1 _ _ _ (aptF x %(two_l)s _ _ (apt_%(t)s1 %(a)s)) K%(t)s2)

/-- y # x: pushed behind x y, the right side tied, pulled out of x _ xxyyy -/
theorem apt_%(n)s : Apt y x :=
  aptC y x x %(two_l)s
    (aptM1 _ _ _ (aptF x y _ _ (apt_%(t)s2 %(a)s)) K%(t)s3)
''') % dict(t=tag, n=name, one_l=u1, one_r=v1, two_l=u2, two_r=v2, seed=seed, a=SEEDARGS)
    return ties, lean
APT3 = []
for tag, name, x, y, z, seed in [
        ('R', 'FT_right', 'T', 'F', 'B', 'aptTF'),
        ('Rb', 'BT_right', 'T', 'B', 'F', '(apt_TB_right %s)' % SEEDARGS),
        ('Rc', 'FB_right', 'B', 'F', 'T', '(apt_BF_right %s)' % SEEDARGS)]:
    ties, lean = swap3(tag, name, x, y, z, seed)
    TIES += ties
    APT3.append(lean)
APT3.insert(1, '''
/-- T # B: the seed pushed behind T T T T, tie TTTTF ~ TBTTT, pulled out of T _ TTT -/
theorem apt_TB_right : Apt T B :=
  aptC T B T (tri T T T) (aptM1 _ _ _ (aptF T T _ _ (aptF T T T F aptTF)) KTB)

/-- B # F: the seed pushed behind T B F F, tie TBFFF ~ TFFFT, pulled out of T _ FFT -/
theorem apt_BF_right : Apt B F :=
  aptC B F T (tri F F T) (aptM1 _ _ _ (aptF T B _ _ (aptF F F T F aptTF)) KBF)
''')
for name, u, v in TIES:
    assert g.tie(name, P(u), P(v)) is not None, name
AN = 'Apt aptTF aptF aptB aptC aptM1 aptM2 aptK'
def k(name): return '(%s %s)' % (name, LN)
APT = '''
section Apt1
/-! The dual apartness `Apt` (#): the duals of the lines with premises, the seed and the mixed line. The two duals of
meet: `aptM1` replaces the right side along a tie, keeping the order; `aptM2`, the swap, replaces the left side and
swaps the two sides. The swap is a line written of its own here, counted in the shape: contraposition is not a line.
The route to the six orientations with no swap is section `Apt3`. -/
variable (Apt : Word → Word → Prop)
  (aptTF : Apt T F)
  (aptF : ∀ a b u v : Word, Apt u v → Apt (tri a b u) (tri a b v))
  (aptB : ∀ a b u v : Word, Apt u v → Apt (tri u a b) (tri v a b))
  (aptC : ∀ u v a c : Word, Apt (tri a u c) (tri a v c) → Apt u v)
  (aptM1 : ∀ a b c : Word, Apt a b → K b c → Apt a c)
  (aptM2 : ∀ a b c : Word, Apt a b → K a c → Apt b c)
  (aptK : ∀ a b : Word, K a b → Apt a b → K T F)
include Apt aptTF aptF aptB aptC aptM1 aptM2 aptK

/-- symmetry, from the second dual of meet and the tie of a word with itself -/
theorem apt_symm {a b : Word} (h : Apt a b) : Apt b a := aptM2 a b a h (refl LN a)

/-- F # T: the other orientation of the seed -/
theorem apt_FT : Apt F T := aptM2 T F T aptTF (refl LN T)

/-- T # B: push the seed behind T T T T, tie TTTTF ~ TBTTT, pull out of T _ TTT -/
theorem apt_TB : Apt T B :=
  aptC T B T (tri T T T)
    (aptM1 _ _ _ (aptF T T _ _ (aptF T T T F aptTF)) KTB)

/-- B # F: push the seed behind T B F F, tie TBFFF ~ TFFFT, pull out of T _ FFT -/
theorem apt_BF : Apt B F :=
  aptC B F T (tri F F T)
    (aptM1 _ _ _ (aptF T B _ _ (aptF F F T F aptTF)) KBF)

theorem apt_BT : Apt B T := aptM2 T B T (aptC T B T (tri T T T)
    (aptM1 _ _ _ (aptF T T _ _ (aptF T T T F aptTF)) KTB)) (refl LN T)

theorem apt_FB : Apt F B := aptM2 B F B (aptC B F T (tri F F T)
    (aptM1 _ _ _ (aptF T B _ _ (aptF F F T F aptTF)) KBF)) (refl LN B)

/-- a separation in the middle: FFF # FTF, from F # T pushed to TFFFT # TFTFT and pulled out of T _ T -/
theorem apt_FFF_FTF : Apt (tri F F F) (tri F T F) :=
  aptC (tri F F F) (tri F T F) T T
    (aptM2 _ _ _ (aptM2 _ _ _ (aptF T F _ _ (aptB F T F T (aptM2 T F T aptTF (refl LN T)))) KM1) KM2)

/-- the collapse form read off the chain: FFF ~ FTF ties two letters -/
theorem collapse_FFF_FTF (h : K (tri F F F) (tri F T F)) : K T F := aptK _ _ h
  (aptC (tri F F F) (tri F T F) T T
    (aptM2 _ _ _ (aptM2 _ _ _ (aptF T F _ _ (aptB F T F T (aptM2 T F T aptTF (refl LN T)))) KM1) KM2))

/-- the push at sigma_7, at the letters: T^7 # F^7 (the lap T^6 ~ F^6 moves the frame out) -/
theorem apt_sigma7 : Apt (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) :=
  aptM1 _ _ _ (aptF T T _ _ (aptF T T _ _ (aptF T T T F aptTF))) KS7
end Apt1

section Apt2
/-! The same with transport that keeps the order on both sides and no swap: `aptL` replaces the left side along a tie
(the dual of transitivity, a derived rule of the eleven lines), `aptM1` the right; no `aptM2`, no `aptK`. F # T still
follows from the one seed T # F, through a pull out of a context (`aptC`, the dual of carry). Without `aptC` (and
without the swap) no # pair of length 1 follows but the seeds: pushes lengthen, transport keeps the length, and words
of length 1 have no other ties. -/
variable (Apt : Word → Word → Prop)
  (aptTF : Apt T F)
  (aptF : ∀ a b u v : Word, Apt u v → Apt (tri a b u) (tri a b v))
  (aptC : ∀ u v a c : Word, Apt (tri a u c) (tri a v c) → Apt u v)
  (aptM1 : ∀ a b c : Word, Apt a b → K b c → Apt a c)
  (aptL : ∀ a b c : Word, Apt a b → K a c → Apt c b)
include Apt aptTF aptF aptC aptM1 aptL

/-- F # T in order: T # F pushed behind T B B B (TBBBT # TBBBF), right side tied to TTBBB, left side to TFBBB, pulled
out of T _ BBB -/
theorem apt_FT_kept : Apt F T :=
  aptC F T T (tri B B B)
    (aptL _ _ _ (aptM1 _ _ _ (aptF T B _ _ (aptF B B T F aptTF)) KFT2) KFT1)
end Apt2

section Apt3
/-! The route with no swap: the seed `T # F`, one push (`aptF`, the dual of pullF), the pull out of a context (`aptC`, the
dual of carry) and transport on the right side (`aptM1`, a dual of meet), each a written line. No swap, no transport on
the left, no `aptB`, no `aptK`. All six ordered letter pairs follow from the one seed. -/
variable (Apt : Word → Word → Prop)
  (aptTF : Apt T F)
  (aptF : ∀ a b u v : Word, Apt u v → Apt (tri a b u) (tri a b v))
  (aptC : ∀ u v a c : Word, Apt (tri a u c) (tri a v c) → Apt u v)
  (aptM1 : ∀ a b c : Word, Apt a b → K b c → Apt a c)
include Apt aptTF aptF aptC aptM1

%APT3%
end Apt3
'''
APT = APT.replace('%APT3%', ''.join(APT3).strip('\n'))
for name, _, _ in TIES:
    APT = APT.replace('K' + name[1:], k(name))
APT = APT.replace('(refl LN ', '(refl %s ' % LN).replace(' LN Apt ', ' %s Apt ' % LN)
txt = g.text()
foot = N.FOOT
assert txt.endswith(foot)
body = txt[:-len(foot)]
names = ['apt_FT_right', 'apt_TB_right', 'apt_BF_right', 'apt_BT_right', 'apt_FB_right', 'apt_FT_kept', 'apt_symm', 'apt_FT', 'apt_TB', 'apt_BF', 'apt_BT', 'apt_FB', 'apt_FFF_FTF', 'collapse_FFF_FTF', 'apt_sigma7']
body = body.replace('namespace Chains', 'namespace AptChains')
body = body.replace(N.DOC, '''/-! The apartness `Apt` (#) beside the eleven lines: the ties of the eleven lines that the chains
use, each a term over the lines alone, and the # chains over them, in which the # lines are hypotheses: the duals of
the lines that have premises, the seed `T # F` and the mixed line. A statement with a # line among its hypotheses is a
rule of an apartness that holds those lines; it is no theorem of the kernel. No axiom (generated by
`results/src/apart/gen_apt.py`). -/''')
foot = foot.replace('end Chains', 'end AptChains')
out = body + APT + ''.join('#print axioms %s\n' % n for n in names) + foot
open(sys.argv[1], 'w', encoding='utf-8').write(close_exchanges(out))
print('written', sys.argv[1])
