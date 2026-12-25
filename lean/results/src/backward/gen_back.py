# Writes BackChains.lean: the derivations of an apartness # beside the eleven lines, read
# backwards.  The # lines are the duals of the lines that have premises (pullF, pullB, carry, meet), and the seed T # F;
# each is the contrapositive of a line, and each step of a derivation from the seed takes one # premise, so the
# derivation read backwards is a collapse rule over the lines: K u v gives K T F.  The ties the rules use are written by
# ../common/native.py, each a term over the eleven lines.  usage: gen_back.py OUT.lean
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import native as N
from closed import close_exchanges
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))   # relabel.py, for the generators of lean/
from relabel import relabel, priors_of, EARLIER  # noqa: E402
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

def swap3(tag, name, x, y, z, seed):
    """the chain that gives y # x from x # y (z the third letter), read backwards: from y ~ x, three times a carry
    inside, a meet with a tie and a pull in front, to x ~ y, then `seed`, the collapse rule of x ~ y (empty when x ~ y
    is T ~ F).  At (x, y, z) = (T, F, B): TTT ~ BTT, TTFFF ~ FFBBB, F ~ T."""
    def r(t): return t.replace('x', x).replace('y', y).replace('z', z)
    ties = [('k%s1' % tag, r('[x [x x x] y]'), r('[x [z x x] x]')),
            ('k%s2' % tag, r('[x [x x [y y y]] [z x x]]'), r('[x [y y [z z z]] [x x x]]')),
            ('k%s3' % tag, r('[x y [y y [z z z]]]'), r('[x x [x x [y y y]]]'))]
    u1, v1 = r('(tri x x x)'), r('(tri z x x)')
    u2, v2 = r('(tri x x (tri y y y))'), r('(tri y y (tri z z z))')
    first = r('pullF x (tri x x x) x y (meet _ _ _ (CARRY _ _ x x k) K%(t)s1)')
    lean = r('''
/-- xxx ~ zxx collapses the letters: carried inside x _ x, met with the tie, pulled out of x xxx, then x ~ y -/
theorem col_%(t)s1 (k : K %(one_l)s %(one_r)s) : K T F :=
  %(first)s

/-- xxyyy ~ yyzzz collapses the letters: carried inside x _ xxx, met with the tie, pulled out of x xxyyy -/
theorem col_%(t)s2 (k : K %(two_l)s %(two_r)s) : K T F :=
  col_%(t)s1 LN (pullF x %(two_l)s _ _ (meet _ _ _ (CARRY %(two_l)s %(two_r)s x (tri x x x) k) K%(t)s2))

/-- y ~ x collapses the letters: carried inside x _ xxyyy, met with the tie, pulled out of x y -/
theorem col_%(n)s (k : K y x) : K T F :=
  col_%(t)s2 LN (pullF x y _ _ (meet _ _ _ (CARRY y x x %(two_l)s k) K%(t)s3))
''') % dict(t=tag, n=name, one_l=u1, one_r=v1, two_l=u2, two_r=v2,
             first=(first if not seed else '%s LN (%s)' % (seed, first)) % dict(t=tag))
    return ties, lean.replace('CARRY', 'carry')
APT3 = []
for tag, name, x, y, z, seed in [
        ('R', 'FT_right', 'T', 'F', 'B', ''),
        ('Rb', 'BT_right', 'T', 'B', 'F', 'col_TB'),
        ('Rc', 'FB_right', 'B', 'F', 'T', 'col_BF')]:
    ties, lean = swap3(tag, name, x, y, z, seed)
    TIES += ties
    APT3.append(lean)
for name, u, v in TIES:
    assert g.tie(name, P(u), P(v)) is not None, name
def k(name): return '(%s %s)' % (name, LN)
APT = '''
/-! ### The derivations of an apartness, read backwards

An apartness `#` beside the tie, with the seed `T # F` and lines dual to the prelude's (a push in front, the dual of
pullF; behind, of pullB; the pull out of a context, of the carry; the transports along a tie and the swap, of the meet),
has each line the contrapositive of a line, and each step of a derivation from the seed takes one `#` premise. Read
backwards, a derivation of `u # v` is a derivation from `K u v` to `K T F`, step by step: a push read backwards is a
pull, a pull out of a context a carry, a transport or the swap a meet (or the transitivity), the seed the conclusion.
So each theorem here is a collapse rule over the lines, with no relation beside the tie. -/

/-- F ~ T collapses the letters: the meet with T ~ T -/
theorem col_FT (k : K F T) : K T F := meet T F T (refl LN T) k

/-- T ~ B collapses the letters: carried inside T _ TTT, met with TTTTF ~ TBTTT, pulled out of T T and T T T -/
theorem col_TB (k : K T B) : K T F :=
  pullF T T T F (pullF T T _ _ (meet _ _ _ (carry T B T (tri T T T) k) KTB))

/-- B ~ F collapses the letters: carried inside T _ FFT, met with TBFFF ~ TFFFT, pulled out of T B and F F -/
theorem col_BF (k : K B F) : K T F :=
  pullF F F T F (pullF T B _ _ (meet _ _ _ (carry B F T (tri F F T) k) KBF))

/-- B ~ T collapses the letters: the meet with T ~ T, then `col_TB` -/
theorem col_BT (k : K B T) : K T F := col_TB LN (meet T B T (refl LN T) k)

/-- F ~ B collapses the letters: the meet with B ~ B, then `col_BF` -/
theorem col_FB (k : K F B) : K T F := col_BF LN (meet B F B (refl LN B) k)

/-- FFF ~ FTF collapses the letters: carried inside T _ T, met with the regroupings of TFTFT and TFFFT, pulled out of
T F and behind F T, then the meet with T ~ T -/
theorem col_FFF_FTF (k : K (tri F F F) (tri F T F)) : K T F :=
  meet T F T (refl LN T) (pullB F T F T (pullF T F _ _ (meet _ _ _ KM1 (meet _ _ _ KM2 (carry _ _ T T k)))))

/-- the cancellation at sigma_7 at the letters: T^7 ~ F^7 collapses the letters (met with the lap T^6 F ~ F^7, pulled
out of T T three times) -/
theorem col_sigma7 (k : K (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F)))) : K T F :=
  pullF T T T F (pullF T T _ _ (pullF T T _ _ (meet _ _ _ k KS7)))

/-- F ~ T collapses the letters with no meet with a tie of a word with itself: carried inside T _ BBB, along
TBBBT ~ TFBBB, met with TBBBF ~ TTBBB, pulled out of T B and B B -/
theorem col_FT_kept (k : K F T) : K T F :=
  pullF B B T F (pullF T B _ _ (meet _ _ _ (trans LN KFT1 (carry F T T (tri B B B) k)) KFT2))

/-! The same with no meet with a tie of a word with itself: each ordered pair of letters, through one carry, one meet
with a written tie and one pull at each step. -/
%APT3%
'''
APT = APT.replace('%APT3%', ''.join(APT3).strip('\n'))
for name, _, _ in TIES:
    APT = APT.replace('K' + name[1:], k(name))
APT = APT.replace('(refl LN ', '(refl %s ' % LN).replace(' LN (', ' %s (' % LN).replace(' LN ', ' %s ' % LN)
txt = g.text()
foot = N.FOOT
assert txt.endswith(foot)
body = txt[:-len(foot)]
names = ['col_FT', 'col_TB', 'col_BF', 'col_BT', 'col_FB', 'col_FFF_FTF', 'col_sigma7', 'col_FT_kept', 'col_R1', 'col_R2',
         'col_FT_right', 'col_Rb1', 'col_Rb2', 'col_BT_right', 'col_Rc1', 'col_Rc2', 'col_FB_right']
body = body.replace('namespace Chains', 'namespace BackChains')
body = body.replace(N.DOC, '''/-! The derivations of an apartness beside the eleven lines, read backwards: the ties of the
eleven lines that they use, each a term over the lines alone, and the rules that the derivations from the seed
`T # F` give when each step is read backwards: collapse rules where no premise ties two letters, derived
rules where one does. No relation beside the tie, no axiom (generated by
`results/src/backward/gen_back.py`). -/''')
foot = foot.replace('end Chains', 'end BackChains')
out = body + APT + ''.join('#print axioms %s\n' % n for n in names) + foot
open(sys.argv[1], 'w', encoding='utf-8').write(relabel(close_exchanges(out), priors_of(*EARLIER))[0])
print('written', sys.argv[1])
