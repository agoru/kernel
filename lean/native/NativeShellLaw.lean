module

prelude
public import Q6

/-! "Shell" here: the law of four TriStars on six loads, written as tie premises. -/

/-!
# The shell law, carried: its rules are theorems of the cube shell tie

The shell law of four TriStars is written on the strings of the six loads by the cube clause
`m.lll ~ lll.tau_l(m)` at all 30 ordered pairs of loads, the six far clauses among them, and the sixth-power tie
`l^6 ~ m^6`. Read at words, a rule of it stands in front of every word and behind it. This file states, at the cube
shell tie (the block below: the four TriStars `{a, b, e}`, `{a, d, f}`, `{b, c, f}`, `{c, d, e}`, each TriStar's six
clauses in front of every word, the nesting and the pull-backs at every load; no relation is defined, the six loads are
any six words, and each statement holds at every relation `R` that holds the rules it names), each rule of the shell
law that is neither a rule of the block nor a far clause, so that each such rule is a rule or a theorem of the cube
shell tie at the same relation:

| rule of the shell law | in front of every word | behind every word |
|---|---|---|
| the 24 clauses of the four TriStars | `tie_F_*`, the block's rules | `shell_B_*`, here (24) |
| the six far clauses | not stated here | not stated here |
| the sixth-power tie at the 24 ordered pairs of one TriStar | `shell_SF_<p>_<q>`, here (24) | `shell_SB_<p>_<q>`, here (24) |
| the sixth-power tie at the 6 ordered far pairs | `shell_SF_<l>_<m>_<k>`, here (24) | `shell_SB_<l>_<m>_<k>`, here (24) |

The TriStar with the loads `p`, `q`, `r`, its centre tying its legs, holds the kernel's 21 rules at the frame `(p, q, r)`: its
six clauses are the cube clauses at that frame, its nesting and its pull-backs the kernel's at its letters. So the clauses behind and the sixth-power tie at
a pair of one TriStar are the kernel's `tie_B_yxxx`, `tie_SF_x_y` and `tie_SB_x_y` read at the frame of that pair, one
application each. A far pair `(l, m)` shares no TriStar; each of the four other loads `k` crosses it and shares a
TriStar with each of `l` and `m`, and the meet of `k^6 ~ l^6` and `k^6 ~ m^6` gives `l^6 ~ m^6`, at every `k`.

So a tie of the shell law, at a written chain of its rules that names no far clause, is a tie of the cube shell tie:
one direction of their equivalence, short of the far clauses. The other direction, that the shell law holds the
pull-backs along the doubled loads, is its cancellation, a statement of its least relation, and is not stated here.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom, no tactic.
-/

public section

namespace Tristar3.ShellLaw

variable {Word : Type} {tri : Word → Word → Word → Word}

section
variable {a b c d e f : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s p q : Word}, R s p → R s q → R p q)
  (tie_cong : ∀ {u u' t t' v v' : Word}, R u u' → R t t' → R v v' → R (tri u t v) (tri u' t' v'))
  (tie_N12_a : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 a) k3 k4) (tri k1 (tri k2 a k3) k4))
  (tie_N12_b : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 b) k3 k4) (tri k1 (tri k2 b k3) k4))
  (tie_N12_c : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 c) k3 k4) (tri k1 (tri k2 c k3) k4))
  (tie_N12_d : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 d) k3 k4) (tri k1 (tri k2 d k3) k4))
  (tie_N12_e : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 e) k3 k4) (tri k1 (tri k2 e k3) k4))
  (tie_N12_f : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 f) k3 k4) (tri k1 (tri k2 f k3) k4))
  (tie_N23_a : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 a k3) k4) (tri k1 k2 (tri a k3 k4)))
  (tie_N23_b : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 b k3) k4) (tri k1 k2 (tri b k3 k4)))
  (tie_N23_c : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 c k3) k4) (tri k1 k2 (tri c k3 k4)))
  (tie_N23_d : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 d k3) k4) (tri k1 k2 (tri d k3 k4)))
  (tie_N23_e : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 e k3) k4) (tri k1 k2 (tri e k3 k4)))
  (tie_N23_f : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 f k3) k4) (tri k1 k2 (tri f k3 k4)))
  (tie_F_baaa : ∀ (w : Word), R (tri b a (tri a a w)) (tri a a (tri a e w)))
  (tie_F_daaa : ∀ (w : Word), R (tri d a (tri a a w)) (tri a a (tri a f w)))
  (tie_F_eaaa : ∀ (w : Word), R (tri e a (tri a a w)) (tri a a (tri a b w)))
  (tie_F_faaa : ∀ (w : Word), R (tri f a (tri a a w)) (tri a a (tri a d w)))
  (tie_F_abbb : ∀ (w : Word), R (tri a b (tri b b w)) (tri b b (tri b e w)))
  (tie_F_cbbb : ∀ (w : Word), R (tri c b (tri b b w)) (tri b b (tri b f w)))
  (tie_F_ebbb : ∀ (w : Word), R (tri e b (tri b b w)) (tri b b (tri b a w)))
  (tie_F_fbbb : ∀ (w : Word), R (tri f b (tri b b w)) (tri b b (tri b c w)))
  (tie_F_bccc : ∀ (w : Word), R (tri b c (tri c c w)) (tri c c (tri c f w)))
  (tie_F_dccc : ∀ (w : Word), R (tri d c (tri c c w)) (tri c c (tri c e w)))
  (tie_F_eccc : ∀ (w : Word), R (tri e c (tri c c w)) (tri c c (tri c d w)))
  (tie_F_fccc : ∀ (w : Word), R (tri f c (tri c c w)) (tri c c (tri c b w)))
  (tie_F_addd : ∀ (w : Word), R (tri a d (tri d d w)) (tri d d (tri d f w)))
  (tie_F_cddd : ∀ (w : Word), R (tri c d (tri d d w)) (tri d d (tri d e w)))
  (tie_F_eddd : ∀ (w : Word), R (tri e d (tri d d w)) (tri d d (tri d c w)))
  (tie_F_fddd : ∀ (w : Word), R (tri f d (tri d d w)) (tri d d (tri d a w)))
  (tie_F_aeee : ∀ (w : Word), R (tri a e (tri e e w)) (tri e e (tri e b w)))
  (tie_F_beee : ∀ (w : Word), R (tri b e (tri e e w)) (tri e e (tri e a w)))
  (tie_F_ceee : ∀ (w : Word), R (tri c e (tri e e w)) (tri e e (tri e d w)))
  (tie_F_deee : ∀ (w : Word), R (tri d e (tri e e w)) (tri e e (tri e c w)))
  (tie_F_afff : ∀ (w : Word), R (tri a f (tri f f w)) (tri f f (tri f d w)))
  (tie_F_bfff : ∀ (w : Word), R (tri b f (tri f f w)) (tri f f (tri f c w)))
  (tie_F_cfff : ∀ (w : Word), R (tri c f (tri f f w)) (tri f f (tri f b w)))
  (tie_F_dfff : ∀ (w : Word), R (tri d f (tri f f w)) (tri f f (tri f a w)))
  (tie_pbF_a : ∀ {u v : Word}, R (tri a a u) (tri a a v) → R u v)
  (tie_pbF_b : ∀ {u v : Word}, R (tri b b u) (tri b b v) → R u v)
  (tie_pbF_c : ∀ {u v : Word}, R (tri c c u) (tri c c v) → R u v)
  (tie_pbF_d : ∀ {u v : Word}, R (tri d d u) (tri d d v) → R u v)
  (tie_pbF_e : ∀ {u v : Word}, R (tri e e u) (tri e e v) → R u v)
  (tie_pbF_f : ∀ {u v : Word}, R (tri f f u) (tri f f v) → R u v)
  (tie_pbB_a : ∀ {u v : Word}, R (tri u a a) (tri v a a) → R u v)
  (tie_pbB_b : ∀ {u v : Word}, R (tri u b b) (tri v b b) → R u v)
  (tie_pbB_c : ∀ {u v : Word}, R (tri u c c) (tri v c c) → R u v)
  (tie_pbB_d : ∀ {u v : Word}, R (tri u d d) (tri v d d) → R u v)
  (tie_pbB_e : ∀ {u v : Word}, R (tri u e e) (tri v e e) → R u v)
  (tie_pbB_f : ∀ {u v : Word}, R (tri u f f) (tri v f f) → R u v)

/-! ## Part 1: at each ordered pair of one TriStar, the kernel read at the TriStar's frame -/

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_F_baaa tie_pbB_a in
/-- the clause `b.aaa ~ aaa.e` behind every word: the kernel's `tie_B_yxxx` at the frame `(a, b, e)` -/
theorem shell_B_baaa (w : Word) :
    R (tri (tri w b a) a a)
      (tri (tri w a a) a e) :=
  Tristar3.tie_B_yxxx (x := a) (y := b) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_z := tie_N12_e) (tie_F_yxxx := tie_F_baaa) (tie_pbB_x := tie_pbB_a) w

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_f tie_F_daaa tie_pbB_a in
/-- the clause `d.aaa ~ aaa.f` behind every word: the kernel's `tie_B_yxxx` at the frame `(a, d, f)` -/
theorem shell_B_daaa (w : Word) :
    R (tri (tri w d a) a a)
      (tri (tri w a a) a f) :=
  Tristar3.tie_B_yxxx (x := a) (y := d) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_z := tie_N12_f) (tie_F_yxxx := tie_F_daaa) (tie_pbB_x := tie_pbB_a) w

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_F_eaaa tie_pbB_a in
/-- the clause `e.aaa ~ aaa.b` behind every word: the kernel's `tie_B_yxxx` at the frame `(a, e, b)` -/
theorem shell_B_eaaa (w : Word) :
    R (tri (tri w e a) a a)
      (tri (tri w a a) a b) :=
  Tristar3.tie_B_yxxx (x := a) (y := e) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_z := tie_N12_b) (tie_F_yxxx := tie_F_eaaa) (tie_pbB_x := tie_pbB_a) w

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_F_faaa tie_pbB_a in
/-- the clause `f.aaa ~ aaa.d` behind every word: the kernel's `tie_B_yxxx` at the frame `(a, f, d)` -/
theorem shell_B_faaa (w : Word) :
    R (tri (tri w f a) a a)
      (tri (tri w a a) a d) :=
  Tristar3.tie_B_yxxx (x := a) (y := f) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_z := tie_N12_d) (tie_F_yxxx := tie_F_faaa) (tie_pbB_x := tie_pbB_a) w

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_F_abbb tie_pbB_b in
/-- the clause `a.bbb ~ bbb.e` behind every word: the kernel's `tie_B_yxxx` at the frame `(b, a, e)` -/
theorem shell_B_abbb (w : Word) :
    R (tri (tri w a b) b b)
      (tri (tri w b b) b e) :=
  Tristar3.tie_B_yxxx (x := b) (y := a) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_z := tie_N12_e) (tie_F_yxxx := tie_F_abbb) (tie_pbB_x := tie_pbB_b) w

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_f tie_F_cbbb tie_pbB_b in
/-- the clause `c.bbb ~ bbb.f` behind every word: the kernel's `tie_B_yxxx` at the frame `(b, c, f)` -/
theorem shell_B_cbbb (w : Word) :
    R (tri (tri w c b) b b)
      (tri (tri w b b) b f) :=
  Tristar3.tie_B_yxxx (x := b) (y := c) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_z := tie_N12_f) (tie_F_yxxx := tie_F_cbbb) (tie_pbB_x := tie_pbB_b) w

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_F_ebbb tie_pbB_b in
/-- the clause `e.bbb ~ bbb.a` behind every word: the kernel's `tie_B_yxxx` at the frame `(b, e, a)` -/
theorem shell_B_ebbb (w : Word) :
    R (tri (tri w e b) b b)
      (tri (tri w b b) b a) :=
  Tristar3.tie_B_yxxx (x := b) (y := e) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_z := tie_N12_a) (tie_F_yxxx := tie_F_ebbb) (tie_pbB_x := tie_pbB_b) w

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_F_fbbb tie_pbB_b in
/-- the clause `f.bbb ~ bbb.c` behind every word: the kernel's `tie_B_yxxx` at the frame `(b, f, c)` -/
theorem shell_B_fbbb (w : Word) :
    R (tri (tri w f b) b b)
      (tri (tri w b b) b c) :=
  Tristar3.tie_B_yxxx (x := b) (y := f) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_z := tie_N12_c) (tie_F_yxxx := tie_F_fbbb) (tie_pbB_x := tie_pbB_b) w

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_f tie_F_bccc tie_pbB_c in
/-- the clause `b.ccc ~ ccc.f` behind every word: the kernel's `tie_B_yxxx` at the frame `(c, b, f)` -/
theorem shell_B_bccc (w : Word) :
    R (tri (tri w b c) c c)
      (tri (tri w c c) c f) :=
  Tristar3.tie_B_yxxx (x := c) (y := b) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_z := tie_N12_f) (tie_F_yxxx := tie_F_bccc) (tie_pbB_x := tie_pbB_c) w

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_F_dccc tie_pbB_c in
/-- the clause `d.ccc ~ ccc.e` behind every word: the kernel's `tie_B_yxxx` at the frame `(c, d, e)` -/
theorem shell_B_dccc (w : Word) :
    R (tri (tri w d c) c c)
      (tri (tri w c c) c e) :=
  Tristar3.tie_B_yxxx (x := c) (y := d) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_z := tie_N12_e) (tie_F_yxxx := tie_F_dccc) (tie_pbB_x := tie_pbB_c) w

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_F_eccc tie_pbB_c in
/-- the clause `e.ccc ~ ccc.d` behind every word: the kernel's `tie_B_yxxx` at the frame `(c, e, d)` -/
theorem shell_B_eccc (w : Word) :
    R (tri (tri w e c) c c)
      (tri (tri w c c) c d) :=
  Tristar3.tie_B_yxxx (x := c) (y := e) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_z := tie_N12_d) (tie_F_yxxx := tie_F_eccc) (tie_pbB_x := tie_pbB_c) w

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_F_fccc tie_pbB_c in
/-- the clause `f.ccc ~ ccc.b` behind every word: the kernel's `tie_B_yxxx` at the frame `(c, f, b)` -/
theorem shell_B_fccc (w : Word) :
    R (tri (tri w f c) c c)
      (tri (tri w c c) c b) :=
  Tristar3.tie_B_yxxx (x := c) (y := f) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_z := tie_N12_b) (tie_F_yxxx := tie_F_fccc) (tie_pbB_x := tie_pbB_c) w

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_f tie_F_addd tie_pbB_d in
/-- the clause `a.ddd ~ ddd.f` behind every word: the kernel's `tie_B_yxxx` at the frame `(d, a, f)` -/
theorem shell_B_addd (w : Word) :
    R (tri (tri w a d) d d)
      (tri (tri w d d) d f) :=
  Tristar3.tie_B_yxxx (x := d) (y := a) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_z := tie_N12_f) (tie_F_yxxx := tie_F_addd) (tie_pbB_x := tie_pbB_d) w

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_F_cddd tie_pbB_d in
/-- the clause `c.ddd ~ ddd.e` behind every word: the kernel's `tie_B_yxxx` at the frame `(d, c, e)` -/
theorem shell_B_cddd (w : Word) :
    R (tri (tri w c d) d d)
      (tri (tri w d d) d e) :=
  Tristar3.tie_B_yxxx (x := d) (y := c) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_z := tie_N12_e) (tie_F_yxxx := tie_F_cddd) (tie_pbB_x := tie_pbB_d) w

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_F_eddd tie_pbB_d in
/-- the clause `e.ddd ~ ddd.c` behind every word: the kernel's `tie_B_yxxx` at the frame `(d, e, c)` -/
theorem shell_B_eddd (w : Word) :
    R (tri (tri w e d) d d)
      (tri (tri w d d) d c) :=
  Tristar3.tie_B_yxxx (x := d) (y := e) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_z := tie_N12_c) (tie_F_yxxx := tie_F_eddd) (tie_pbB_x := tie_pbB_d) w

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_F_fddd tie_pbB_d in
/-- the clause `f.ddd ~ ddd.a` behind every word: the kernel's `tie_B_yxxx` at the frame `(d, f, a)` -/
theorem shell_B_fddd (w : Word) :
    R (tri (tri w f d) d d)
      (tri (tri w d d) d a) :=
  Tristar3.tie_B_yxxx (x := d) (y := f) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_z := tie_N12_a) (tie_F_yxxx := tie_F_fddd) (tie_pbB_x := tie_pbB_d) w

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_e tie_F_aeee tie_pbB_e in
/-- the clause `a.eee ~ eee.b` behind every word: the kernel's `tie_B_yxxx` at the frame `(e, a, b)` -/
theorem shell_B_aeee (w : Word) :
    R (tri (tri w a e) e e)
      (tri (tri w e e) e b) :=
  Tristar3.tie_B_yxxx (x := e) (y := a) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_z := tie_N12_b) (tie_F_yxxx := tie_F_aeee) (tie_pbB_x := tie_pbB_e) w

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_e tie_F_beee tie_pbB_e in
/-- the clause `b.eee ~ eee.a` behind every word: the kernel's `tie_B_yxxx` at the frame `(e, b, a)` -/
theorem shell_B_beee (w : Word) :
    R (tri (tri w b e) e e)
      (tri (tri w e e) e a) :=
  Tristar3.tie_B_yxxx (x := e) (y := b) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_z := tie_N12_a) (tie_F_yxxx := tie_F_beee) (tie_pbB_x := tie_pbB_e) w

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_e tie_F_ceee tie_pbB_e in
/-- the clause `c.eee ~ eee.d` behind every word: the kernel's `tie_B_yxxx` at the frame `(e, c, d)` -/
theorem shell_B_ceee (w : Word) :
    R (tri (tri w c e) e e)
      (tri (tri w e e) e d) :=
  Tristar3.tie_B_yxxx (x := e) (y := c) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_z := tie_N12_d) (tie_F_yxxx := tie_F_ceee) (tie_pbB_x := tie_pbB_e) w

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_e tie_F_deee tie_pbB_e in
/-- the clause `d.eee ~ eee.c` behind every word: the kernel's `tie_B_yxxx` at the frame `(e, d, c)` -/
theorem shell_B_deee (w : Word) :
    R (tri (tri w d e) e e)
      (tri (tri w e e) e c) :=
  Tristar3.tie_B_yxxx (x := e) (y := d) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_z := tie_N12_c) (tie_F_yxxx := tie_F_deee) (tie_pbB_x := tie_pbB_e) w

include tie_refl tie_meet tie_cong tie_N12_d tie_N12_f tie_F_afff tie_pbB_f in
/-- the clause `a.fff ~ fff.d` behind every word: the kernel's `tie_B_yxxx` at the frame `(f, a, d)` -/
theorem shell_B_afff (w : Word) :
    R (tri (tri w a f) f f)
      (tri (tri w f f) f d) :=
  Tristar3.tie_B_yxxx (x := f) (y := a) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_z := tie_N12_d) (tie_F_yxxx := tie_F_afff) (tie_pbB_x := tie_pbB_f) w

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_f tie_F_bfff tie_pbB_f in
/-- the clause `b.fff ~ fff.c` behind every word: the kernel's `tie_B_yxxx` at the frame `(f, b, c)` -/
theorem shell_B_bfff (w : Word) :
    R (tri (tri w b f) f f)
      (tri (tri w f f) f c) :=
  Tristar3.tie_B_yxxx (x := f) (y := b) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_z := tie_N12_c) (tie_F_yxxx := tie_F_bfff) (tie_pbB_x := tie_pbB_f) w

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_f tie_F_cfff tie_pbB_f in
/-- the clause `c.fff ~ fff.b` behind every word: the kernel's `tie_B_yxxx` at the frame `(f, c, b)` -/
theorem shell_B_cfff (w : Word) :
    R (tri (tri w c f) f f)
      (tri (tri w f f) f b) :=
  Tristar3.tie_B_yxxx (x := f) (y := c) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_z := tie_N12_b) (tie_F_yxxx := tie_F_cfff) (tie_pbB_x := tie_pbB_f) w

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_f tie_F_dfff tie_pbB_f in
/-- the clause `d.fff ~ fff.a` behind every word: the kernel's `tie_B_yxxx` at the frame `(f, d, a)` -/
theorem shell_B_dfff (w : Word) :
    R (tri (tri w d f) f f)
      (tri (tri w f f) f a) :=
  Tristar3.tie_B_yxxx (x := f) (y := d) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_z := tie_N12_a) (tie_F_yxxx := tie_F_dfff) (tie_pbB_x := tie_pbB_f) w

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_aeee tie_pbF_e in
/-- the sixth-power tie `a^6 ~ b^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(a, b, e)` -/
theorem shell_SF_a_b (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri b b (tri b b (tri b b W))) :=
  Tristar3.tie_SF_x_y (x := a) (y := b) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_e) (tie_F_zxxx := tie_F_eaaa) (tie_F_zyyy := tie_F_ebbb) (tie_F_xzzz := tie_F_aeee) (tie_pbF_z := tie_pbF_e) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_beee tie_pbB_e in
/-- the sixth-power tie `a^6 ~ b^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(a, b, e)` -/
theorem shell_SB_a_b (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W b b) b b) b b) :=
  Tristar3.tie_SB_x_y (x := a) (y := b) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_y := tie_N12_b) (tie_N12_z := tie_N12_e) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_e) (tie_F_yxxx := tie_F_baaa) (tie_F_xyyy := tie_F_abbb) (tie_F_yzzz := tie_F_beee) (tie_pbB_z := tie_pbB_e) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_afff tie_pbF_f in
/-- the sixth-power tie `a^6 ~ d^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(a, d, f)` -/
theorem shell_SF_a_d (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri d d (tri d d (tri d d W))) :=
  Tristar3.tie_SF_x_y (x := a) (y := d) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_f) (tie_F_zxxx := tie_F_faaa) (tie_F_zyyy := tie_F_fddd) (tie_F_xzzz := tie_F_afff) (tie_pbF_z := tie_pbF_f) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_dfff tie_pbB_f in
/-- the sixth-power tie `a^6 ~ d^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(a, d, f)` -/
theorem shell_SB_a_d (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W d d) d d) d d) :=
  Tristar3.tie_SB_x_y (x := a) (y := d) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_y := tie_N12_d) (tie_N12_z := tie_N12_f) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_f) (tie_F_yxxx := tie_F_daaa) (tie_F_xyyy := tie_F_addd) (tie_F_yzzz := tie_F_dfff) (tie_pbB_z := tie_pbB_f) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_beee tie_pbF_b in
/-- the sixth-power tie `a^6 ~ e^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(a, e, b)` -/
theorem shell_SF_a_e (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri e e (tri e e (tri e e W))) :=
  Tristar3.tie_SF_x_y (x := a) (y := e) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_b) (tie_F_zxxx := tie_F_baaa) (tie_F_zyyy := tie_F_beee) (tie_F_xzzz := tie_F_abbb) (tie_pbF_z := tie_pbF_b) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_aeee tie_pbB_b in
/-- the sixth-power tie `a^6 ~ e^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(a, e, b)` -/
theorem shell_SB_a_e (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W e e) e e) e e) :=
  Tristar3.tie_SB_x_y (x := a) (y := e) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_y := tie_N12_e) (tie_N12_z := tie_N12_b) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_b) (tie_F_yxxx := tie_F_eaaa) (tie_F_xyyy := tie_F_aeee) (tie_F_yzzz := tie_F_ebbb) (tie_pbB_z := tie_pbB_b) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_dfff tie_pbF_d in
/-- the sixth-power tie `a^6 ~ f^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(a, f, d)` -/
theorem shell_SF_a_f (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri f f (tri f f (tri f f W))) :=
  Tristar3.tie_SF_x_y (x := a) (y := f) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_d) (tie_F_zxxx := tie_F_daaa) (tie_F_zyyy := tie_F_dfff) (tie_F_xzzz := tie_F_addd) (tie_pbF_z := tie_pbF_d) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_afff tie_pbB_d in
/-- the sixth-power tie `a^6 ~ f^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(a, f, d)` -/
theorem shell_SB_a_f (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W f f) f f) f f) :=
  Tristar3.tie_SB_x_y (x := a) (y := f) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_a) (tie_N12_y := tie_N12_f) (tie_N12_z := tie_N12_d) (tie_N23_x := tie_N23_a) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_d) (tie_F_yxxx := tie_F_faaa) (tie_F_xyyy := tie_F_afff) (tie_F_yzzz := tie_F_fddd) (tie_pbB_z := tie_pbB_d) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_beee tie_pbF_e in
/-- the sixth-power tie `b^6 ~ a^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(b, a, e)` -/
theorem shell_SF_b_a (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri a a (tri a a (tri a a W))) :=
  Tristar3.tie_SF_x_y (x := b) (y := a) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_e) (tie_F_zxxx := tie_F_ebbb) (tie_F_zyyy := tie_F_eaaa) (tie_F_xzzz := tie_F_beee) (tie_pbF_z := tie_pbF_e) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_aeee tie_pbB_e in
/-- the sixth-power tie `b^6 ~ a^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(b, a, e)` -/
theorem shell_SB_b_a (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W a a) a a) a a) :=
  Tristar3.tie_SB_x_y (x := b) (y := a) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_y := tie_N12_a) (tie_N12_z := tie_N12_e) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_e) (tie_F_yxxx := tie_F_abbb) (tie_F_xyyy := tie_F_baaa) (tie_F_yzzz := tie_F_aeee) (tie_pbB_z := tie_pbB_e) W

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_bfff tie_pbF_f in
/-- the sixth-power tie `b^6 ~ c^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(b, c, f)` -/
theorem shell_SF_b_c (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri c c (tri c c (tri c c W))) :=
  Tristar3.tie_SF_x_y (x := b) (y := c) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_f) (tie_F_zxxx := tie_F_fbbb) (tie_F_zyyy := tie_F_fccc) (tie_F_xzzz := tie_F_bfff) (tie_pbF_z := tie_pbF_f) W

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_cfff tie_pbB_f in
/-- the sixth-power tie `b^6 ~ c^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(b, c, f)` -/
theorem shell_SB_b_c (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W c c) c c) c c) :=
  Tristar3.tie_SB_x_y (x := b) (y := c) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_y := tie_N12_c) (tie_N12_z := tie_N12_f) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_f) (tie_F_yxxx := tie_F_cbbb) (tie_F_xyyy := tie_F_bccc) (tie_F_yzzz := tie_F_cfff) (tie_pbB_z := tie_pbB_f) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_aeee tie_pbF_a in
/-- the sixth-power tie `b^6 ~ e^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(b, e, a)` -/
theorem shell_SF_b_e (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri e e (tri e e (tri e e W))) :=
  Tristar3.tie_SF_x_y (x := b) (y := e) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_a) (tie_F_zxxx := tie_F_abbb) (tie_F_zyyy := tie_F_aeee) (tie_F_xzzz := tie_F_baaa) (tie_pbF_z := tie_pbF_a) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_beee tie_pbB_a in
/-- the sixth-power tie `b^6 ~ e^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(b, e, a)` -/
theorem shell_SB_b_e (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W e e) e e) e e) :=
  Tristar3.tie_SB_x_y (x := b) (y := e) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_y := tie_N12_e) (tie_N12_z := tie_N12_a) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_a) (tie_F_yxxx := tie_F_ebbb) (tie_F_xyyy := tie_F_beee) (tie_F_yzzz := tie_F_eaaa) (tie_pbB_z := tie_pbB_a) W

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_cfff tie_pbF_c in
/-- the sixth-power tie `b^6 ~ f^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(b, f, c)` -/
theorem shell_SF_b_f (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri f f (tri f f (tri f f W))) :=
  Tristar3.tie_SF_x_y (x := b) (y := f) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_c) (tie_F_zxxx := tie_F_cbbb) (tie_F_zyyy := tie_F_cfff) (tie_F_xzzz := tie_F_bccc) (tie_pbF_z := tie_pbF_c) W

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_bfff tie_pbB_c in
/-- the sixth-power tie `b^6 ~ f^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(b, f, c)` -/
theorem shell_SB_b_f (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W f f) f f) f f) :=
  Tristar3.tie_SB_x_y (x := b) (y := f) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_b) (tie_N12_y := tie_N12_f) (tie_N12_z := tie_N12_c) (tie_N23_x := tie_N23_b) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_c) (tie_F_yxxx := tie_F_fbbb) (tie_F_xyyy := tie_F_bfff) (tie_F_yzzz := tie_F_fccc) (tie_pbB_z := tie_pbB_c) W

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_cfff tie_pbF_f in
/-- the sixth-power tie `c^6 ~ b^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(c, b, f)` -/
theorem shell_SF_c_b (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri b b (tri b b (tri b b W))) :=
  Tristar3.tie_SF_x_y (x := c) (y := b) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_f) (tie_F_zxxx := tie_F_fccc) (tie_F_zyyy := tie_F_fbbb) (tie_F_xzzz := tie_F_cfff) (tie_pbF_z := tie_pbF_f) W

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_bfff tie_pbB_f in
/-- the sixth-power tie `c^6 ~ b^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(c, b, f)` -/
theorem shell_SB_c_b (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W b b) b b) b b) :=
  Tristar3.tie_SB_x_y (x := c) (y := b) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_y := tie_N12_b) (tie_N12_z := tie_N12_f) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_f) (tie_F_yxxx := tie_F_bccc) (tie_F_xyyy := tie_F_cbbb) (tie_F_yzzz := tie_F_bfff) (tie_pbB_z := tie_pbB_f) W

include tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_ceee tie_pbF_e in
/-- the sixth-power tie `c^6 ~ d^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(c, d, e)` -/
theorem shell_SF_c_d (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri d d (tri d d (tri d d W))) :=
  Tristar3.tie_SF_x_y (x := c) (y := d) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_e) (tie_F_zxxx := tie_F_eccc) (tie_F_zyyy := tie_F_eddd) (tie_F_xzzz := tie_F_ceee) (tie_pbF_z := tie_pbF_e) W

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_deee tie_pbB_e in
/-- the sixth-power tie `c^6 ~ d^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(c, d, e)` -/
theorem shell_SB_c_d (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W d d) d d) d d) :=
  Tristar3.tie_SB_x_y (x := c) (y := d) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_y := tie_N12_d) (tie_N12_z := tie_N12_e) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_e) (tie_F_yxxx := tie_F_dccc) (tie_F_xyyy := tie_F_cddd) (tie_F_yzzz := tie_F_deee) (tie_pbB_z := tie_pbB_e) W

include tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_deee tie_pbF_d in
/-- the sixth-power tie `c^6 ~ e^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(c, e, d)` -/
theorem shell_SF_c_e (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri e e (tri e e (tri e e W))) :=
  Tristar3.tie_SF_x_y (x := c) (y := e) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_d) (tie_F_zxxx := tie_F_dccc) (tie_F_zyyy := tie_F_deee) (tie_F_xzzz := tie_F_cddd) (tie_pbF_z := tie_pbF_d) W

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_ceee tie_pbB_d in
/-- the sixth-power tie `c^6 ~ e^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(c, e, d)` -/
theorem shell_SB_c_e (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W e e) e e) e e) :=
  Tristar3.tie_SB_x_y (x := c) (y := e) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_y := tie_N12_e) (tie_N12_z := tie_N12_d) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_d) (tie_F_yxxx := tie_F_eccc) (tie_F_xyyy := tie_F_ceee) (tie_F_yzzz := tie_F_eddd) (tie_pbB_z := tie_pbB_d) W

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_bfff tie_pbF_b in
/-- the sixth-power tie `c^6 ~ f^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(c, f, b)` -/
theorem shell_SF_c_f (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri f f (tri f f (tri f f W))) :=
  Tristar3.tie_SF_x_y (x := c) (y := f) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_b) (tie_F_zxxx := tie_F_bccc) (tie_F_zyyy := tie_F_bfff) (tie_F_xzzz := tie_F_cbbb) (tie_pbF_z := tie_pbF_b) W

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_cfff tie_pbB_b in
/-- the sixth-power tie `c^6 ~ f^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(c, f, b)` -/
theorem shell_SB_c_f (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W f f) f f) f f) :=
  Tristar3.tie_SB_x_y (x := c) (y := f) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_c) (tie_N12_y := tie_N12_f) (tie_N12_z := tie_N12_b) (tie_N23_x := tie_N23_c) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_b) (tie_F_yxxx := tie_F_fccc) (tie_F_xyyy := tie_F_cfff) (tie_F_yzzz := tie_F_fbbb) (tie_pbB_z := tie_pbB_b) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_dfff tie_pbF_f in
/-- the sixth-power tie `d^6 ~ a^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(d, a, f)` -/
theorem shell_SF_d_a (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri a a (tri a a (tri a a W))) :=
  Tristar3.tie_SF_x_y (x := d) (y := a) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_f) (tie_F_zxxx := tie_F_fddd) (tie_F_zyyy := tie_F_faaa) (tie_F_xzzz := tie_F_dfff) (tie_pbF_z := tie_pbF_f) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_afff tie_pbB_f in
/-- the sixth-power tie `d^6 ~ a^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(d, a, f)` -/
theorem shell_SB_d_a (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W a a) a a) a a) :=
  Tristar3.tie_SB_x_y (x := d) (y := a) (z := f)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_y := tie_N12_a) (tie_N12_z := tie_N12_f) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_f) (tie_F_yxxx := tie_F_addd) (tie_F_xyyy := tie_F_daaa) (tie_F_yzzz := tie_F_afff) (tie_pbB_z := tie_pbB_f) W

include tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_deee tie_pbF_e in
/-- the sixth-power tie `d^6 ~ c^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(d, c, e)` -/
theorem shell_SF_d_c (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri c c (tri c c (tri c c W))) :=
  Tristar3.tie_SF_x_y (x := d) (y := c) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_e) (tie_F_zxxx := tie_F_eddd) (tie_F_zyyy := tie_F_eccc) (tie_F_xzzz := tie_F_deee) (tie_pbF_z := tie_pbF_e) W

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_ceee tie_pbB_e in
/-- the sixth-power tie `d^6 ~ c^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(d, c, e)` -/
theorem shell_SB_d_c (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W c c) c c) c c) :=
  Tristar3.tie_SB_x_y (x := d) (y := c) (z := e)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_y := tie_N12_c) (tie_N12_z := tie_N12_e) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_e) (tie_F_yxxx := tie_F_cddd) (tie_F_xyyy := tie_F_dccc) (tie_F_yzzz := tie_F_ceee) (tie_pbB_z := tie_pbB_e) W

include tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_ceee tie_pbF_c in
/-- the sixth-power tie `d^6 ~ e^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(d, e, c)` -/
theorem shell_SF_d_e (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri e e (tri e e (tri e e W))) :=
  Tristar3.tie_SF_x_y (x := d) (y := e) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_c) (tie_F_zxxx := tie_F_cddd) (tie_F_zyyy := tie_F_ceee) (tie_F_xzzz := tie_F_dccc) (tie_pbF_z := tie_pbF_c) W

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_deee tie_pbB_c in
/-- the sixth-power tie `d^6 ~ e^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(d, e, c)` -/
theorem shell_SB_d_e (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W e e) e e) e e) :=
  Tristar3.tie_SB_x_y (x := d) (y := e) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_y := tie_N12_e) (tie_N12_z := tie_N12_c) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_e) (tie_N23_z := tie_N23_c) (tie_F_yxxx := tie_F_eddd) (tie_F_xyyy := tie_F_deee) (tie_F_yzzz := tie_F_eccc) (tie_pbB_z := tie_pbB_c) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_afff tie_pbF_a in
/-- the sixth-power tie `d^6 ~ f^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(d, f, a)` -/
theorem shell_SF_d_f (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri f f (tri f f (tri f f W))) :=
  Tristar3.tie_SF_x_y (x := d) (y := f) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_a) (tie_F_zxxx := tie_F_addd) (tie_F_zyyy := tie_F_afff) (tie_F_xzzz := tie_F_daaa) (tie_pbF_z := tie_pbF_a) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_dfff tie_pbB_a in
/-- the sixth-power tie `d^6 ~ f^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(d, f, a)` -/
theorem shell_SB_d_f (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W f f) f f) f f) :=
  Tristar3.tie_SB_x_y (x := d) (y := f) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_d) (tie_N12_y := tie_N12_f) (tie_N12_z := tie_N12_a) (tie_N23_x := tie_N23_d) (tie_N23_y := tie_N23_f) (tie_N23_z := tie_N23_a) (tie_F_yxxx := tie_F_fddd) (tie_F_xyyy := tie_F_dfff) (tie_F_yzzz := tie_F_faaa) (tie_pbB_z := tie_pbB_a) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_ebbb tie_F_beee tie_pbF_b in
/-- the sixth-power tie `e^6 ~ a^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(e, a, b)` -/
theorem shell_SF_e_a (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri a a (tri a a (tri a a W))) :=
  Tristar3.tie_SF_x_y (x := e) (y := a) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_b) (tie_F_zxxx := tie_F_beee) (tie_F_zyyy := tie_F_baaa) (tie_F_xzzz := tie_F_ebbb) (tie_pbF_z := tie_pbF_b) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_abbb tie_F_aeee tie_pbB_b in
/-- the sixth-power tie `e^6 ~ a^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(e, a, b)` -/
theorem shell_SB_e_a (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W a a) a a) a a) :=
  Tristar3.tie_SB_x_y (x := e) (y := a) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_y := tie_N12_a) (tie_N12_z := tie_N12_b) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_b) (tie_F_yxxx := tie_F_aeee) (tie_F_xyyy := tie_F_eaaa) (tie_F_yzzz := tie_F_abbb) (tie_pbB_z := tie_pbB_b) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_abbb tie_F_aeee tie_pbF_a in
/-- the sixth-power tie `e^6 ~ b^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(e, b, a)` -/
theorem shell_SF_e_b (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri b b (tri b b (tri b b W))) :=
  Tristar3.tie_SF_x_y (x := e) (y := b) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_a) (tie_F_zxxx := tie_F_aeee) (tie_F_zyyy := tie_F_abbb) (tie_F_xzzz := tie_F_eaaa) (tie_pbF_z := tie_pbF_a) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_ebbb tie_F_beee tie_pbB_a in
/-- the sixth-power tie `e^6 ~ b^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(e, b, a)` -/
theorem shell_SB_e_b (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W b b) b b) b b) :=
  Tristar3.tie_SB_x_y (x := e) (y := b) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_y := tie_N12_b) (tie_N12_z := tie_N12_a) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_a) (tie_F_yxxx := tie_F_beee) (tie_F_xyyy := tie_F_ebbb) (tie_F_yzzz := tie_F_baaa) (tie_pbB_z := tie_pbB_a) W

include tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_eddd tie_F_deee tie_pbF_d in
/-- the sixth-power tie `e^6 ~ c^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(e, c, d)` -/
theorem shell_SF_e_c (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri c c (tri c c (tri c c W))) :=
  Tristar3.tie_SF_x_y (x := e) (y := c) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_d) (tie_F_zxxx := tie_F_deee) (tie_F_zyyy := tie_F_dccc) (tie_F_xzzz := tie_F_eddd) (tie_pbF_z := tie_pbF_d) W

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_cddd tie_F_ceee tie_pbB_d in
/-- the sixth-power tie `e^6 ~ c^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(e, c, d)` -/
theorem shell_SB_e_c (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W c c) c c) c c) :=
  Tristar3.tie_SB_x_y (x := e) (y := c) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_y := tie_N12_c) (tie_N12_z := tie_N12_d) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_d) (tie_F_yxxx := tie_F_ceee) (tie_F_xyyy := tie_F_eccc) (tie_F_yzzz := tie_F_cddd) (tie_pbB_z := tie_pbB_d) W

include tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_cddd tie_F_ceee tie_pbF_c in
/-- the sixth-power tie `e^6 ~ d^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(e, d, c)` -/
theorem shell_SF_e_d (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri d d (tri d d (tri d d W))) :=
  Tristar3.tie_SF_x_y (x := e) (y := d) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_c) (tie_F_zxxx := tie_F_ceee) (tie_F_zyyy := tie_F_cddd) (tie_F_xzzz := tie_F_eccc) (tie_pbF_z := tie_pbF_c) W

include tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_eddd tie_F_deee tie_pbB_c in
/-- the sixth-power tie `e^6 ~ d^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(e, d, c)` -/
theorem shell_SB_e_d (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W d d) d d) d d) :=
  Tristar3.tie_SB_x_y (x := e) (y := d) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_e) (tie_N12_y := tie_N12_d) (tie_N12_z := tie_N12_c) (tie_N23_x := tie_N23_e) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_c) (tie_F_yxxx := tie_F_deee) (tie_F_xyyy := tie_F_eddd) (tie_F_yzzz := tie_F_dccc) (tie_pbB_z := tie_pbB_c) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_fddd tie_F_dfff tie_pbF_d in
/-- the sixth-power tie `f^6 ~ a^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(f, a, d)` -/
theorem shell_SF_f_a (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri a a (tri a a (tri a a W))) :=
  Tristar3.tie_SF_x_y (x := f) (y := a) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_d) (tie_F_zxxx := tie_F_dfff) (tie_F_zyyy := tie_F_daaa) (tie_F_xzzz := tie_F_fddd) (tie_pbF_z := tie_pbF_d) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_addd tie_F_afff tie_pbB_d in
/-- the sixth-power tie `f^6 ~ a^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(f, a, d)` -/
theorem shell_SB_f_a (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W a a) a a) a a) :=
  Tristar3.tie_SB_x_y (x := f) (y := a) (z := d)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_y := tie_N12_a) (tie_N12_z := tie_N12_d) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_a) (tie_N23_z := tie_N23_d) (tie_F_yxxx := tie_F_afff) (tie_F_xyyy := tie_F_faaa) (tie_F_yzzz := tie_F_addd) (tie_pbB_z := tie_pbB_d) W

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_fccc tie_F_cfff tie_pbF_c in
/-- the sixth-power tie `f^6 ~ b^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(f, b, c)` -/
theorem shell_SF_f_b (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri b b (tri b b (tri b b W))) :=
  Tristar3.tie_SF_x_y (x := f) (y := b) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_c) (tie_F_zxxx := tie_F_cfff) (tie_F_zyyy := tie_F_cbbb) (tie_F_xzzz := tie_F_fccc) (tie_pbF_z := tie_pbF_c) W

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_bccc tie_F_bfff tie_pbB_c in
/-- the sixth-power tie `f^6 ~ b^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(f, b, c)` -/
theorem shell_SB_f_b (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W b b) b b) b b) :=
  Tristar3.tie_SB_x_y (x := f) (y := b) (z := c)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_y := tie_N12_b) (tie_N12_z := tie_N12_c) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_b) (tie_N23_z := tie_N23_c) (tie_F_yxxx := tie_F_bfff) (tie_F_xyyy := tie_F_fbbb) (tie_F_yzzz := tie_F_bccc) (tie_pbB_z := tie_pbB_c) W

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_bccc tie_F_bfff tie_pbF_b in
/-- the sixth-power tie `f^6 ~ c^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(f, c, b)` -/
theorem shell_SF_f_c (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri c c (tri c c (tri c c W))) :=
  Tristar3.tie_SF_x_y (x := f) (y := c) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_b) (tie_F_zxxx := tie_F_bfff) (tie_F_zyyy := tie_F_bccc) (tie_F_xzzz := tie_F_fbbb) (tie_pbF_z := tie_pbF_b) W

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_fccc tie_F_cfff tie_pbB_b in
/-- the sixth-power tie `f^6 ~ c^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(f, c, b)` -/
theorem shell_SB_f_c (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W c c) c c) c c) :=
  Tristar3.tie_SB_x_y (x := f) (y := c) (z := b)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_y := tie_N12_c) (tie_N12_z := tie_N12_b) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_c) (tie_N23_z := tie_N23_b) (tie_F_yxxx := tie_F_cfff) (tie_F_xyyy := tie_F_fccc) (tie_F_yzzz := tie_F_cbbb) (tie_pbB_z := tie_pbB_b) W

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_addd tie_F_afff tie_pbF_a in
/-- the sixth-power tie `f^6 ~ d^6` in front of every word: the kernel's `tie_SF_x_y` at the frame `(f, d, a)` -/
theorem shell_SF_f_d (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri d d (tri d d (tri d d W))) :=
  Tristar3.tie_SF_x_y (x := f) (y := d) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_a) (tie_F_zxxx := tie_F_afff) (tie_F_zyyy := tie_F_addd) (tie_F_xzzz := tie_F_faaa) (tie_pbF_z := tie_pbF_a) W

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_fddd tie_F_dfff tie_pbB_a in
/-- the sixth-power tie `f^6 ~ d^6` behind every word: the kernel's `tie_SB_x_y` at the frame `(f, d, a)` -/
theorem shell_SB_f_d (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W d d) d d) d d) :=
  Tristar3.tie_SB_x_y (x := f) (y := d) (z := a)
    (tie_refl := tie_refl) (tie_meet := tie_meet) (tie_cong := tie_cong) (tie_N12_x := tie_N12_f) (tie_N12_y := tie_N12_d) (tie_N12_z := tie_N12_a) (tie_N23_x := tie_N23_f) (tie_N23_y := tie_N23_d) (tie_N23_z := tie_N23_a) (tie_F_yxxx := tie_F_dfff) (tie_F_xyyy := tie_F_fddd) (tie_F_yzzz := tie_F_daaa) (tie_pbB_z := tie_pbB_a) W

/-! ## Part 2: at each ordered far pair, through each crossing load -/

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_eaaa tie_F_ebbb tie_F_fbbb tie_F_fccc tie_F_beee tie_F_bfff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `a^6 ~ c^6` in front of every word, at the far pair `(a, c)`: the meet of `shell_SF_b_a` and `shell_SF_b_c` through the crossing load `b` -/
theorem shell_SF_a_c_b (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri c c (tri c c (tri c c W))) :=
  tie_meet (shell_SF_b_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_beee tie_pbF_e W) (shell_SF_b_c tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_bfff tie_pbF_f W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_baaa tie_F_abbb tie_F_cbbb tie_F_bccc tie_F_aeee tie_F_cfff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `a^6 ~ c^6` behind every word, at the far pair `(a, c)`: the meet of `shell_SB_b_a` and `shell_SB_b_c` through the crossing load `b` -/
theorem shell_SB_a_c_b (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W c c) c c) c c) :=
  tie_meet (shell_SB_b_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_aeee tie_pbB_e W) (shell_SB_b_c tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_cfff tie_pbB_f W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_faaa tie_F_eccc tie_F_eddd tie_F_fddd tie_F_deee tie_F_dfff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `a^6 ~ c^6` in front of every word, at the far pair `(a, c)`: the meet of `shell_SF_d_a` and `shell_SF_d_c` through the crossing load `d` -/
theorem shell_SF_a_c_d (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri c c (tri c c (tri c c W))) :=
  tie_meet (shell_SF_d_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_dfff tie_pbF_f W) (shell_SF_d_c tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_deee tie_pbF_e W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_daaa tie_F_dccc tie_F_addd tie_F_cddd tie_F_ceee tie_F_afff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `a^6 ~ c^6` behind every word, at the far pair `(a, c)`: the meet of `shell_SB_d_a` and `shell_SB_d_c` through the crossing load `d` -/
theorem shell_SB_a_c_d (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W c c) c c) c c) :=
  tie_meet (shell_SB_d_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_afff tie_pbB_f W) (shell_SB_d_c tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_ceee tie_pbB_e W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa tie_F_ebbb tie_F_dccc tie_F_eddd tie_F_beee tie_F_deee tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `a^6 ~ c^6` in front of every word, at the far pair `(a, c)`: the meet of `shell_SF_e_a` and `shell_SF_e_c` through the crossing load `e` -/
theorem shell_SF_a_c_e (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri c c (tri c c (tri c c W))) :=
  tie_meet (shell_SF_e_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_ebbb tie_F_beee tie_pbF_b W) (shell_SF_e_c tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_eddd tie_F_deee tie_pbF_d W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_eaaa tie_F_abbb tie_F_eccc tie_F_cddd tie_F_aeee tie_F_ceee tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `a^6 ~ c^6` behind every word, at the far pair `(a, c)`: the meet of `shell_SB_e_a` and `shell_SB_e_c` through the crossing load `e` -/
theorem shell_SB_a_c_e (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W c c) c c) c c) :=
  tie_meet (shell_SB_e_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_abbb tie_F_aeee tie_pbB_b W) (shell_SB_e_c tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_cddd tie_F_ceee tie_pbB_d W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa tie_F_fbbb tie_F_bccc tie_F_fddd tie_F_bfff tie_F_dfff tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `a^6 ~ c^6` in front of every word, at the far pair `(a, c)`: the meet of `shell_SF_f_a` and `shell_SF_f_c` through the crossing load `f` -/
theorem shell_SF_a_c_f (W : Word) :
    R (tri a a (tri a a (tri a a W)))
      (tri c c (tri c c (tri c c W))) :=
  tie_meet (shell_SF_f_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_fddd tie_F_dfff tie_pbF_d W) (shell_SF_f_c tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_bccc tie_F_bfff tie_pbF_b W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_faaa tie_F_cbbb tie_F_fccc tie_F_addd tie_F_afff tie_F_cfff tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `a^6 ~ c^6` behind every word, at the far pair `(a, c)`: the meet of `shell_SB_f_a` and `shell_SB_f_c` through the crossing load `f` -/
theorem shell_SB_a_c_f (W : Word) :
    R (tri (tri (tri W a a) a a) a a)
      (tri (tri (tri W c c) c c) c c) :=
  tie_meet (shell_SB_f_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_addd tie_F_afff tie_pbB_d W) (shell_SB_f_c tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_fccc tie_F_cfff tie_pbB_b W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_faaa tie_F_ebbb tie_F_fddd tie_F_aeee tie_F_afff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `b^6 ~ d^6` in front of every word, at the far pair `(b, d)`: the meet of `shell_SF_a_b` and `shell_SF_a_d` through the crossing load `a` -/
theorem shell_SF_b_d_a (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri d d (tri d d (tri d d W))) :=
  tie_meet (shell_SF_a_b tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_aeee tie_pbF_e W) (shell_SF_a_d tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_afff tie_pbF_f W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_daaa tie_F_abbb tie_F_addd tie_F_beee tie_F_dfff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `b^6 ~ d^6` behind every word, at the far pair `(b, d)`: the meet of `shell_SB_a_b` and `shell_SB_a_d` through the crossing load `a` -/
theorem shell_SB_b_d_a (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W d d) d d) d d) :=
  tie_meet (shell_SB_a_b tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_beee tie_pbB_e W) (shell_SB_a_d tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_dfff tie_pbB_f W)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fbbb tie_F_eccc tie_F_fccc tie_F_eddd tie_F_ceee tie_F_cfff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `b^6 ~ d^6` in front of every word, at the far pair `(b, d)`: the meet of `shell_SF_c_b` and `shell_SF_c_d` through the crossing load `c` -/
theorem shell_SF_b_d_c (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri d d (tri d d (tri d d W))) :=
  tie_meet (shell_SF_c_b tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_cfff tie_pbF_f W) (shell_SF_c_d tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_ceee tie_pbF_e W)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_cbbb tie_F_bccc tie_F_dccc tie_F_cddd tie_F_deee tie_F_bfff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `b^6 ~ d^6` behind every word, at the far pair `(b, d)`: the meet of `shell_SB_c_b` and `shell_SB_c_d` through the crossing load `c` -/
theorem shell_SB_b_d_c (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W d d) d d) d d) :=
  tie_meet (shell_SB_c_b tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_bfff tie_pbB_f W) (shell_SB_c_d tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_deee tie_pbB_e W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_eaaa tie_F_abbb tie_F_eccc tie_F_cddd tie_F_aeee tie_F_ceee tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `b^6 ~ d^6` in front of every word, at the far pair `(b, d)`: the meet of `shell_SF_e_b` and `shell_SF_e_d` through the crossing load `e` -/
theorem shell_SF_b_d_e (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri d d (tri d d (tri d d W))) :=
  tie_meet (shell_SF_e_b tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_abbb tie_F_aeee tie_pbF_a W) (shell_SF_e_d tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_cddd tie_F_ceee tie_pbF_c W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa tie_F_ebbb tie_F_dccc tie_F_eddd tie_F_beee tie_F_deee tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `b^6 ~ d^6` behind every word, at the far pair `(b, d)`: the meet of `shell_SB_e_b` and `shell_SB_e_d` through the crossing load `e` -/
theorem shell_SB_b_d_e (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W d d) d d) d d) :=
  tie_meet (shell_SB_e_b tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_ebbb tie_F_beee tie_pbB_a W) (shell_SB_e_d tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_eddd tie_F_deee tie_pbB_c W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_faaa tie_F_cbbb tie_F_fccc tie_F_addd tie_F_afff tie_F_cfff tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `b^6 ~ d^6` in front of every word, at the far pair `(b, d)`: the meet of `shell_SF_f_b` and `shell_SF_f_d` through the crossing load `f` -/
theorem shell_SF_b_d_f (W : Word) :
    R (tri b b (tri b b (tri b b W)))
      (tri d d (tri d d (tri d d W))) :=
  tie_meet (shell_SF_f_b tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_fccc tie_F_cfff tie_pbF_c W) (shell_SF_f_d tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_addd tie_F_afff tie_pbF_a W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa tie_F_fbbb tie_F_bccc tie_F_fddd tie_F_bfff tie_F_dfff tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `b^6 ~ d^6` behind every word, at the far pair `(b, d)`: the meet of `shell_SB_f_b` and `shell_SB_f_d` through the crossing load `f` -/
theorem shell_SB_b_d_f (W : Word) :
    R (tri (tri (tri W b b) b b) b b)
      (tri (tri (tri W d d) d d) d d) :=
  tie_meet (shell_SB_f_b tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_bccc tie_F_bfff tie_pbB_c W) (shell_SB_f_d tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_fddd tie_F_dfff tie_pbB_a W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_eaaa tie_F_ebbb tie_F_fbbb tie_F_fccc tie_F_beee tie_F_bfff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `c^6 ~ a^6` in front of every word, at the far pair `(c, a)`: the meet of `shell_SF_b_c` and `shell_SF_b_a` through the crossing load `b` -/
theorem shell_SF_c_a_b (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri a a (tri a a (tri a a W))) :=
  tie_meet (shell_SF_b_c tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_bfff tie_pbF_f W) (shell_SF_b_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_beee tie_pbF_e W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_baaa tie_F_abbb tie_F_cbbb tie_F_bccc tie_F_aeee tie_F_cfff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `c^6 ~ a^6` behind every word, at the far pair `(c, a)`: the meet of `shell_SB_b_c` and `shell_SB_b_a` through the crossing load `b` -/
theorem shell_SB_c_a_b (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W a a) a a) a a) :=
  tie_meet (shell_SB_b_c tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_cfff tie_pbB_f W) (shell_SB_b_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_aeee tie_pbB_e W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_faaa tie_F_eccc tie_F_eddd tie_F_fddd tie_F_deee tie_F_dfff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `c^6 ~ a^6` in front of every word, at the far pair `(c, a)`: the meet of `shell_SF_d_c` and `shell_SF_d_a` through the crossing load `d` -/
theorem shell_SF_c_a_d (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri a a (tri a a (tri a a W))) :=
  tie_meet (shell_SF_d_c tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_deee tie_pbF_e W) (shell_SF_d_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_dfff tie_pbF_f W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_daaa tie_F_dccc tie_F_addd tie_F_cddd tie_F_ceee tie_F_afff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `c^6 ~ a^6` behind every word, at the far pair `(c, a)`: the meet of `shell_SB_d_c` and `shell_SB_d_a` through the crossing load `d` -/
theorem shell_SB_c_a_d (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W a a) a a) a a) :=
  tie_meet (shell_SB_d_c tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_ceee tie_pbB_e W) (shell_SB_d_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_afff tie_pbB_f W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa tie_F_ebbb tie_F_dccc tie_F_eddd tie_F_beee tie_F_deee tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `c^6 ~ a^6` in front of every word, at the far pair `(c, a)`: the meet of `shell_SF_e_c` and `shell_SF_e_a` through the crossing load `e` -/
theorem shell_SF_c_a_e (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri a a (tri a a (tri a a W))) :=
  tie_meet (shell_SF_e_c tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_eddd tie_F_deee tie_pbF_d W) (shell_SF_e_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_ebbb tie_F_beee tie_pbF_b W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_eaaa tie_F_abbb tie_F_eccc tie_F_cddd tie_F_aeee tie_F_ceee tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `c^6 ~ a^6` behind every word, at the far pair `(c, a)`: the meet of `shell_SB_e_c` and `shell_SB_e_a` through the crossing load `e` -/
theorem shell_SB_c_a_e (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W a a) a a) a a) :=
  tie_meet (shell_SB_e_c tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_cddd tie_F_ceee tie_pbB_d W) (shell_SB_e_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_abbb tie_F_aeee tie_pbB_b W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa tie_F_fbbb tie_F_bccc tie_F_fddd tie_F_bfff tie_F_dfff tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `c^6 ~ a^6` in front of every word, at the far pair `(c, a)`: the meet of `shell_SF_f_c` and `shell_SF_f_a` through the crossing load `f` -/
theorem shell_SF_c_a_f (W : Word) :
    R (tri c c (tri c c (tri c c W)))
      (tri a a (tri a a (tri a a W))) :=
  tie_meet (shell_SF_f_c tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_bccc tie_F_bfff tie_pbF_b W) (shell_SF_f_a tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_fddd tie_F_dfff tie_pbF_d W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_faaa tie_F_cbbb tie_F_fccc tie_F_addd tie_F_afff tie_F_cfff tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `c^6 ~ a^6` behind every word, at the far pair `(c, a)`: the meet of `shell_SB_f_c` and `shell_SB_f_a` through the crossing load `f` -/
theorem shell_SB_c_a_f (W : Word) :
    R (tri (tri (tri W c c) c c) c c)
      (tri (tri (tri W a a) a a) a a) :=
  tie_meet (shell_SB_f_c tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_fccc tie_F_cfff tie_pbB_b W) (shell_SB_f_a tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_addd tie_F_afff tie_pbB_d W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_faaa tie_F_ebbb tie_F_fddd tie_F_aeee tie_F_afff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `d^6 ~ b^6` in front of every word, at the far pair `(d, b)`: the meet of `shell_SF_a_d` and `shell_SF_a_b` through the crossing load `a` -/
theorem shell_SF_d_b_a (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri b b (tri b b (tri b b W))) :=
  tie_meet (shell_SF_a_d tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_afff tie_pbF_f W) (shell_SF_a_b tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_aeee tie_pbF_e W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_daaa tie_F_abbb tie_F_addd tie_F_beee tie_F_dfff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `d^6 ~ b^6` behind every word, at the far pair `(d, b)`: the meet of `shell_SB_a_d` and `shell_SB_a_b` through the crossing load `a` -/
theorem shell_SB_d_b_a (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W b b) b b) b b) :=
  tie_meet (shell_SB_a_d tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_dfff tie_pbB_f W) (shell_SB_a_b tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_beee tie_pbB_e W)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fbbb tie_F_eccc tie_F_fccc tie_F_eddd tie_F_ceee tie_F_cfff tie_pbF_e tie_pbF_f in
/-- the sixth-power tie `d^6 ~ b^6` in front of every word, at the far pair `(d, b)`: the meet of `shell_SF_c_d` and `shell_SF_c_b` through the crossing load `c` -/
theorem shell_SF_d_b_c (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri b b (tri b b (tri b b W))) :=
  tie_meet (shell_SF_c_d tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_ceee tie_pbF_e W) (shell_SF_c_b tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_cfff tie_pbF_f W)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_cbbb tie_F_bccc tie_F_dccc tie_F_cddd tie_F_deee tie_F_bfff tie_pbB_e tie_pbB_f in
/-- the sixth-power tie `d^6 ~ b^6` behind every word, at the far pair `(d, b)`: the meet of `shell_SB_c_d` and `shell_SB_c_b` through the crossing load `c` -/
theorem shell_SB_d_b_c (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W b b) b b) b b) :=
  tie_meet (shell_SB_c_d tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_deee tie_pbB_e W) (shell_SB_c_b tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_bfff tie_pbB_f W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_eaaa tie_F_abbb tie_F_eccc tie_F_cddd tie_F_aeee tie_F_ceee tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `d^6 ~ b^6` in front of every word, at the far pair `(d, b)`: the meet of `shell_SF_e_d` and `shell_SF_e_b` through the crossing load `e` -/
theorem shell_SF_d_b_e (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri b b (tri b b (tri b b W))) :=
  tie_meet (shell_SF_e_d tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_cddd tie_F_ceee tie_pbF_c W) (shell_SF_e_b tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_abbb tie_F_aeee tie_pbF_a W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_F_baaa tie_F_ebbb tie_F_dccc tie_F_eddd tie_F_beee tie_F_deee tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `d^6 ~ b^6` behind every word, at the far pair `(d, b)`: the meet of `shell_SB_e_d` and `shell_SB_e_b` through the crossing load `e` -/
theorem shell_SB_d_b_e (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W b b) b b) b b) :=
  tie_meet (shell_SB_e_d tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_eddd tie_F_deee tie_pbB_c W) (shell_SB_e_b tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_ebbb tie_F_beee tie_pbB_a W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_faaa tie_F_cbbb tie_F_fccc tie_F_addd tie_F_afff tie_F_cfff tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `d^6 ~ b^6` in front of every word, at the far pair `(d, b)`: the meet of `shell_SF_f_d` and `shell_SF_f_b` through the crossing load `f` -/
theorem shell_SF_d_b_f (W : Word) :
    R (tri d d (tri d d (tri d d W)))
      (tri b b (tri b b (tri b b W))) :=
  tie_meet (shell_SF_f_d tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_addd tie_F_afff tie_pbF_a W) (shell_SF_f_b tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_fccc tie_F_cfff tie_pbF_c W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_d tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_d tie_N23_f tie_F_daaa tie_F_fbbb tie_F_bccc tie_F_fddd tie_F_bfff tie_F_dfff tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `d^6 ~ b^6` behind every word, at the far pair `(d, b)`: the meet of `shell_SB_f_d` and `shell_SB_f_b` through the crossing load `f` -/
theorem shell_SB_d_b_f (W : Word) :
    R (tri (tri (tri W d d) d d) d d)
      (tri (tri (tri W b b) b b) b b) :=
  tie_meet (shell_SB_f_d tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_fddd tie_F_dfff tie_pbB_a W) (shell_SB_f_b tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_bccc tie_F_bfff tie_pbB_c W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_daaa tie_F_abbb tie_F_addd tie_F_beee tie_F_dfff tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `e^6 ~ f^6` in front of every word, at the far pair `(e, f)`: the meet of `shell_SF_a_e` and `shell_SF_a_f` through the crossing load `a` -/
theorem shell_SF_e_f_a (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri f f (tri f f (tri f f W))) :=
  tie_meet (shell_SF_a_e tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_beee tie_pbF_b W) (shell_SF_a_f tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_dfff tie_pbF_d W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_faaa tie_F_ebbb tie_F_fddd tie_F_aeee tie_F_afff tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `e^6 ~ f^6` behind every word, at the far pair `(e, f)`: the meet of `shell_SB_a_e` and `shell_SB_a_f` through the crossing load `a` -/
theorem shell_SB_e_f_a (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W f f) f f) f f) :=
  tie_meet (shell_SB_a_e tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_aeee tie_pbB_b W) (shell_SB_a_f tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_afff tie_pbB_d W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_baaa tie_F_abbb tie_F_cbbb tie_F_bccc tie_F_aeee tie_F_cfff tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `e^6 ~ f^6` in front of every word, at the far pair `(e, f)`: the meet of `shell_SF_b_e` and `shell_SF_b_f` through the crossing load `b` -/
theorem shell_SF_e_f_b (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri f f (tri f f (tri f f W))) :=
  tie_meet (shell_SF_b_e tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_aeee tie_pbF_a W) (shell_SF_b_f tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_cfff tie_pbF_c W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_eaaa tie_F_ebbb tie_F_fbbb tie_F_fccc tie_F_beee tie_F_bfff tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `e^6 ~ f^6` behind every word, at the far pair `(e, f)`: the meet of `shell_SB_b_e` and `shell_SB_b_f` through the crossing load `b` -/
theorem shell_SB_e_f_b (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W f f) f f) f f) :=
  tie_meet (shell_SB_b_e tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_beee tie_pbB_a W) (shell_SB_b_f tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_bfff tie_pbB_c W)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_cbbb tie_F_bccc tie_F_dccc tie_F_cddd tie_F_deee tie_F_bfff tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `e^6 ~ f^6` in front of every word, at the far pair `(e, f)`: the meet of `shell_SF_c_e` and `shell_SF_c_f` through the crossing load `c` -/
theorem shell_SF_e_f_c (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri f f (tri f f (tri f f W))) :=
  tie_meet (shell_SF_c_e tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_deee tie_pbF_d W) (shell_SF_c_f tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_bfff tie_pbF_b W)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fbbb tie_F_eccc tie_F_fccc tie_F_eddd tie_F_ceee tie_F_cfff tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `e^6 ~ f^6` behind every word, at the far pair `(e, f)`: the meet of `shell_SB_c_e` and `shell_SB_c_f` through the crossing load `c` -/
theorem shell_SB_e_f_c (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W f f) f f) f f) :=
  tie_meet (shell_SB_c_e tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_ceee tie_pbB_d W) (shell_SB_c_f tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_cfff tie_pbB_b W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_daaa tie_F_dccc tie_F_addd tie_F_cddd tie_F_ceee tie_F_afff tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `e^6 ~ f^6` in front of every word, at the far pair `(e, f)`: the meet of `shell_SF_d_e` and `shell_SF_d_f` through the crossing load `d` -/
theorem shell_SF_e_f_d (W : Word) :
    R (tri e e (tri e e (tri e e W)))
      (tri f f (tri f f (tri f f W))) :=
  tie_meet (shell_SF_d_e tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_ceee tie_pbF_c W) (shell_SF_d_f tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_afff tie_pbF_a W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_faaa tie_F_eccc tie_F_eddd tie_F_fddd tie_F_deee tie_F_dfff tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `e^6 ~ f^6` behind every word, at the far pair `(e, f)`: the meet of `shell_SB_d_e` and `shell_SB_d_f` through the crossing load `d` -/
theorem shell_SB_e_f_d (W : Word) :
    R (tri (tri (tri W e e) e e) e e)
      (tri (tri (tri W f f) f f) f f) :=
  tie_meet (shell_SB_d_e tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_deee tie_pbB_c W) (shell_SB_d_f tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_dfff tie_pbB_a W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_baaa tie_F_daaa tie_F_abbb tie_F_addd tie_F_beee tie_F_dfff tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `f^6 ~ e^6` in front of every word, at the far pair `(f, e)`: the meet of `shell_SF_a_f` and `shell_SF_a_e` through the crossing load `a` -/
theorem shell_SF_f_e_a (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri e e (tri e e (tri e e W))) :=
  tie_meet (shell_SF_a_f tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_dfff tie_pbF_d W) (shell_SF_a_e tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_beee tie_pbF_b W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_d tie_N23_e tie_N23_f tie_F_eaaa tie_F_faaa tie_F_ebbb tie_F_fddd tie_F_aeee tie_F_afff tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `f^6 ~ e^6` behind every word, at the far pair `(f, e)`: the meet of `shell_SB_a_f` and `shell_SB_a_e` through the crossing load `a` -/
theorem shell_SB_f_e_a (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W e e) e e) e e) :=
  tie_meet (shell_SB_a_f tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_afff tie_pbB_d W) (shell_SB_a_e tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_aeee tie_pbB_b W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_baaa tie_F_abbb tie_F_cbbb tie_F_bccc tie_F_aeee tie_F_cfff tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `f^6 ~ e^6` in front of every word, at the far pair `(f, e)`: the meet of `shell_SF_b_f` and `shell_SF_b_e` through the crossing load `b` -/
theorem shell_SF_f_e_b (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri e e (tri e e (tri e e W))) :=
  tie_meet (shell_SF_b_f tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_cfff tie_pbF_c W) (shell_SF_b_e tie_refl tie_meet tie_cong tie_N23_a tie_N23_b tie_N23_e tie_F_baaa tie_F_abbb tie_F_aeee tie_pbF_a W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_c tie_N12_e tie_N12_f tie_N23_a tie_N23_b tie_N23_c tie_N23_e tie_N23_f tie_F_eaaa tie_F_ebbb tie_F_fbbb tie_F_fccc tie_F_beee tie_F_bfff tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `f^6 ~ e^6` behind every word, at the far pair `(f, e)`: the meet of `shell_SB_b_f` and `shell_SB_b_e` through the crossing load `b` -/
theorem shell_SB_f_e_b (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W e e) e e) e e) :=
  tie_meet (shell_SB_b_f tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_bfff tie_pbB_c W) (shell_SB_b_e tie_refl tie_meet tie_cong tie_N12_a tie_N12_b tie_N12_e tie_N23_a tie_N23_b tie_N23_e tie_F_eaaa tie_F_ebbb tie_F_beee tie_pbB_a W)

include tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_cbbb tie_F_bccc tie_F_dccc tie_F_cddd tie_F_deee tie_F_bfff tie_pbF_b tie_pbF_d in
/-- the sixth-power tie `f^6 ~ e^6` in front of every word, at the far pair `(f, e)`: the meet of `shell_SF_c_f` and `shell_SF_c_e` through the crossing load `c` -/
theorem shell_SF_f_e_c (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri e e (tri e e (tri e e W))) :=
  tie_meet (shell_SF_c_f tie_refl tie_meet tie_cong tie_N23_b tie_N23_c tie_N23_f tie_F_cbbb tie_F_bccc tie_F_bfff tie_pbF_b W) (shell_SF_c_e tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_deee tie_pbF_d W)

include tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_b tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_fbbb tie_F_eccc tie_F_fccc tie_F_eddd tie_F_ceee tie_F_cfff tie_pbB_b tie_pbB_d in
/-- the sixth-power tie `f^6 ~ e^6` behind every word, at the far pair `(f, e)`: the meet of `shell_SB_c_f` and `shell_SB_c_e` through the crossing load `c` -/
theorem shell_SB_f_e_c (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W e e) e e) e e) :=
  tie_meet (shell_SB_c_f tie_refl tie_meet tie_cong tie_N12_b tie_N12_c tie_N12_f tie_N23_b tie_N23_c tie_N23_f tie_F_fbbb tie_F_fccc tie_F_cfff tie_pbB_b W) (shell_SB_c_e tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_ceee tie_pbB_d W)

include tie_refl tie_meet tie_cong tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_daaa tie_F_dccc tie_F_addd tie_F_cddd tie_F_ceee tie_F_afff tie_pbF_a tie_pbF_c in
/-- the sixth-power tie `f^6 ~ e^6` in front of every word, at the far pair `(f, e)`: the meet of `shell_SF_d_f` and `shell_SF_d_e` through the crossing load `d` -/
theorem shell_SF_f_e_d (W : Word) :
    R (tri f f (tri f f (tri f f W)))
      (tri e e (tri e e (tri e e W))) :=
  tie_meet (shell_SF_d_f tie_refl tie_meet tie_cong tie_N23_a tie_N23_d tie_N23_f tie_F_daaa tie_F_addd tie_F_afff tie_pbF_a W) (shell_SF_d_e tie_refl tie_meet tie_cong tie_N23_c tie_N23_d tie_N23_e tie_F_dccc tie_F_cddd tie_F_ceee tie_pbF_c W)

include tie_refl tie_meet tie_cong tie_N12_a tie_N12_c tie_N12_d tie_N12_e tie_N12_f tie_N23_a tie_N23_c tie_N23_d tie_N23_e tie_N23_f tie_F_faaa tie_F_eccc tie_F_eddd tie_F_fddd tie_F_deee tie_F_dfff tie_pbB_a tie_pbB_c in
/-- the sixth-power tie `f^6 ~ e^6` behind every word, at the far pair `(f, e)`: the meet of `shell_SB_d_f` and `shell_SB_d_e` through the crossing load `d` -/
theorem shell_SB_f_e_d (W : Word) :
    R (tri (tri (tri W f f) f f) f f)
      (tri (tri (tri W e e) e e) e e) :=
  tie_meet (shell_SB_d_f tie_refl tie_meet tie_cong tie_N12_a tie_N12_d tie_N12_f tie_N23_a tie_N23_d tie_N23_f tie_F_faaa tie_F_fddd tie_F_dfff tie_pbB_a W) (shell_SB_d_e tie_refl tie_meet tie_cong tie_N12_c tie_N12_d tie_N12_e tie_N23_c tie_N23_d tie_N23_e tie_F_eccc tie_F_eddd tie_F_deee tie_pbB_c W)
end

end Tristar3.ShellLaw
