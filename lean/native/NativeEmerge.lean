module

prelude
public import Q6Frame5

/-!
# The law at the level of the fifth powers, from the law, with no rule of a copy

The block below holds the 21 rules of the law at a frame of three words, and no relation of a copy: the law's
self-similarity, read off the law by instantiation.

**Part 1.** Each of the eighteen rules that name the frame is stated here at the frame `(x^5, y^5, z^5)`, with
`a^5 = [a a [a a a]]`, at bare words, and is a theorem of the 21 rules at `(x, y, z)`: the kernel's own chain carries
it (`lv5F_*`, `nest12_*5`, `nest23_*5`, `pbF5_*`, `pbB5_*`). The three rules of the tie name no frame. So the law at
the level is a theorem of the law (`law5_*`), and every theorem of the kernel holds at the level by one application.

**Part 2.** The same eighteen at the frame `(x^25, y^25, z^25)` (`law25_*`). No chain is written: each is its theorem
of part 1 with the frame set to the fifth powers and each rule set to its theorem of part 1. The step applies to its
own output. A pull-back is a statement with a premise, and it is carried like the others.

**Part 3.** The twist of a theorem is the theorem at the twisted frame: the 21 rules at `(x, z, y)` are the 21 rules,
so `law5_F_yx` read there is `law5_F_zx` (`twist_law5_F_yx`), with no rule of a twist.

What is not read off the law: a premise carried along `a -> a^5` (from `R u v`, the tie of the copies of `u` and `v`).
No theorem here or in the kernel states it.

Written by `gen_emerge.py`.
Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom, no tactic.
-/

public section

namespace Tristar3.Emerge

variable {Word : Type} {tri : Word → Word → Word → Word}

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the rule `tie_N12_x` at the frame of the fifth powers: the kernel's `nest12_x5` -/
theorem law5_N12_x (a b d e : Word) :
    R (tri (tri a b (tri x x (tri x x x))) d e) (tri a (tri b (tri x x (tri x x x)) d) e) :=
  Tristar3.nest12_x5 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x a b d e

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the rule `tie_N12_y` at the frame of the fifth powers: the kernel's `nest12_y5` -/
theorem law5_N12_y (a b d e : Word) :
    R (tri (tri a b (tri y y (tri y y y))) d e) (tri a (tri b (tri y y (tri y y y)) d) e) :=
  Tristar3.nest12_y5 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the rule `tie_N12_z` at the frame of the fifth powers: the kernel's `nest12_z5` -/
theorem law5_N12_z (a b d e : Word) :
    R (tri (tri a b (tri z z (tri z z z))) d e) (tri a (tri b (tri z z (tri z z z)) d) e) :=
  Tristar3.nest12_z5 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z a b d e

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the rule `tie_N23_x` at the frame of the fifth powers: the kernel's `nest23_x5` -/
theorem law5_N23_x (a b d e : Word) :
    R (tri a (tri b (tri x x (tri x x x)) d) e) (tri a b (tri (tri x x (tri x x x)) d e)) :=
  Tristar3.nest23_x5 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x a b d e

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the rule `tie_N23_y` at the frame of the fifth powers: the kernel's `nest23_y5` -/
theorem law5_N23_y (a b d e : Word) :
    R (tri a (tri b (tri y y (tri y y y)) d) e) (tri a b (tri (tri y y (tri y y y)) d e)) :=
  Tristar3.nest23_y5 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the rule `tie_N23_z` at the frame of the fifth powers: the kernel's `nest23_z5` -/
theorem law5_N23_z (a b d e : Word) :
    R (tri a (tri b (tri z z (tri z z z)) d) e) (tri a b (tri (tri z z (tri z z z)) d e)) :=
  Tristar3.nest23_z5 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z a b d e

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the rule `tie_F_yxxx` at the frame of the fifth powers: the kernel's `lv5F_yx` -/
theorem law5_F_yx (w : Word) :
    R (tri (tri y y (tri y y y)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) w)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri z z (tri z z z)) w)) :=
  Tristar3.lv5F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the rule `tie_F_zxxx` at the frame of the fifth powers: the kernel's `lv5F_zx` -/
theorem law5_F_zx (w : Word) :
    R (tri (tri z z (tri z z z)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) w)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri y y (tri y y y)) w)) :=
  Tristar3.lv5F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the rule `tie_F_xyyy` at the frame of the fifth powers: the kernel's `lv5F_xy` -/
theorem law5_F_xy (w : Word) :
    R (tri (tri x x (tri x x x)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) w)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri z z (tri z z z)) w)) :=
  Tristar3.lv5F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the rule `tie_F_zyyy` at the frame of the fifth powers: the kernel's `lv5F_zy` -/
theorem law5_F_zy (w : Word) :
    R (tri (tri z z (tri z z z)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) w)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri x x (tri x x x)) w)) :=
  Tristar3.lv5F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the rule `tie_F_xzzz` at the frame of the fifth powers: the kernel's `lv5F_xz` -/
theorem law5_F_xz (w : Word) :
    R (tri (tri x x (tri x x x)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) w)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri y y (tri y y y)) w)) :=
  Tristar3.lv5F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the rule `tie_F_yzzz` at the frame of the fifth powers: the kernel's `lv5F_yz` -/
theorem law5_F_yz (w : Word) :
    R (tri (tri y y (tri y y y)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) w)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri x x (tri x x x)) w)) :=
  Tristar3.lv5F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz w

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x in
/-- the rule `tie_pbF_x` at the frame of the fifth powers: the kernel's `pbF5_x` -/
theorem law5_pbF_x {u v : Word} (h : R (tri (tri x x (tri x x x)) (tri x x (tri x x x)) u) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) v)) :
    R u v :=
  Tristar3.pbF5_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x h

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y in
/-- the rule `tie_pbF_y` at the frame of the fifth powers: the kernel's `pbF5_y` -/
theorem law5_pbF_y {u v : Word} (h : R (tri (tri y y (tri y y y)) (tri y y (tri y y y)) u) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) v)) :
    R u v :=
  Tristar3.pbF5_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y h

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z in
/-- the rule `tie_pbF_z` at the frame of the fifth powers: the kernel's `pbF5_z` -/
theorem law5_pbF_z {u v : Word} (h : R (tri (tri z z (tri z z z)) (tri z z (tri z z z)) u) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) v)) :
    R u v :=
  Tristar3.pbF5_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z h

include tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x in
/-- the rule `tie_pbB_x` at the frame of the fifth powers: the kernel's `pbB5_x` -/
theorem law5_pbB_x {u v : Word} (h : R (tri u (tri x x (tri x x x)) (tri x x (tri x x x))) (tri v (tri x x (tri x x x)) (tri x x (tri x x x)))) :
    R u v :=
  Tristar3.pbB5_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x h

include tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y in
/-- the rule `tie_pbB_y` at the frame of the fifth powers: the kernel's `pbB5_y` -/
theorem law5_pbB_y {u v : Word} (h : R (tri u (tri y y (tri y y y)) (tri y y (tri y y y))) (tri v (tri y y (tri y y y)) (tri y y (tri y y y)))) :
    R u v :=
  Tristar3.pbB5_y tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y h

include tie_refl tie_meet tie_N12_z tie_N23_z tie_pbB_z in
/-- the rule `tie_pbB_z` at the frame of the fifth powers: the kernel's `pbB5_z` -/
theorem law5_pbB_z {u v : Word} (h : R (tri u (tri z z (tri z z z)) (tri z z (tri z z z))) (tri v (tri z z (tri z z z)) (tri z z (tri z z z)))) :
    R u v :=
  Tristar3.pbB5_z tie_refl tie_meet tie_N12_z tie_N23_z tie_pbB_z h

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the rule `tie_N12_x` at the frame of the twenty-fifth powers: `law5_N12_x` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_N12_x (a b d e : Word) :
    R (tri (tri a b (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))) d e) (tri a (tri b (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) d) e) :=
  law5_N12_x (x := (tri x x (tri x x x)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) a b d e

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the rule `tie_N12_y` at the frame of the twenty-fifth powers: `law5_N12_y` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_N12_y (a b d e : Word) :
    R (tri (tri a b (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y))))) d e) (tri a (tri b (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) d) e) :=
  law5_N12_y (y := (tri y y (tri y y y)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the rule `tie_N12_z` at the frame of the twenty-fifth powers: `law5_N12_z` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_N12_z (a b d e : Word) :
    R (tri (tri a b (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z))))) d e) (tri a (tri b (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) d) e) :=
  law5_N12_z (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) a b d e

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the rule `tie_N23_x` at the frame of the twenty-fifth powers: `law5_N23_x` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_N23_x (a b d e : Word) :
    R (tri a (tri b (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) d) e) (tri a b (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) d e)) :=
  law5_N23_x (x := (tri x x (tri x x x)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) a b d e

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the rule `tie_N23_y` at the frame of the twenty-fifth powers: `law5_N23_y` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_N23_y (a b d e : Word) :
    R (tri a (tri b (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) d) e) (tri a b (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) d e)) :=
  law5_N23_y (y := (tri y y (tri y y y)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the rule `tie_N23_z` at the frame of the twenty-fifth powers: `law5_N23_z` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_N23_z (a b d e : Word) :
    R (tri a (tri b (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) d) e) (tri a b (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) d e)) :=
  law5_N23_z (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) a b d e

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the rule `tie_F_yxxx` at the frame of the twenty-fifth powers: `law5_F_yx` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_F_yx (w : Word) :
    R (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) w)) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) w)) :=
  law5_F_yx (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_F_yxxx := law5_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx)
    (tie_F_zxxx := law5_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the rule `tie_F_zxxx` at the frame of the twenty-fifth powers: `law5_F_zx` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_F_zx (w : Word) :
    R (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) w)) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) w)) :=
  law5_F_zx (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_F_yxxx := law5_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx)
    (tie_F_zxxx := law5_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the rule `tie_F_xyyy` at the frame of the twenty-fifth powers: `law5_F_xy` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_F_xy (w : Word) :
    R (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) w)) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) w)) :=
  law5_F_xy (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_F_xyyy := law5_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy)
    (tie_F_zyyy := law5_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the rule `tie_F_zyyy` at the frame of the twenty-fifth powers: `law5_F_zy` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_F_zy (w : Word) :
    R (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) w)) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) w)) :=
  law5_F_zy (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_F_xyyy := law5_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy)
    (tie_F_zyyy := law5_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the rule `tie_F_xzzz` at the frame of the twenty-fifth powers: `law5_F_xz` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_F_xz (w : Word) :
    R (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) w)) (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) w)) :=
  law5_F_xz (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_F_xzzz := law5_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz)
    (tie_F_yzzz := law5_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the rule `tie_F_yzzz` at the frame of the twenty-fifth powers: `law5_F_yz` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_F_yz (w : Word) :
    R (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) w)) (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) w)) :=
  law5_F_yz (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_F_xzzz := law5_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz)
    (tie_F_yzzz := law5_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x in
/-- the rule `tie_pbF_x` at the frame of the twenty-fifth powers: `law5_pbF_x` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_pbF_x {u v : Word} (h : R (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) u) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) v)) :
    R u v :=
  law5_pbF_x (x := (tri x x (tri x x x)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_pbF_x := law5_pbF_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) h

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y in
/-- the rule `tie_pbF_y` at the frame of the twenty-fifth powers: `law5_pbF_y` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_pbF_y {u v : Word} (h : R (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) u) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) v)) :
    R u v :=
  law5_pbF_y (y := (tri y y (tri y y y)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_pbF_y := law5_pbF_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) h

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z in
/-- the rule `tie_pbF_z` at the frame of the twenty-fifth powers: `law5_pbF_z` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_pbF_z {u v : Word} (h : R (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) u) (tri (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) v)) :
    R u v :=
  law5_pbF_z (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_pbF_z := law5_pbF_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) h

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_x in
/-- the rule `tie_pbB_x` at the frame of the twenty-fifth powers: `law5_pbB_x` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_pbB_x {u v : Word} (h : R (tri u (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))) (tri v (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))))) :
    R u v :=
  law5_pbB_x (x := (tri x x (tri x x x)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_N12_x := law5_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_N23_x := law5_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x)
    (tie_pbB_x := law5_pbB_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) h

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_y in
/-- the rule `tie_pbB_y` at the frame of the twenty-fifth powers: `law5_pbB_y` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_pbB_y {u v : Word} (h : R (tri u (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y))))) (tri v (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))))) :
    R u v :=
  law5_pbB_y (y := (tri y y (tri y y y)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_N12_y := law5_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_N23_y := law5_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y)
    (tie_pbB_y := law5_pbB_y tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y) h

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_z in
/-- the rule `tie_pbB_z` at the frame of the twenty-fifth powers: `law5_pbB_z` at the frame of the fifth powers, its rules the theorems above -/
theorem law25_pbB_z {u v : Word} (h : R (tri u (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z))))) (tri v (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri z z (tri z z z)))))) :
    R u v :=
  law5_pbB_z (z := (tri z z (tri z z z)))
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_N12_z := law5_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_N23_z := law5_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z)
    (tie_pbB_z := law5_pbB_z tie_refl tie_meet tie_N12_z tie_N23_z tie_pbB_z) h

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the twist at `x` of `law5_F_yx` is `law5_F_yx` at the frame `(x, z, y)`: its statement there is the statement of `law5_F_zx`, and each rule it names there is a rule of the block -/
theorem twist_law5_F_yx (w : Word) :
    R (tri (tri z z (tri z z z)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) w)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri y y (tri y y y)) w)) :=
  law5_F_yx (x := x) (y := z) (z := y)
    (tie_refl := tie_refl)
    (tie_meet := tie_meet)
    (tie_cong := tie_cong)
    (tie_N12_x := tie_N12_x)
    (tie_N12_y := tie_N12_z)
    (tie_N23_x := tie_N23_x)
    (tie_N23_y := tie_N23_z)
    (tie_N23_z := tie_N23_y)
    (tie_F_yxxx := tie_F_zxxx)
    (tie_F_zxxx := tie_F_yxxx) w

end

end Tristar3.Emerge
