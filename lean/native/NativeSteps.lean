module

prelude
public import Q6

/-!
# Steps: a property at an act from the property at its three parts

In place of an induction on the word. Each theorem takes the property at the parts as hypotheses, rule-shaped
where it is used in front of every word, and gives it at the act. One closed chain at a written word is the
step applied along that word's own writing; the closure over every written word is not stated.

| theorem | step | in place of |
|---|---|---|
| `nest12_tri`, `nest23_tri` | the nesting at `[c1 c2 c3]` from the nesting at the parts | `nest_all` (the recursor) |
| `clause_lift_front`, `clause_lift_back` | a clause at `p` gives it at `[p q r]`, at `[r q p]` | the induction on the word of M's centre clause at every word |
| `lap_passes_act` | `x^6` passes `[a b c]` when it passes `a`, `b`, `c` | `lap_central` (induction on written words) |
| `tower_act_front`, `tower_act_back`, `tower_centre_front`, `tower_centre_back` | the act and the centre of `[X X X]` from those of `X` | the closed instances of the tower at levels 1, 2, 3 |
| `two_loads_tied_third_tied` | two loads tied give the third tied to them behind a cube | the positive form of the base: three loads or one |

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The lift of nesting -/

section nestlift
variable {R : Word → Word → Prop} {c1 c2 c3 : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (n12_1 : ∀ (p q d e : Word), R (tri (tri p q c1) d e) (tri p (tri q c1 d) e))
  (n12_3 : ∀ (p q d e : Word), R (tri (tri p q c3) d e) (tri p (tri q c3 d) e))
  (n23_1 : ∀ (p q d e : Word), R (tri p (tri q c1 d) e) (tri p q (tri c1 d e)))
  (n23_2 : ∀ (p q d e : Word), R (tri p (tri q c2 d) e) (tri p q (tri c2 d e)))
  (n23_3 : ∀ (p q d e : Word), R (tri p (tri q c3 d) e) (tri p q (tri c3 d e)))

include tie_refl tie_meet tie_cong n12_1 n12_3 n23_1 n23_2 n23_3 in
theorem nest12_tri (a b d e : Word) :
    R (tri (tri a b (tri c1 c2 c3)) d e) (tri a (tri b (tri c1 c2 c3) d) e) :=
  (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_1 n23_1 a b c2 c3)) (tie_refl d) (tie_refl e))
      (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_3 n23_3 (tri a b c1) c2 d e)
      (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_1 n23_1 a b c2 (tri c3 d e))
      (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (n23_3 c1 c2 d e)))
      (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_1 a b (tri c2 c3 d) e))
      (tie_cong (tie_refl a) (tie_back tie_refl tie_meet (n23_2 b c1 c3 d)) (tie_refl e)))))))

include tie_refl tie_meet tie_cong n12_3 n23_1 n23_2 n23_3 in
theorem nest23_tri (a b d e : Word) :
    R (tri a (tri b (tri c1 c2 c3) d) e) (tri a b (tri (tri c1 c2 c3) d e)) :=
  (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (n23_2 b c1 c3 d) (tie_refl e))
      (tie_trans tie_refl tie_meet (n23_1 a b (tri c2 c3 d) e)
      (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (n23_3 c1 c2 d e))
      (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_3 n23_3 c1 c2 d e))))))

end nestlift

/-! ## The lift of a clause along the act -/

section clauselift
variable {R : Word → Word → Prop} {s t s2 t2 p q r : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (n12_p : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 p) k3 k4) (tri k1 (tri k2 p k3) k4))
  (n23_p : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 p k3) k4) (tri k1 k2 (tri p k3 k4)))

include tie_refl tie_meet tie_cong n12_p n23_p in
/-- a clause in front of `p` is the same clause in front of `[p q r]` -/
theorem clause_lift_front (cl : R (tri s t p) (tri s2 t2 p)) :
    R (tri s t (tri p q r))
      (tri s2 t2 (tri p q r)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_p n23_p s t q r))
    (tie_trans tie_refl tie_meet (tie_cong cl (tie_refl q) (tie_refl r))
    (tie_lift_x tie_refl tie_meet n12_p n23_p s2 t2 q r)))

include tie_refl tie_meet tie_cong n12_p n23_p in
/-- a clause behind `p` is the same clause behind `[r q p]` -/
theorem clause_lift_back (cl : R (tri p s t) (tri p s2 t2)) :
    R (tri (tri r q p) s t)
      (tri (tri r q p) s2 t2) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_p n23_p r q s t)
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong cl)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_p n23_p r q s2 t2))))

end clauselift

/-! ## The lap passes an act -/

section walk
variable {x : Word} {R : Word → Word → Prop} {a b c : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (p q d e : Word), R (tri (tri p q x) d e) (tri p (tri q x d) e))
  (tie_N23_x : ∀ (p q d e : Word), R (tri p (tri q x d) e) (tri p q (tri x d e)))
  (n12_a : ∀ (p q d e : Word), R (tri (tri p q a) d e) (tri p (tri q a d) e))
  (n23_a : ∀ (p q d e : Word), R (tri p (tri q a d) e) (tri p q (tri a d e)))
  (n12_c : ∀ (p q d e : Word), R (tri (tri p q c) d e) (tri p (tri q c d) e))
  (n23_c : ∀ (p q d e : Word), R (tri p (tri q c d) e) (tri p q (tri c d e)))
  (ha : R (tri x x (tri x x (tri x x a))) (tri (tri (tri a x x) x x) x x))
  (hb : R (tri x x (tri x x (tri x x b))) (tri (tri (tri b x x) x x) x x))
  (hc : R (tri x x (tri x x (tri x x c))) (tri (tri (tri c x x) x x) x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x n12_a n23_a n12_c n23_c ha hb hc in
theorem lap_passes_act :
    R (tri x x (tri x x (tri x x (tri a b c)))) (tri (tri (tri (tri a b c) x x) x x) x x) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_a n23_a x x b c))))
      (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x n12_a tie_N23_x tie_N23_x n23_a) (nest23_tri tie_refl tie_meet tie_cong n12_a tie_N23_x tie_N23_x n23_a) x x b c)))
      (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x n12_a tie_N23_x tie_N23_x n23_a) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong n12_a tie_N23_x tie_N23_x n23_a)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x n12_a tie_N23_x tie_N23_x n23_a) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong n12_a tie_N23_x tie_N23_x n23_a)) x x b c))
      (tie_trans tie_refl tie_meet (tie_cong ha (tie_refl b) (tie_refl c))
      (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri (tri a x x) x x) x b c)
      (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri a x x) x x (tri x b c))
      (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x a x x (tri x x (tri x b c)))
      (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x b c))))
      (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x b) c)))
      (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x a x (tri x x (tri x x b)) c))
      (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) hb (tie_refl c))
      (tie_trans tie_refl tie_meet (tie_N23_x a (tri (tri b x x) x x) x c)
      (tie_trans tie_refl tie_meet (tie_N23_x a (tri b x x) x (tri x x c))
      (tie_trans tie_refl tie_meet (tie_N23_x a b x (tri x x (tri x x c)))
      (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_refl b) hc)
      (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_c tie_N12_x n23_c tie_N23_x tie_N23_x) tie_N12_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x n23_c tie_N23_x tie_N23_x) tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x n23_c tie_N23_x tie_N23_x) tie_N23_x tie_N23_x) a b x x))
      (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_c tie_N12_x n23_c tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x n23_c tie_N23_x tie_N23_x) a b x x)) (tie_refl x) (tie_refl x))
      (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_c n23_c a b x x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)))))))))))))))))))

end walk

/-! ## The tower's step: the act and the centre of `[X X X]` from those of `X`

`X`, `Y`, `b`, `c` are any four words. With `X` the cube of a load and `b`, `c` the two other loads this is the cube
law's level 1 giving level 2, and so on at every level; the six acts are the six orders of the frame. -/

section tower
variable {R : Word → Word → Prop} {X Y b c : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (n12_X : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 X) k3 k4) (tri k1 (tri k2 X k3) k4))
  (n12_Y : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 Y) k3 k4) (tri k1 (tri k2 Y k3) k4))
  (n12_b : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 b) k3 k4) (tri k1 (tri k2 b k3) k4))
  (n12_c : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 c) k3 k4) (tri k1 (tri k2 c k3) k4))
  (n23_X : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 X k3) k4) (tri k1 k2 (tri X k3 k4)))
  (n23_Y : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 Y k3) k4) (tri k1 k2 (tri Y k3 k4)))
  (n23_b : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 b k3) k4) (tri k1 k2 (tri b k3 k4)))
  (n23_c : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 c k3) k4) (tri k1 k2 (tri c k3 k4)))
  (actF_b : ∀ (w : Word), R (tri X b w) (tri c X w))
  (actF_c : ∀ (w : Word), R (tri X c w) (tri b X w))
  (actB_b : ∀ (w : Word), R (tri w X b) (tri w c X))
  (actB_c : ∀ (w : Word), R (tri w X c) (tri w b X))
  (cenF : ∀ (w : Word), R (tri X X w) (tri Y Y w))
  (cenB : ∀ (w : Word), R (tri w X X) (tri w Y Y))

include tie_refl tie_meet tie_cong n12_X n12_c n23_X n23_c actF_b actB_c in
/-- `[X X X] b ~ c [X X X]` in front of every word, from the act of `X` in front and behind -/
theorem tower_act_front (w : Word) :
    R (tri (tri X X X) b w)
      (tri c (tri X X X) w) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_X n23_X X X b w)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (actF_b w))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_c n23_c X X X w))
    (tie_trans tie_refl tie_meet (tie_cong (actB_c X) (tie_refl X) (tie_refl w))
    (tie_lift_x tie_refl tie_meet n12_X n23_X X b X w)))
    (actF_b (tri X X w))))
    (tie_back tie_refl tie_meet (n23_X c X X w))))

include tie_refl tie_meet tie_cong n12_X n12_b n23_X n23_b actF_c actB_b in
/-- `w [X X X] b ~ w c [X X X]`, from the act of `X` in front and behind -/
theorem tower_act_back (w : Word) :
    R (tri w (tri X X X) b)
      (tri w c (tri X X X)) :=
  (tie_trans tie_refl tie_meet (n23_X w X X b)
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (actB_b X))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (actF_c X))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_b n23_b w X X X))
    (tie_trans tie_refl tie_meet (tie_cong (actB_b w) (tie_refl X) (tie_refl X))
    (tie_lift_x tie_refl tie_meet n12_X n23_X w c X X))))))

include tie_refl tie_meet tie_cong n12_X n12_Y n23_X n23_Y cenF in
/-- `[X X X] [X X X] ~ [Y Y Y] [Y Y Y]` in front of every word, from `X X ~ Y Y` -/
theorem tower_centre_front (w : Word) :
    R (tri (tri X X X) (tri X X X) w)
      (tri (tri Y Y Y) (tri Y Y Y) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_X n23_X X X (tri X X X) w)
    (tie_push tie_refl tie_cong (n23_X X X X w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cenF (tri X X (tri X X w)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (cenF (tri X X w)))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cenF w)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_Y n23_Y Y Y (tri Y Y Y) w)
    (tie_push tie_refl tie_cong (n23_Y Y Y Y w))))))

include tie_refl tie_meet tie_cong n12_X n12_Y n23_X n23_Y cenB in
/-- `w [X X X] [X X X] ~ w [Y Y Y] [Y Y Y]`, from `X X ~ Y Y` in front and behind -/
theorem tower_centre_back (w : Word) :
    R (tri w (tri X X X) (tri X X X))
      (tri w (tri Y Y Y) (tri Y Y Y)) :=
  (tie_trans tie_refl tie_meet (n23_X w X X (tri X X X))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_X n23_X w X X (tri X X X)))
    (tie_trans tie_refl tie_meet (tie_cong (cenB w) (tie_refl X) (tie_refl (tri X X X)))
    (tie_lift_x tie_refl tie_meet n12_Y n23_Y w Y X (tri X X X))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_X n23_X Y X X X))
    (tie_trans tie_refl tie_meet (tie_cong (cenB Y) (tie_refl X) (tie_refl X))
    (tie_lift_x tie_refl tie_meet n12_Y n23_Y Y Y X X))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cenB Y)))))
    (tie_back tie_refl tie_meet (n23_Y w Y Y (tri Y Y Y)))))

end tower

/-! ## The base in positive form -/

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

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- two loads tied give the third tied to them behind a cube, in front of every word: a frame is three loads or one -/
theorem two_loads_tied_third_tied (h : R x y) (w : Word) :
    R (tri x x (tri x x w))
      (tri x x (tri x z w)) :=
  (tie_trans tie_refl tie_meet (tie_cong h (tie_refl x) (tie_refl (tri x x w)))
    (tie_F_yxxx w))

end

end Tristar3
