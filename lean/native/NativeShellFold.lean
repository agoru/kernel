module

prelude
public import Q6

/-! "Shell" here: a relation that holds the pull law and closes a load taken `n` times, a tie premise. -/

/-!
# A shell that closes the frame's letters folds the frame

Outside the kernel. A shell of M closes a load taken `n` times, `x^n ~ y^n ~ z^n`, with the count kept. Over the pull law, at any frame, that closing ties the frame letters at each `n` written below (3,
5, 7, 11, 13), and the doubled letters when `n` is 4: the letters of Q6 are already closed at 6 (the square), and
each chain closes them at the common divisor of `n` and 6. Each theorem is one closed chain of the law's rules, with
the closing as its one premise.

* `shell_letters_fold_<n>`: the closing `x^n ~ y^n` (a closed tie) gives `x ~ y`, for `n` = 3, 5, 7, 11, 13.
* `shell_letters_fold_4`: the closing `x^4 w ~ y^4 w` in front of every word gives `xx W ~ yy W` in front of every word.
* `shell_lap_closing_<n>`: the other form, a load closed on the lap, `x^n w ~ x^6 w` in front of every word, makes a
  word and the word with a doubled letter in front one: for `n` = 4 and 8 a neutral.
* `hub_turns_load_<a><b>`: the cube `aaa` carries the doubled `b` to the doubled third letter, a closed tie of count
  5: relative to each cube, the doubled letter `aa` is kept and the other two are exchanged.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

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


include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_xyyy tie_pbB_x in
/-- a shell that closes the frame letters at 3, `x^3 ~ y^3`, ties `x` to `y` -/
theorem shell_letters_fold_3 (cl : R (tri x x x) (tri y y y)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_cong cl (tie_refl z) (tie_refl x))) (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z x))) (tie_back tie_refl tie_meet (tie_F_xyyy x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x)) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet cl) (tie_refl x))) (tie_N23_x x x x x)))) (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))) (tie_back tie_refl tie_meet (tie_refl (tri x x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- a shell that closes the frame letters at 5, `x^5 ~ y^5`, ties `x` to `y` -/
theorem shell_letters_fold_5 (cl : R (tri x x (tri x x x)) (tri y y (tri y y y))) :
    R x
      y :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx (tri x x x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x) (tie_refl x) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl x) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z x x) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x x x)))))) (tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x (tri x x x))) (tie_trans tie_refl tie_meet (tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x) (tie_refl x) (tie_refl y)) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x y) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x y)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x x) x) (tie_push tie_refl tie_cong (tie_N23_x x x x x)))) (tie_cong (tie_refl y) cl (tie_refl x))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y y y) x) (tie_push tie_refl tie_cong (tie_N23_y y y y x))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z x))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z in
/-- a shell that closes the frame letters at 7, `x^7 ~ y^7`, ties `x` to `y` -/
theorem shell_letters_fold_7 (cl : R (tri x x (tri x x (tri x x x))) (tri y y (tri y y (tri y y y)))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet cl (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- a shell that closes the frame letters at 11, `x^11 ~ y^11`, ties `x` to `y` -/
theorem shell_letters_fold_11 (cl : R (tri x x (tri x x (tri x x (tri x x (tri x x x))))) (tri y y (tri y y (tri y y (tri y y (tri y y y)))))) :
    R x
      y :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx (tri x x x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x) (tie_refl x) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl x) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z x x) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x x x)))))) (tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x (tri x x x))) (tie_trans tie_refl tie_meet (tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x) (tie_refl x) (tie_refl y)) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x y) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x y)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x x) x) (tie_push tie_refl tie_cong (tie_N23_x x x x x)))) (tie_cong (tie_refl y) (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet cl (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y y))))))) (tie_refl x))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y y y) x) (tie_push tie_refl tie_cong (tie_N23_y y y y x))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z x))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z in
/-- a shell that closes the frame letters at 13, `x^13 ~ y^13`, ties `x` to `y` -/
theorem shell_letters_fold_13 (cl : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y y))))))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet cl (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y y)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z in
/-- a shell that closes the frame letters at 4 in front of every word ties the doubled letters, `xx.W ~ yy.W` -/
theorem shell_letters_fold_4 (W : Word) (cl : ∀ (w : Word), R (tri x x (tri x x w)) (tri y y (tri y y w))) :
    R (tri x x W)
      (tri y y W) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (cl (tri y y W)))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))

include tie_pbF_x in
/-- a closing by the lap at 4, `x^4.w ~ x^6.w` (the closing of the shells of M), ties a word to the same word behind a doubled letter: a neutral -/
theorem shell_lap_closing_4 (W : Word) (cl : ∀ (w : Word), R (tri x x (tri x x w)) (tri x x (tri x x (tri x x w)))) :
    R W
      (tri x x W) :=
  (tie_pbF_x (tie_pbF_x (cl W)))

include tie_pbF_x in
/-- a closing by the lap at 8, `x^8.w ~ x^6.w` (the closing of the shells of M), ties a word to the same word behind a doubled letter: a neutral -/
theorem shell_lap_closing_8 (W : Word) (cl : ∀ (w : Word), R (tri x x (tri x x (tri x x (tri x x w)))) (tri x x (tri x x (tri x x w)))) :
    R (tri x x W)
      W :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (cl W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zxxx tie_pbB_x in
/-- the cube `xxx` carries the load `yy` to the load `zz`: the colour turns the assembly -/
theorem hub_turns_load_xy :
    R (tri x x (tri x y y))
      (tri z z (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_back tie_refl tie_meet (tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x z))) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_pbB_x in
/-- the cube `xxx` carries the load `zz` to the load `yy`: the colour turns the assembly -/
theorem hub_turns_load_xz :
    R (tri x x (tri x z z))
      (tri y y (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_back tie_refl tie_meet (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x y))) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y in
/-- the cube `yyy` carries the load `xx` to the load `zz`: the colour turns the assembly -/
theorem hub_turns_load_yx :
    R (tri y y (tri y x x))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y z))) (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_pbB_y in
/-- the cube `yyy` carries the load `zz` to the load `xx`: the colour turns the assembly -/
theorem hub_turns_load_yz :
    R (tri y y (tri y z z))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_back tie_refl tie_meet (tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y x))) (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_z tie_F_yzzz tie_pbB_z in
/-- the cube `zzz` carries the load `xx` to the load `yy`: the colour turns the assembly -/
theorem hub_turns_load_zx :
    R (tri z z (tri z x x))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_back tie_refl tie_meet (tie_B_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yzzz tie_pbB_z y))) (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_pbB_z in
/-- the cube `zzz` carries the load `yy` to the load `xx`: the colour turns the assembly -/
theorem hub_turns_load_zy :
    R (tri z z (tri z y y))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_back tie_refl tie_meet (tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z x))) (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)))

end

end Tristar3
