module

prelude
public import NativeSteps

/-!
# The self-dual place of the act: what the law proves with a word that is no letter

The word is read as the 3+1: the act is the centre, outside its three places; the first and last places are the
dual legs and the middle place is the self-dual leg. The law nests at the three letters alone. Its two pull-backs
run along a doubled letter in front, `[c c _]`, and behind, `[_ c c]`. It has no pull-back through the self-dual
place, `[c _ c]`, with the letter at the two dual places. This file states what holds with a word `c` that is no
letter, in three strengths. Each rule used is a hypothesis; each proof is a chain.

* `mid_lift`: from the nesting at two letters alone. Inside the self-dual place of an act `[a _ f]`, the letters
  `y`, `x` and a word `c` re-bracket: `[a [[p y c] x e] f] ~ [a [p y [c x e]] f]`, at every `c`.
* `top_lift`, `front_behind`: the same outside any act, `[[p y c] x e] ~ [p y [c x e]]`, and the doubled letter in
  front and behind in either order, `[[x x c] x x] ~ [x x [c x x]]`. Both take one more rule, the pull-back
  through the self-dual place at a letter (`self_x`: `[x u x] ~ [x v x]` gives `u ~ v`), which is not a rule of
  the law.
* `self_pull_at`: the nesting at the two words `u`, `v`, each at one writing, gives that pull-back at `u` and `v`.
  `self_pull_of_nest`: so the nesting at every word gives the pull-back through the self-dual place.

The pull-back through the self-dual place (`self_x`) and the nesting at every word (`nest12`) are hypotheses here,
not rules of the law: `top_lift`, `front_behind` and `self_pull_of_nest` are conditionals on them.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## From the nesting at two letters: the re-bracketing with every word, inside the self-dual place -/

section mid
variable {R : Word → Word → Prop} {x y : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- inside the self-dual place of `[a _ f]`, the letters `y`, `x` and any word `c` re-bracket: both sides go to
`[a p [y c [x e f]]]` -/
theorem mid_lift (a p c e f : Word) :
    R (tri a (tri (tri p y c) x e) f) (tri a (tri p y (tri c x e)) f) :=
  tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_x a (tri p y c) e f) (tie_N23_y a p c (tri x e f)))
    (tie_back tie_refl tie_meet
      (tie_trans tie_refl tie_meet (tie_N23_y a p (tri c x e) f)
        (tie_push tie_refl tie_cong (tie_N23_x y c e f))))

end mid

/-! ## With the pull-back through the self-dual place at a letter: the same outside any act -/

section top
variable {R : Word → Word → Prop} {x y : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (self_x : ∀ {u v : Word}, R (tri x u x) (tri x v x) → R u v)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y self_x in
/-- the re-bracketing of the letters `y`, `x` and any word `c`, outside any act -/
theorem top_lift (p c e : Word) :
    R (tri (tri p y c) x e) (tri p y (tri c x e)) :=
  self_x (mid_lift tie_refl tie_meet tie_cong tie_N23_x tie_N23_y x p c e x)

include tie_refl tie_meet tie_cong tie_N23_x self_x in
/-- the doubled letter in front and behind, in either order, with any word `c` -/
theorem front_behind (c : Word) :
    R (tri (tri x x c) x x) (tri x x (tri c x x)) :=
  self_x (mid_lift tie_refl tie_meet tie_cong tie_N23_x tie_N23_x x x c x x)

end top

/-! ## From the nesting at two words: the pull-back through the self-dual place at those two -/

section self
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (nest12 : ∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e))

include tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x in
/-- the nesting at the word `u` and at the word `v`, each with the letter `x` at the four other places of its string,
gives the pull-back through the self-dual place at `u` and `v` -/
theorem self_pull_at {u v : Word}
    (nu : R (tri (tri x x u) x x) (tri x (tri x u x) x))
    (nv : R (tri (tri x x v) x x) (tri x (tri x v x) x))
    (h : R (tri x u x) (tri x v x)) : R u v :=
  tie_pbF_x (tie_pbB_x
    (tie_trans tie_refl tie_meet nu
      (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) h (tie_refl x)) (tie_back tie_refl tie_meet nv))))

include tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x nest12 in
/-- the nesting at every word gives the pull-back through the self-dual place at a letter -/
theorem self_pull_of_nest {u v : Word} (h : R (tri x u x) (tri x v x)) : R u v :=
  self_pull_at tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x (nest12 x x u x x) (nest12 x x v x x) h

end self

end Tristar3
