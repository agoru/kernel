module

prelude
public import NativeSelfPlace

/-!
# The nesting with one letter at the two dual places gives the nesting at every word

The word is read as the 3+1: the act is the centre, outside its three places; the first and last places are the
dual legs and the middle place is the self-dual leg. `out12`, `out23`: the nesting at any word `c`, with any words
`b`, `d` beside it in the string and the letter `x` at the two dual places of the outer act,
`[[x b c] d x] ~ [x [b c d] x] ~ [x b [c d x]]`. With the law's rules at the one letter `x` (its nesting, its two
pull-backs, the congruence), this gives the nesting at every word with every four words beside it in the string,
`nest12_of_out` and `nest23_of_out`. The steps `out_step_*` are the ties pulled back on the way, each along a doubled
letter in front (`F`), behind (`B`) or through the self-dual place (`M`, by `self_pull_at`).
The chains were found by a bounded closure and written by `gen_out.py`; Lean checks them.

OUT is a hypothesis here, not a rule of the law: the law nests at its three letters alone, and OUT is not derived from
it here, and no separation of the two is stated here. So these theorems are conditionals: OUT, with the law's
rules at one letter, gives the nesting at every word.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

section out
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (out12 : ∀ (b c d : Word), R (tri (tri x b c) d x) (tri x (tri b c d) x))
  (out23 : ∀ (b c d : Word), R (tri x (tri b c d) x) (tri x b (tri c d x)))

include tie_refl tie_meet tie_cong tie_pbB_x out12 out23 in
/-- `[x [x a b] c] ~ [x x [a b c]]`, pulled back along the doubled letter behind -/
theorem out_step_1 (a b c : Word) :
    R (tri x (tri x a b) c) (tri x x (tri a b c)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out12 (tri x a b) c x) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_trans tie_refl tie_meet (out12 a b c) (out23 a b c)) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (out23 a b c) (tie_refl x))) (tie_back tie_refl tie_meet (out12 x (tri a b c) x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[c [d e x] x] ~ [c d [e x x]]`, pulled back through the self-dual place -/
theorem out_step_2 (c d e : Word) :
    R (tri c (tri d e x) x) (tri c d (tri e x x)) :=
  self_pull_at tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x (out12 x (tri c (tri d e x) x) x) (out12 x (tri c d (tri e x x)) x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out12 c (tri d e x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (out12 c d e) (out23 c d e)) (tie_refl x) (tie_refl x))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x c d) e x x) (out12 c d (tri e x x)))))

include tie_refl tie_meet tie_cong tie_pbF_x out23 in
/-- `[[c d e] x x] ~ [c [d e x] x]`, pulled back along the doubled letter in front -/
theorem out_step_3 (c d e : Word) :
    R (tri (tri c d e) x x) (tri c (tri d e x) x) :=
  tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out23 x (tri c d e) x)) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (out23 c d e) (tie_refl x)) (out23 x c (tri d e x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[x x [[a b c] d e]] ~ [x x [a b [c d e]]]`, pulled back along the doubled letter behind -/
theorem out_step_4 (a b c d e : Word) :
    R (tri x x (tri (tri a b c) d e)) (tri x x (tri a b (tri c d e))) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out12 x (tri (tri a b c) d e) x) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (out23 (tri a b c) d e) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out12 x (tri a b c) (tri d e x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (out_step_1 tie_refl tie_meet tie_cong tie_pbB_x out12 out23 a b c) (tie_refl (tri d e x)) (tie_refl x))) (tie_trans tie_refl tie_meet (out12 (tri x a b) c (tri d e x)) (tie_trans tie_refl tie_meet (out23 (tri x a b) c (tri d e x)) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_refl (tri x a b)) (out_step_2 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 c d e)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (tie_refl (tri x a b)) (tie_trans tie_refl tie_meet (out_step_3 tie_refl tie_meet tie_cong tie_pbF_x out23 c d e) (out_step_2 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 c d e)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out23 (tri x a b) (tri c d e) x)) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_trans tie_refl tie_meet (out12 a b (tri c d e)) (out23 a b (tri c d e))) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (out23 a b (tri c d e)) (tie_refl x))) (tie_back tie_refl tie_meet (out12 x (tri a b (tri c d e)) x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[[a b c] d e] ~ [a b [c d e]]`, pulled back along the doubled letter in front -/
theorem out_step_5 (a b c d e : Word) :
    R (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  tie_pbF_x (out_step_4 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 a b c d e)

include tie_refl tie_meet tie_cong tie_pbB_x out12 out23 in
/-- `[x [x a [b c d]] e] ~ [x x [a [b c d] e]]`, pulled back along the doubled letter behind -/
theorem out_step_6 (a b c d e : Word) :
    R (tri x (tri x a (tri b c d)) e) (tri x x (tri a (tri b c d) e)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out12 (tri x a (tri b c d)) e x) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_trans tie_refl tie_meet (out12 a (tri b c d) e) (out23 a (tri b c d) e)) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (out23 a (tri b c d) e) (tie_refl x))) (tie_back tie_refl tie_meet (out12 x (tri a (tri b c d) e) x)))))

include tie_refl tie_meet tie_cong tie_pbB_x out12 out23 in
/-- `[x [x [x a b] c] d] ~ [x x [[x a b] c d]]`, pulled back along the doubled letter behind -/
theorem out_step_7 (a b c d : Word) :
    R (tri x (tri x (tri x a b) c) d) (tri x x (tri (tri x a b) c d)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out12 (tri x (tri x a b) c) d x) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_trans tie_refl tie_meet (out12 (tri x a b) c d) (out23 (tri x a b) c d)) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (out23 (tri x a b) c d) (tie_refl x))) (tie_back tie_refl tie_meet (out12 x (tri (tri x a b) c d) x)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[[x a b] c d] ~ [x [a b c] d]`, pulled back along the doubled letter in front -/
theorem out_step_8 (a b c d : Word) :
    R (tri (tri x a b) c d) (tri x (tri a b c) d) :=
  tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out_step_7 tie_refl tie_meet tie_cong tie_pbB_x out12 out23 a b c d)) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (out_step_1 tie_refl tie_meet tie_cong tie_pbB_x out12 out23 a b c) (tie_refl d)) (tie_N23_x x x (tri a b c) d)))

include tie_refl tie_meet tie_cong tie_pbF_x out12 out23 in
/-- `[[[x a b] c d] x x] ~ [x a [b [c d x] x]]`, pulled back along the doubled letter in front -/
theorem out_step_9 (a b c d : Word) :
    R (tri (tri (tri x a b) c d) x x) (tri x a (tri b (tri c d x) x)) :=
  tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out23 x (tri (tri x a b) c d) x)) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (out23 (tri x a b) c d) (tie_refl x)) (tie_trans tie_refl tie_meet (out23 x (tri x a b) (tri c d x)) (tie_cong (tie_refl x) (tie_refl x) (tie_trans tie_refl tie_meet (out12 a b (tri c d x)) (out23 a b (tri c d x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[b [c d x] x] ~ [b c [d x x]]`, pulled back through the self-dual place -/
theorem out_step_10 (b c d : Word) :
    R (tri b (tri c d x) x) (tri b c (tri d x x)) :=
  self_pull_at tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x (out12 x (tri b (tri c d x) x) x) (out12 x (tri b c (tri d x x)) x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out12 b (tri c d x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (out12 b c d) (out23 b c d)) (tie_refl x) (tie_refl x))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x b c) d x x) (out12 b c (tri d x x)))))

include tie_refl tie_meet tie_cong tie_pbF_x out23 in
/-- `[[b c d] x x] ~ [b [c d x] x]`, pulled back along the doubled letter in front -/
theorem out_step_11 (b c d : Word) :
    R (tri (tri b c d) x x) (tri b (tri c d x) x) :=
  tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out23 x (tri b c d) x)) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (out23 b c d) (tie_refl x)) (out23 x b (tri c d x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[[x a b] c d] ~ [x a [b c d]]`, pulled back along the doubled letter behind -/
theorem out_step_12 (a b c d : Word) :
    R (tri (tri x a b) c d) (tri x a (tri b c d)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out_step_9 tie_refl tie_meet tie_cong tie_pbF_x out12 out23 a b c d) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_refl a) (out_step_10 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 b c d)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (tie_refl a) (tie_trans tie_refl tie_meet (out_step_11 tie_refl tie_meet tie_cong tie_pbF_x out23 b c d) (out_step_10 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 b c d)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out23 a (tri b c d) x)) (tie_back tie_refl tie_meet (out12 a (tri b c d) x))))))

include tie_refl tie_meet tie_cong tie_pbB_x out12 out23 in
/-- `[x [x [a b c] d] e] ~ [x x [[a b c] d e]]`, pulled back along the doubled letter behind -/
theorem out_step_13 (a b c d e : Word) :
    R (tri x (tri x (tri a b c) d) e) (tri x x (tri (tri a b c) d e)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out12 (tri x (tri a b c) d) e x) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_trans tie_refl tie_meet (out12 (tri a b c) d e) (out23 (tri a b c) d e)) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (out23 (tri a b c) d e) (tie_refl x))) (tie_back tie_refl tie_meet (out12 x (tri (tri a b c) d e) x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[a [b c d] e] ~ [a b [c d e]]`, pulled back along the doubled letter in front -/
theorem out_step_14 (a b c d e : Word) :
    R (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out_step_6 tie_refl tie_meet tie_cong tie_pbB_x out12 out23 a b c d e)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out_step_8 tie_refl tie_meet tie_cong tie_N23_x tie_pbF_x tie_pbB_x out12 out23 a b c d)) (out_step_12 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 a b c d)) (tie_refl e))) (tie_trans tie_refl tie_meet (out_step_13 tie_refl tie_meet tie_cong tie_pbB_x out12 out23 a b c d e) (out_step_4 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 a b c d e))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x tie_pbB_x out12 out23 in
/-- the nesting at every word, first bracket to second: `[[a b c] d e] ~ [a [b c d] e]` -/
theorem nest12_of_out (a b c d e : Word) :
    R (tri (tri a b c) d e) (tri a (tri b c d) e) :=
  (tie_trans tie_refl tie_meet (out_step_5 tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 a b c d e) (tie_back tie_refl tie_meet (out_step_14 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x tie_pbB_x out12 out23 a b c d e)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x tie_pbB_x out12 out23 in
/-- the nesting at every word, second bracket to third, the same statement as `out_step_14`, named for what it gives: `[a [b c d] e] ~ [a b [c d e]]` -/
theorem nest23_of_out (a b c d e : Word) :
    R (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  (out_step_14 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x tie_pbB_x out12 out23 a b c d e)

end out

end Tristar3
