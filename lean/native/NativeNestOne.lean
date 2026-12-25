module

prelude
public import NativeSelfPlace

/-!
# One of the two nesting rules gives the other

`nest12`: the first nesting rule at every word, `[[a b c] d e] ~ [a [b c d] e]`. With the law's two pull-backs
along the doubled letter `x` and the congruence, and with no nesting rule of the law, this gives the second
nesting rule at every word, `nest23_of_nest12`: five steps of `nest12` inside the self-dual place of `[x _ x]`, the
act with the letter `x` at its two dual places, then the pull-back through the self-dual place (`self_pull_at`).
The chain was found by a bounded closure and written by `gen_out.py`; Lean checks it.

`nest12` at every word is a hypothesis here, not a rule of the law, which nests at its three letters alone: the
theorem is a conditional, one nesting rule at every word from the other.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

section one
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (nest12 : ∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e))

include tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x nest12 in
/-- `[a [b c d] e] ~ [a b [c d e]]`, pulled back through the self-dual place -/
theorem one_step_1 (a b c d e : Word) :
    R (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  self_pull_at tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x (nest12 x x (tri a (tri b c d) e) x x) (nest12 x x (tri a b (tri c d e)) x x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (tie_refl x) (nest12 a b c d e) (tie_refl x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (nest12 x (tri a b c) d e x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (nest12 x a b c d) (tie_refl e) (tie_refl x))) (tie_trans tie_refl tie_meet (nest12 (tri x a b) c d e x) (nest12 x a b (tri c d e) x)))))

include tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x nest12 in
/-- the second nesting rule at every word from the first, the same statement as `one_step_1`, named for what it gives: `[a [b c d] e] ~ [a b [c d e]]` -/
theorem nest23_of_nest12 (a b c d e : Word) :
    R (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  (one_step_1 tie_refl tie_meet tie_cong tie_pbF_x tie_pbB_x nest12 a b c d e)

end one

end Tristar3
