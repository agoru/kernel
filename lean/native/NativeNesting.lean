module

prelude
public import Q6

/-!
# Associativity from one of its links, and from the one-load statement

The cube law has the nesting at its three letters alone. Associativity at every word has two links,
`[[a b c] d e] ~ [a [b c d] e]` and `[a [b c d] e] ~ [a b [c d e]]`. Two statements give both, over the relation's own
rules and rules of the cube law at one letter `x`:

* one link at every word gives the other, by the cancellation behind along `xx` (`nest23_of_nest12`);
* the one-load statement `[[x b c] d x] ~ [x [b c d] x] ~ [x b [c d x]]`, at every three words, gives the two links at every
  word, by the two cancellations along `xx` and the first nesting at `x` (`nest12_of_out`, `nest23_of_out`).

The link and the one-load statement are premises here: neither is a rule of the cube law. Each step is one premise at
one place of a word, or a theorem above it.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3
namespace Nesting

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## A tie of two words read in each place -/

section places
variable {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))

include tie_refl tie_cong in
/-- a tie in the first place -/
theorem at1 {u u' c v : Word} (h : R u u') : R (tri u c v) (tri u' c v) := tie_cong h (tie_refl c) (tie_refl v)

include tie_refl tie_cong in
/-- a tie in the middle place -/
theorem at2 {u c c' v : Word} (h : R c c') : R (tri u c v) (tri u c' v) := tie_cong (tie_refl u) h (tie_refl v)

include tie_refl tie_cong in
/-- a tie in the last place -/
theorem at3 {u c v v' : Word} (h : R v v') : R (tri u c v) (tri u c v') := tie_cong (tie_refl u) (tie_refl c) h

end places

/-! ## One link gives the other -/

section one
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (nest12 : ∀ (a b c d e : Word), R (tri (tri a b c) d e) (tri a (tri b c d) e))

include tie_refl tie_meet tie_cong tie_pbB_x nest12 in
/-- `[a [b c d] e] ~ [a b [c d e]]`: the second link of associativity from the first, by three uses of the first in front of `xx` and the
cancellation behind along `xx` -/
theorem nest23_of_nest12 (a b c d e : Word) :
    R (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (nest12 a (tri b c d) e x x) (tie_trans tie_refl tie_meet (at2 tie_refl
    tie_cong (nest12 b c d e x)) (tie_back tie_refl tie_meet (nest12 a b (tri c d e) x x))))

end one

/-! ## The one-load statement gives both links -/

section out
variable {R : Word → Word → Prop} {x : Word}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (out12 : ∀ (b c d : Word), R (tri (tri x b c) d x) (tri x (tri b c d) x))
  (out23 : ∀ (b c d : Word), R (tri x (tri b c d) x) (tri x b (tri c d x)))

include tie_refl tie_meet tie_cong tie_pbF_x out23 in
/-- `[[c d e] x x] ~ [c [d e x] x]`, at two letters `x` behind -/
theorem out_behind (c d e : Word) :
    R (tri (tri c d e) x x) (tri c (tri d e x) x) :=
  tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out23 x (tri c d e) x)) (tie_trans tie_refl
    tie_meet (at2 tie_refl tie_cong (out23 c d e)) (out23 x c (tri d e x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out23 in
/-- `[b [c d e] x] ~ [b c [d e x]]`, the last word the letter `x` -/
theorem out_last (b c d e : Word) :
    R (tri b (tri c d e) x) (tri b c (tri d e x)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x b (tri c d e) x x) (tie_trans tie_refl tie_meet (at2 tie_refl
    tie_cong (out_behind tie_refl tie_meet tie_cong tie_pbF_x out23 c d e)) (tie_back tie_refl tie_meet (out_behind
    tie_refl tie_meet tie_cong tie_pbF_x out23 b c (tri d e x)))))

include tie_refl tie_meet tie_cong tie_pbB_x out12 in
/-- `[x [x a b] c] ~ [x x [a b c]]`, the first word the letter `x`, twice -/
theorem out_front (a b c : Word) :
    R (tri x (tri x a b) c) (tri x x (tri a b c)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out12 (tri x a b) c x) (tie_trans tie_refl tie_meet (at2 tie_refl tie_cong
    (out12 a b c)) (tie_back tie_refl tie_meet (out12 x (tri a b c) x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[[x a b] c d] ~ [x a [b c d]]`, the first word the letter `x` -/
theorem out_first (a b c d : Word) :
    R (tri (tri x a b) c d) (tri x a (tri b c d)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (out_behind tie_refl tie_meet tie_cong tie_pbF_x
    out23 (tri x a b) c d) (out12 a b (tri c d x))) (tie_trans tie_refl tie_meet (at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (out_last tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out23 a b c d))) (tie_back
    tie_refl tie_meet (out12 a (tri b c d) x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[[b c d] e x] ~ [b [c d e] x]`, the last word the letter `x` -/
theorem out_middle (b c d e : Word) :
    R (tri (tri b c d) e x) (tri b (tri c d e) x) :=
  tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (out_first tie_refl
    tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 x (tri b c d) e x)) (at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (out_front tie_refl tie_meet tie_cong tie_pbB_x out12 b c d)))) (tie_trans tie_refl tie_meet
    (out12 (tri x b c) d e) (tie_trans tie_refl tie_meet (at2 tie_refl tie_cong (out_first tie_refl tie_meet tie_cong
    tie_N12_x tie_pbF_x tie_pbB_x out12 out23 b c d e)) (out23 x b (tri c d e)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[[a b c] d e] ~ [a [b c d] e]`: the first link of associativity, at every word -/
theorem nest12_of_out (a b c d e : Word) :
    R (tri (tri a b c) d e) (tri a (tri b c d) e) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (out_behind tie_refl tie_meet tie_cong tie_pbF_x
    out23 (tri a b c) d e) (out_middle tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 a b c (tri
    d e x))) (tie_trans tie_refl tie_meet (at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (out_last tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out23 b c d e)) (tie_back tie_refl
    tie_meet (out_middle tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 b c d e)))) (tie_back
    tie_refl tie_meet (out_behind tie_refl tie_meet tie_cong tie_pbF_x out23 a (tri b c d) e))))

include tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x tie_pbB_x out12 out23 in
/-- `[a [b c d] e] ~ [a b [c d e]]`: the second link of associativity, at every word -/
theorem nest23_of_out (a b c d e : Word) :
    R (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  tie_pbB_x (tie_trans tie_refl tie_meet (out_behind tie_refl tie_meet tie_cong tie_pbF_x out23 a (tri b c d) e)
    (tie_trans tie_refl tie_meet (at2 tie_refl tie_cong (out_middle tie_refl tie_meet tie_cong tie_N12_x tie_pbF_x
    tie_pbB_x out12 out23 b c d e)) (tie_back tie_refl tie_meet (out_behind tie_refl tie_meet tie_cong tie_pbF_x out23
    a b (tri c d e)))))

end out

end Nesting
end Tristar3
