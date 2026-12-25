module

/-!
# Bridge: strings of odd length as a type

**A bridge**, as `Free3`: Lean's core library and inductive types, facts of the model, no axiom.

**The type.** A string of odd length is one letter, or two letters before a string of odd length (`OStr`). This is the
shape of a right comb: a load, or two loads before a right comb. It has no empty value, so a function on it needs no
value at an empty string, nor at a string of even length. `toL` reads it as a list of letters, the form in which the
model of the monoid is written, and is injective (`toL_inj`). Two letters at two consecutive places of a string of odd
length can be replaced by any two, and the string stays of odd length (`replace`).
-/

@[expose] public section

namespace Tristar3.Bridge

set_option genInjectivity false in
/-- a string of odd length: one letter, or two letters before a string of odd length (the injectivity lemmas, whose
generated form uses `propext`, are not generated; `injection` reads the constructors) -/
inductive OStr (α : Type) : Type where
  | one : α → OStr α
  | two : α → α → OStr α → OStr α

/-- the letters of a string of odd length, as a list -/
def OStr.toL {α : Type} : OStr α → List α
  | .one a => [a]
  | .two a b r => a :: b :: r.toL

/-- two strings of odd length with the same letters are one -/
theorem OStr.toL_inj {α : Type} : ∀ {s t : OStr α}, s.toL = t.toL → s = t
  | .one a, .one b, h => by
    injection h with h
    rw [h]
  | .one _, .two _ _ _, h => by
    injection h with _ h
    cases h
  | .two _ _ _, .one _, h => by
    injection h with _ h
    cases h
  | .two a b r, .two a' b' r', h => by
    injection h with h1 h2
    injection h2 with h2 h3
    rw [h1, h2, OStr.toL_inj h3]

/-- two letters at two consecutive places of a string of odd length, replaced by any two, give a string of odd
length -/
theorem OStr.replace {α : Type} {p q p' q' : α} :
    ∀ (s : OStr α) (l r : List α), s.toL = l ++ p :: q :: r → ∃ s' : OStr α, s'.toL = l ++ p' :: q' :: r
  | .one _, [], _, h => by
    injection h with _ h
    cases h
  | .one _, _ :: l, _, h => by
    injection h with _ h
    cases l <;> cases h
  | .two _ _ t, [], _, h => by
    injection h with _ h2
    injection h2 with _ h3
    exact ⟨.two p' q' t, by rw [← h3]; rfl⟩
  | .two a _ t, [_], _, h => by
    injection h with h1 h2
    injection h2 with _ h3
    subst h1
    cases t with
    | one _ =>
      injection h3 with _ h5
      subst h5
      exact ⟨.two a p' (.one q'), rfl⟩
    | two _ f t' =>
      injection h3 with _ h5
      subst h5
      exact ⟨.two a p' (.two q' f t'), rfl⟩
  | .two a b t, _ :: _ :: l, r, h => by
    injection h with h1 h2
    injection h2 with h2 h3
    subst h1 h2
    cases OStr.replace t l r h3 with
    | intro t' ht => exact ⟨.two a b t', by show a :: b :: t'.toL = _; rw [ht]; rfl⟩

#print axioms OStr.toL_inj
#print axioms OStr.replace

end Tristar3.Bridge
