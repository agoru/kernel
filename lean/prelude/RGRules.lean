module

prelude

/-! The tie's rules from the meet, the glue and the pull in front, each a theorem over the lines it names (no
axiom). -/

@[expose] public section

namespace Tristar3
namespace RG
namespace Rules

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- the tie of a word with itself: the glue met with itself, pulled along `[T T T]` and `T` -/
theorem refl {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (w : Word) : K w w :=
  pullF (tri T T T) T w w (meet _ _ _ (glue T T T T w) (glue T T T T w))
theorem symm {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b : Word} (h : K a b) : K b a :=
  meet b a b (refl (T := T) meet glue pullF b) h
theorem trans {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {a b c : Word} (h1 : K a b) (h2 : K b c) :
    K a c :=
  meet a c b h1 (symm (T := T) meet glue pullF h2)
theorem one_meet {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {s a c : Word} (h1 : K s a) (h2 : K s c) :
    K a c :=
  trans (T := T) meet glue pullF (symm (T := T) meet glue pullF h1) h2
theorem mid {T : Word} (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  trans (T := T) meet glue pullF (symm (T := T) meet glue pullF (nest a b c d e)) (glue a b c d e)
theorem cong {T : Word} (c1 : ∀ u v b c : Word, K u v → K (tri u b c) (tri v b c))
    (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (c3 : ∀ u v a b : Word, K u v → K (tri a b u) (tri a b v))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (glue : ∀ a b c d e : Word, K (tri (tri a b c) d e) (tri a b (tri c d e)))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') : K (tri u c v) (tri u' c' v') :=
  trans (T := T) meet glue pullF (c1 _ _ c v h1)
    (trans (T := T) meet glue pullF (c2 _ _ u' v h2) (c3 _ _ u' c' h3))

end Rules
end RG
end Tristar3
