module

prelude
public import Base6

/-! The laws that the readings of `native/` over the prelude's lines (the files `Lines*.lean`, written by `gen_read.py`)
pass beside those of `Base6`: the tie of two words tied to a third (`tie`), the congruence at the three places
(`cong`), the pull in the middle place (`mid`), and the pull in front or behind of two ties to one word (`pmF`, `pmB`).
Each a theorem over the letter-free lines it names, with no axiom. -/

@[expose] public section

namespace Tristar3
namespace LinesLaw

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- `s ~ a` and `s ~ c` give `a ~ c` -/
theorem tie (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {s a c : Word} (h1 : K s a) (h2 : K s c) : K a c :=
  Base6.trans meet nest pullF (Base6.symm meet nest pullF h1) h2
/-- the congruence at the three places: the carry at the first, the middle and the third place -/
theorem cong (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') : K (tri u c v) (tri u' c' v') :=
  Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest u u' c v h1)
    (Base6.trans meet nest pullF (carry c c' u' v h2) (Base6.c3_of carry pullF pullB meet nest v v' u' c' h3))
/-- the pull in the middle place: `[a [a u c] a]` by the carry, nested to `[[a a u] c a]`, pulled behind along `c a`
and in front along `a a` -/
theorem mid (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a c u v : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c a _ _ (Base6.trans meet nest pullF (nest a a u c a)
    (Base6.trans meet nest pullF (carry _ _ a a h) (Base6.symm meet nest pullF (nest a a v c a)))))
/-- the pull in front of two ties to one word -/
theorem pmF (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (a b : Word) {s u v : Word}
    (h1 : K s (tri a b u)) (h2 : K s (tri a b v)) : K u v :=
  pullF a b u v (tie meet nest pullF h1 h2)
/-- the pull behind of two ties to one word -/
theorem pmB (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (a b : Word) {s u v : Word}
    (h1 : K s (tri u a b)) (h2 : K s (tri v a b)) : K u v :=
  pullB a b u v (tie meet nest pullF h1 h2)

end LinesLaw
end Tristar3
