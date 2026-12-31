module

prelude
public import Base6
public import SpineShift

/-! The closings at a word `X`. Over the five core lines (`c2`, `pullF`, `pullB`, `meet`, `nest`) and two lap-passing
ties (`cenX`, the lap passes `X X`; `lapP`, the laps of two letters tie), the closing in front of one word gives it in
front of every word, and at `X = [p q r]` the involutory quandle's idempotent law read with the lap, `[X X X] ~ lap X`,
and the closing give each other. At a written `X` the two ties are ties of the eleven lines; here they are hypotheses,
and so is the closing: every theorem of this file but `lap_glue` is conditional, a statement about the eleven lines with
these ties added, not a chain of the prelude. Each lap-passing tie and each closing is a tie in front of one word of its
own, which the tails of `SpineSix` and `SpineShift` carry to every word (rule (S1)). The constant frame `σ_X`, every
letter to `X`, carries the lap of a letter to the lap of `X`. No axiom; no `Init`. -/

@[expose] public section

namespace Tristar3
namespace ClosingDown

section Reduce
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

variable (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

include c2 pullF pullB meet nest

/-- the lap leaves the first place: `[[lap a] b c] ~ lap [a b c]` -/
theorem lap_glue (l a b c : Word) : K (tri (tri l l (tri l l (tri l l a))) b c) (tri l l (tri l l (tri l l (tri a b c)))) :=
  Base6.trans meet nest pullF (Base6.glue_of c2 pullF pullB meet nest l l (tri l l (tri l l a)) b c)
    (Base6.c3_of c2 pullF pullB meet nest _ _ l l
      (Base6.trans meet nest pullF (Base6.glue_of c2 pullF pullB meet nest l l (tri l l a) b c)
        (Base6.c3_of c2 pullF pullB meet nest _ _ l l (Base6.glue_of c2 pullF pullB meet nest l l a b c))))

/-- a tie is carried behind a lap -/
theorem lap_carry (l : Word) {u v : Word} (h : K u v) : K (tri l l (tri l l (tri l l u))) (tri l l (tri l l (tri l l v))) :=
  Base6.c3_of c2 pullF pullB meet nest _ _ l l (Base6.c3_of c2 pullF pullB meet nest _ _ l l
    (Base6.c3_of c2 pullF pullB meet nest _ _ l l h))

/-- **the tail spreads**: the closing in front of one word `p` gives it in front of every word, where the lap passes
`X X` and the laps of `l` and `p` are tied -/
theorem close1_of_tail (X l p : Word) {wX wP : Word}
    (cenX : K (tri X X (tri l l (tri l l (tri l l wX)))) (tri l l (tri l l (tri l l (tri X X wX)))))
    (lapP : K (tri l l (tri l l (tri l l wP))) (tri p p (tri p p (tri p p wP))))
    (tail : K (tri X X p) (tri l l (tri l l (tri l l p)))) : (∀ u : Word, K (tri X X u) (tri l l (tri l l (tri l l u)))) :=
  fun u => pullF l l _ _ (pullF l l _ _ (pullF l l _ _
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Shift.tail8 c2 pullF pullB meet nest cenX u))
      (Base6.trans meet nest pullF (Base6.c3_of c2 pullF pullB meet nest _ _ X X (Spine.Six.tail6 c2 pullF pullB meet nest lapP u))
        (Base6.trans meet nest pullF
          (Base6.symm meet nest pullF (Base6.glue_of c2 pullF pullB meet nest X X p p (tri p p (tri p p u))))
          (Base6.trans meet nest pullF (Base6.c1_of c2 pullF pullB meet nest _ _ p (tri p p (tri p p u)) tail)
            (Base6.trans meet nest pullF (lap_glue c2 pullF pullB meet nest l p p (tri p p (tri p p u)))
              (lap_carry c2 pullF pullB meet nest l (Base6.symm meet nest pullF (Spine.Six.tail6 c2 pullF pullB meet nest lapP u))))))))))

/-- at `X = [p q r]`, the closing in front of `X` gives it in front of `p`: pull `q r` behind -/
theorem tail_of_tailX (l p q r : Word)
    (h : K (tri (tri p q r) (tri p q r) (tri p q r)) (tri l l (tri l l (tri l l (tri p q r))))) :
    K (tri (tri p q r) (tri p q r) p) (tri l l (tri l l (tri l l p))) :=
  pullB q r _ _ (Base6.trans meet nest pullF
    (Base6.glue_of c2 pullF pullB meet nest (tri p q r) (tri p q r) p q r)
    (Base6.trans meet nest pullF h (Base6.symm meet nest pullF (lap_glue c2 pullF pullB meet nest l p q r))))

/-- **the involutory quandle's idempotent law, read with the lap, is the closing** (one way): the closing at `X`, in
front of one word `wk`, gives `[X X X] ~ lap X`, the closing carried to the word `X` by `tail2_6` (a row of two tied to
a row of six) -/
theorem idem_of_close1 (X l : Word) {wk : Word} (h : K (tri X X wk) (tri l l (tri l l (tri l l wk)))) :
    K (tri X X X) (tri l l (tri l l (tri l l X))) :=
  Spine.Shift.tail2_6 c2 pullF pullB meet nest h X

/-- **the involutory quandle's idempotent law, read with the lap, is the closing** (the other way): at `X = [p q r]`,
`[X X X] ~ lap X` gives the closing in front of every word -/
theorem close1_of_idem (l p q r : Word) {wX wP : Word}
    (cenX : K (tri (tri p q r) (tri p q r) (tri l l (tri l l (tri l l wX)))) (tri l l (tri l l (tri l l (tri (tri p q r) (tri p q r) wX)))))
    (lapP : K (tri l l (tri l l (tri l l wP))) (tri p p (tri p p (tri p p wP))))
    (h : K (tri (tri p q r) (tri p q r) (tri p q r)) (tri l l (tri l l (tri l l (tri p q r))))) : (∀ u : Word, K (tri (tri p q r) (tri p q r) u) (tri l l (tri l l (tri l l u)))) :=
  close1_of_tail c2 pullF pullB meet nest (tri p q r) l p cenX lapP (tail_of_tailX c2 pullF pullB meet nest l p q r h)

end Reduce
end ClosingDown
end Tristar3
