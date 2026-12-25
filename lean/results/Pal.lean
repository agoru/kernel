module

prelude
public import Base6

/-! U2 gives the palindrome half, and ties two words that commute and have tied squares. The palindrome half:
`[u x u] ~ [v x v]` gives `u ~ v`. U2 is `[a b [a b w]] ~ [c d [c d w]]` gives `[a b w] ~ [c d w]`. `pal_of_U2`
derives the palindrome half from U2: a push behind, the glue and one pull. `comm_tie_U2` ties two words that commute
and have tied squares, from U2. U2 is no line of the prelude: it is a quantified premise here, so `pal_of_U2` and
`comm_tie_U2` are rules with a nested premise, and `sq_any`, whose one premise is a tie, is a derived rule. Each
theorem takes the lines it uses as hypotheses: no axiom, no `Init`, no tactic. -/

set_option autoImplicit false
set_option maxRecDepth 100000

@[expose] public section

namespace Tristar3
namespace Pal

/-- the premise of U2 at one tail gives it at every tail -/
theorem sq_any {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (a b c d w : Word) (h : K (tri a b (tri a b w)) (tri c d (tri c d w))) (z : Word) :
    K (tri a b (tri a b z)) (tri c d (tri c d z)) :=
  pullF a a (tri a b (tri a b z)) (tri c d (tri c d z)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b a b) z) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.n23 carry pullF pullB meet nest a b a b z)))) (Base6.trans meet nest pullF (carry _ _ a z (pullB w z (tri a a (tri b a b)) (tri a c (tri d c d)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri b a b) w z) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.glue_of carry pullF pullB meet nest b a b w z))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri a b w) z) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.n23 carry pullF pullB meet nest b a b w z))))) (Base6.trans meet nest pullF (carry _ _ a z h) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a c d (tri c d w) z) (Base6.c3_of carry pullF pullB meet nest _ _ a c (Base6.n23 carry pullF pullB meet nest d c d w z))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a c (tri d c d) w z) (Base6.c3_of carry pullF pullB meet nest _ _ a c (Base6.glue_of carry pullF pullB meet nest d c d w z))))))))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a c (tri d c d) z) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.n23 carry pullF pullB meet nest c d c d z)))))

/-- the palindrome half from U2: push `x w` behind, glue on both sides, U2, then pull `x w` off behind -/
theorem pal_of_U2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (U2 : ∀ a b c d w : Word, K (tri a b (tri a b w)) (tri c d (tri c d w)) → K (tri a b w) (tri c d w)) :
    ∀ u v x : Word, K (tri u x u) (tri v x v) → K u v :=
  fun u v x h => pullB x u u v (U2 u x v x u
    (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest u x u x u))
      (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ x u h)
        (Base6.glue_of carry pullF pullB meet nest v x v x u))))

/-- U2 ties two words that commute (read in front) and have tied squares (read behind) -/
theorem comm_tie_U2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b) (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (U2 : ∀ a b c d w : Word, K (tri a b (tri a b w)) (tri c d (tri c d w)) → K (tri a b w) (tri c d w))
    (s t : Word) (hc : ∀ w : Word, K (tri t s w) (tri s t w)) (hq : ∀ w : Word, K (tri w t t) (tri w s s)) :
    K t s :=
  pal_of_U2 carry pullF pullB meet nest U2 t s s (Base6.trans meet nest pullF (hc t) (hq s))

end Pal
end Tristar3

#print axioms Tristar3.Pal.sq_any
#print axioms Tristar3.Pal.pal_of_U2
#print axioms Tristar3.Pal.comm_tie_U2
