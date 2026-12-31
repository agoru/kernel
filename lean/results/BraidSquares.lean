module

prelude
public import Base6

/-! The braid relation from the congruence of squares: at two letters `a`, `b`,
the premise `[a a w0] ~ [b b w0]`, in front of one word, gives `[a b a] ~ [b a b]` over the eleven lines, by two clauses and the squares in front of every word (`sq_front`) and the pull in front.
Each theorem takes the premise as a binder: a derived rule. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace BraidSquares

/-- the middle place cancels: the carry, the nest and the two pulls -/
theorem cancel_2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (p r u v : Word)
    (h : K (tri p u r) (tri p v r)) : K u v :=
  pullF p p u v (pullB r p _ _ (Base6.trans meet nest pullF (nest p p u r p)
    (Base6.trans meet nest pullF (carry _ _ p p h) (Base6.symm meet nest pullF (nest p p v r p)))))

/-- the squares of two words, tied in front of one word, is tied in front of every word -/
theorem sq_front {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (u v w : Word)
    (h : K (tri u u w) (tri v v w)) :
    ∀ q : Word, K (tri u u q) (tri v v q) :=
  fun q => (pullF w w (tri u u q) (tri v v q) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest w w u u q)) (carry (tri w u u) (tri w v v) w q (pullB w w (tri w u u) (tri w v v) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest w u u w w) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest w u u w w)) (carry (tri u u w) (tri v v w) w w h)) (Base6.n23 carry pullF pullB meet nest w v v w w))) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest w v v w w)))))) (Base6.n23 carry pullF pullB meet nest w w v v q)))

variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest

/-- `[T T w0] ~ [F F w0]` gives the braid relation `[T F T] ~ [F T F]`: 5 steps, the clauses eBTF eBFT, then the pull along `F F` -/
theorem braid_TF (w0 : Word) (h : K (tri T T w0) (tri F F w0)) :
    K (tri T F T) (tri F T F) :=
  (pullF F F (tri T F T) (tri F T F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (BraidSquares.sq_front carry pullF pullB meet nest T F w0 (Base6.symm meet nest pullF (Base6.symm meet nest pullF h)) (tri T F T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBTF)) T)) (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri B T (tri T T T)) (tri B F (tri F T T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B T (tri T T T) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest T T T T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (BraidSquares.sq_front carry pullF pullB meet nest T F w0 h (tri T T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri F T T) T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri B F (tri F T T)) (tri (tri B F F) F F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F T T))) (carry _ _ T T (Base6.symm meet nest pullF
  (nest B F F T T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B F F) T T T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri B F F) (BraidSquares.sq_front carry pullF pullB meet nest T F w0 h T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B F F) F F T)))))) (nest B F F F F)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F F F) (Base6.exch_of carry pullF pullB meet nest eBFT F)))))

/-- `[T T w0] ~ [B B w0]` gives the braid relation `[T B T] ~ [B T B]`: 5 steps, the clauses eFTB eFBT, then the pull along `B B` -/
theorem braid_TB (w0 : Word) (h : K (tri T T w0) (tri B B w0)) :
    K (tri T B T) (tri B T B) :=
  (pullF B B (tri T B T) (tri B T B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (BraidSquares.sq_front carry pullF pullB meet nest T B w0 (Base6.symm meet nest pullF (Base6.symm meet nest pullF h)) (tri T B T))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFTB)) T)) (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri F T (tri T T T)) (tri F B (tri B T T)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T (tri T T T) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest T T T T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (BraidSquares.sq_front carry pullF pullB meet nest T B w0 h (tri T T T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T T T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B (tri B T T) T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri F B (tri B T T)) (tri (tri F B B) B B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B T T))) (carry _ _ T T (Base6.symm meet nest pullF
  (nest F B B T T)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F B B) T T T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri F B B) (BraidSquares.sq_front carry pullF pullB meet nest T B w0 h T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F B B) B B T)))))) (nest F B B B B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B B B) (Base6.exch_of carry pullF pullB meet nest eFBT B)))))

/-- `[F F w0] ~ [T T w0]` gives the braid relation `[F T F] ~ [T F T]`: 5 steps, the clauses eBFT eBTF, then the pull along `T T` -/
theorem braid_FT (w0 : Word) (h : K (tri F F w0) (tri T T w0)) :
    K (tri F T F) (tri T F T) :=
  (pullF T T (tri F T F) (tri T F T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (BraidSquares.sq_front carry pullF pullB meet nest F T w0 (Base6.symm meet nest pullF (Base6.symm meet nest pullF h)) (tri F T F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eBFT)) F)) (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri B F (tri F F F)) (tri B T (tri T F F)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri F F F) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.n23 carry pullF pullB meet nest F F F F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (BraidSquares.sq_front carry pullF pullB meet nest F T w0 h (tri F F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B T (tri T F F) T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri B T (tri T F F)) (tri (tri B T T) T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T F F))) (carry _ _ T T (Base6.symm meet nest pullF
  (nest B T T F F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B T T) F F T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri B T T) (BraidSquares.sq_front carry pullF pullB meet nest F T w0 h T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri B T T) T T T)))))) (nest B T T T T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T T T) (Base6.exch_of carry pullF pullB meet nest eBTF T)))))

/-- `[F F w0] ~ [B B w0]` gives the braid relation `[F B F] ~ [B F B]`: 5 steps, the clauses eTFB eTBF, then the pull along `B B` -/
theorem braid_FB (w0 : Word) (h : K (tri F F w0) (tri B B w0)) :
    K (tri F B F) (tri B F B) :=
  (pullF B B (tri F B F) (tri B F B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (BraidSquares.sq_front carry pullF pullB meet nest F B w0 (Base6.symm meet nest pullF (Base6.symm meet nest pullF h)) (tri F B F))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTFB)) F)) (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri T F (tri F F F)) (tri T B (tri B F F)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F F F) T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest F F F F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (BraidSquares.sq_front carry pullF pullB meet nest F B w0 h (tri F F T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F F T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B (tri B F F) T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri T B (tri B F F)) (tri (tri T B B) B B) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B F F))) (carry _ _ T T (Base6.symm meet nest pullF
  (nest T B B F F)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T B B) F F T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri T B B) (BraidSquares.sq_front carry pullF pullB meet nest F B w0 h T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T B B) B B T)))))) (nest T B B B B)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B B B) (Base6.exch_of carry pullF pullB meet nest eTBF B)))))

/-- `[B B w0] ~ [T T w0]` gives the braid relation `[B T B] ~ [T B T]`: 5 steps, the clauses eFBT eFTB, then the pull along `T T` -/
theorem braid_BT (w0 : Word) (h : K (tri B B w0) (tri T T w0)) :
    K (tri B T B) (tri T B T) :=
  (pullF T T (tri B T B) (tri T B T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (BraidSquares.sq_front carry pullF pullB meet nest B T w0 (Base6.symm meet nest pullF (Base6.symm meet nest pullF h)) (tri B T B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eFBT)) B)) (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri F B (tri B B B)) (tri F T (tri T B B)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F B (tri B B B) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.n23 carry pullF pullB meet nest B B B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (BraidSquares.sq_front carry pullF pullB meet nest B T w0 h (tri B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F T (tri T B B) T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri F T (tri T B B)) (tri (tri F T T) T T) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T B B))) (carry _ _ T T (Base6.symm meet nest pullF
  (nest F T T B B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F T T) B B T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri F T T) (BraidSquares.sq_front carry pullF pullB meet nest B T w0 h T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri F T T) T T T)))))) (nest F T T T T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T T T T) (Base6.exch_of carry pullF pullB meet nest eFTB T)))))

/-- `[B B w0] ~ [F F w0]` gives the braid relation `[B F B] ~ [F B F]`: 5 steps, the clauses eTBF eTFB, then the pull along `F F` -/
theorem braid_BF (w0 : Word) (h : K (tri B B w0) (tri F F w0)) :
    K (tri B F B) (tri F B F) :=
  (pullF F F (tri B F B) (tri F B F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (BraidSquares.sq_front carry pullF pullB meet nest B F w0 (Base6.symm meet nest pullF (Base6.symm meet nest pullF h)) (tri B F B))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest (Base6.symm meet nest pullF (Base6.symm meet nest pullF eTBF)) B)) (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri T B (tri B B B)) (tri T F (tri F B B)) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T B (tri B B B) T) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest B B B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (BraidSquares.sq_front carry pullF pullB meet nest B F w0 h (tri B B T))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B B T))) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T T F (tri F B B) T)))))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (BraidSquares.cancel_2 carry pullF pullB meet nest T T (tri T F (tri F B B)) (tri (tri T F F) F F) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (carry _ _ T T (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F B B))) (carry _ _ T T (Base6.symm meet nest pullF
  (nest T F F B B)))) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T F F) B B T) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T (tri T F F) (BraidSquares.sq_front carry pullF pullB meet nest B F w0 h T)) (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest T (tri T F F) F F T)))))) (nest T F F F F)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F F F) (Base6.exch_of carry pullF pullB meet nest eTFB F)))))

end BraidSquares
end Tristar3

#print axioms Tristar3.BraidSquares.cancel_2
#print axioms Tristar3.BraidSquares.sq_front
#print axioms Tristar3.BraidSquares.braid_TF
#print axioms Tristar3.BraidSquares.braid_TB
#print axioms Tristar3.BraidSquares.braid_FT
#print axioms Tristar3.BraidSquares.braid_FB
#print axioms Tristar3.BraidSquares.braid_BT
#print axioms Tristar3.BraidSquares.braid_BF
