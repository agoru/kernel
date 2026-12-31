module

prelude
public import Base6
public import ENative
public import ENativeSix1
public import SpineTurns

/-! Derivations of an apartness (Metatheorem 6.5 of the article), read backwards: the ties of the eleven lines that
they use, each a term over the lines alone, and the rules that the derivations from the seed `T # F` give:
collapse rules where no premise ties two letters, derived rules where one does. No relation beside the tie, no axiom. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace BackChains

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest

theorem refl (u : Word) : K u u :=
  (Base6.refl meet nest pullF u)
theorem symm {a b : Word} (hab : K a b) : K b a := meet b a b (refl carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest b) hab
theorem trans {a b c : Word} (h1 : K a b) (h2 : K b c) : K a c := meet a c b h1 (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h2)
theorem n23 (a b c d e : Word) : K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest a b c d e)
theorem c3 {u v : Word} (a b : Word) (huv : K u v) : K (tri a b u) (tri a b v) :=
  pullB a a _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest a b u a a)
    (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ a a (carry _ _ b a huv)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest a b v a a))))
theorem c1 {u v : Word} (b c : Word) (huv : K u v) : K (tri u b c) (tri v b c) :=
  pullF b b _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest b b u b c))
    (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ b c (carry _ _ b b huv)) (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest b b v b c)))
theorem cong {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') :
    K (tri u c v) (tri u' c' v') :=
  trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest c v h1) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ u' v h2) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest u' c' h3))

theorem mid1 (y x1 x2 x3 z : Word) : K (tri y x1 (tri x2 x3 z)) (tri y (tri x1 x2 x3) z) :=
  (Base6.symm meet nest pullF (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 z))

theorem mid2 (y x1 x2 x3 x4 x5 z : Word) : K (tri y x1 (tri x2 x3 (tri x4 x5 z))) (tri y (tri x1 x2 (tri x3 x4 x5)) z) :=
  (ThmEN.mid2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 x4 x5 z)

theorem snoc2 (x1 x2 x3 x4 x5 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 p q))) (tri (tri x1 x2 (tri x3 x4 x5)) p q) :=
  (ThmEN.snoc2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 x3 x4 x5 p q)

theorem kTB : K (tri T T (tri T T F)) (tri T B (tri T T T)) :=
  (Base6.symm meet nest pullF (ThmEN1.t0003 carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest))

theorem kBF : K (tri T B (tri F F F)) (tri T F (tri F F T)) :=
  (ThmEN1.t0004 carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest)

theorem kM1 : K (tri T F (tri F F T)) (tri T (tri F F F) T) :=
  (Base6.symm meet nest pullF (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F F F T))

theorem kM2 : K (tri T F (tri T F T)) (tri T (tri F T F) T) :=
  (Base6.symm meet nest pullF (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F T F T))

theorem ctx1 (x1 x2 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 u) (tri x1 x2 v) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 h

theorem mid3 (y x1 x2 x3 x4 x5 x6 x7 z : Word) : K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 z)))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) z) :=
  (ThmEN.mid3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 x4 x5 x6 x7 z)

theorem ctx2 (x1 x2 x3 x4 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 u)) (tri x1 x2 (tri x3 x4 v)) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 h)

theorem ccTF (w : Word) : K (tri T T (tri T F (tri F F w))) (tri B B (tri B T (tri T T w))) :=
  (ThmEN.ccBF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

theorem kS7 : K (tri T T (tri T T (tri T T F))) (tri F F (tri F F (tri F F F))) :=
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest F)

theorem kFT1 : K (tri T B (tri B B T)) (tri T F (tri B B B)) :=
  (Base6.symm meet nest pullF (ThmEN1.t0004 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest))

theorem kFT2 : K (tri T B (tri B B F)) (tri T T (tri B B B)) :=
  (Base6.symm meet nest pullF (ThmEN1.t0001 carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest))

theorem kR1 : K (tri T (tri T T T) F) (tri T (tri B T T) T) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T (tri T T T) F T T) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (nest T T T F T)) (carry _ _ T T (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T F T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eBTF T))) (carry _ _ T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B T T T T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T B (tri T T T) T T)) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B T T T)))))))

theorem ccFB (w : Word) : K (tri F F (tri F B (tri B B w))) (tri T T (tri T F (tri F F w))) :=
  (ThmEN.ccBF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

theorem kR2 : K (tri T (tri T T (tri F F F)) (tri B T T)) (tri T (tri F F (tri B B B)) (tri T T T)) :=
  (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T (tri F F F) (tri B T T)) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F F F (tri B T T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (Base6.exch_of carry pullF pullB meet nest eTFB (tri B T T))) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F F B (tri B T T)))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T F (tri F F B) (tri B T T))) (carry _ _ T (tri B T T) (Base6.exch_of carry pullF pullB meet nest eTFB B))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T F F (tri F B B) (tri B T T))) (symm carry pullF pullB eBTF eFTB eTFB eBFT
  eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri T F F) (tri F B B) B T T))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T F F) T (nest F B B B T)) (carry _ _ (tri T F F) T (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F B B B T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T F F) T (Base6.exch_of carry pullF pullB meet nest eFBT T)) (nest T F F (tri B B (tri B T T)) T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B T T)))) (carry _ _ T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest B B B T T))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (tri B B B) T T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (symm carry pullF pullB eBTF
  eFTB eTFB eBFT eTBF eFBT meet nest (nest F F (tri B B B) T T))) (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T (tri F F (tri B B B)) T T T))))))

theorem snoc3 (x1 x2 x3 x4 x5 x6 x7 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 p q)))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) p q) :=
  (ThmEN.snoc3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 x3 x4 x5 x6 x7 p q)

theorem kR3 : K (tri T F (tri F F (tri B B B))) (tri T T (tri T T (tri F F F))) :=
  (pullB F F _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F F F (tri B B B)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T F F F (tri B B B)))) (nest (tri T F F) F (tri B B B) F F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T F F) F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F B B B F)) (carry _ _ (tri T F F) F (Base6.exch_of carry pullF pullB meet nest eFBT F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T F F) F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B T F))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T F F) B (tri B B T) F F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB
  eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (nest T F F B (tri B B T))) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F F B (tri B B T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F (Base6.exch_of carry pullF pullB meet nest eFBT T))) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B T T)))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F B (tri B B T) T))) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eFBT T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (n23 carry pullF
  pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B B (tri B T T) T)) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B T T T))))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B B B (tri T T T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T B B B (tri T T T)))) (nest (tri T B B) B (tri T T T) F F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T B B) F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B T T T F)) (carry _ _ (tri T B B) F (Base6.exch_of carry pullF pullB meet nest eBTF F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T B B) F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T F F))) (symm
  carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T B B) T (tri T T F) F F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (nest T B B T (tri T T F))) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B B T (tri T T F)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B (Base6.exch_of carry pullF pullB meet nest eBTF F))) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T F F)))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B T (tri T T F) F))) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ T F
  (Base6.exch_of carry pullF pullB meet nest eBTF F)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T (tri T F F) F)) (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T F F F)))))))))

theorem kRb1 : K (tri T (tri T T T) B) (tri T (tri F T T) T) :=
  (kR1 carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest)

theorem kRb2 : K (tri T (tri T T (tri B B B)) (tri F T T)) (tri T (tri B B (tri F F F)) (tri T T T)) :=
  (kR2 carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest)

theorem kRb3 : K (tri T B (tri B B (tri F F F))) (tri T T (tri T T (tri B B B))) :=
  (kR3 carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest)

theorem kRc1 : K (tri B (tri B B B) F) (tri B (tri T B B) B) :=
  (kR1 carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest)

theorem kRc2 : K (tri B (tri B B (tri F F F)) (tri T B B)) (tri B (tri F F (tri T T T)) (tri B B B)) :=
  (kR2 carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest)

theorem kRc3 : K (tri B F (tri F F (tri T T T))) (tri B B (tri B B (tri F F F))) :=
  (kR3 carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest)

#print axioms refl
#print axioms symm
#print axioms trans
#print axioms n23
#print axioms c3
#print axioms c1
#print axioms cong
#print axioms mid1
#print axioms mid2
#print axioms snoc2
#print axioms kTB
#print axioms kBF
#print axioms kM1
#print axioms kM2
#print axioms ctx1
#print axioms mid3
#print axioms ctx2
#print axioms ccTF
#print axioms kS7
#print axioms kFT1
#print axioms kFT2
#print axioms kR1
#print axioms ccFB
#print axioms kR2
#print axioms snoc3
#print axioms kR3
#print axioms kRb1
#print axioms kRb2
#print axioms kRb3
#print axioms kRc1
#print axioms kRc2
#print axioms kRc3

/-! ### The derivations of an apartness, read backwards

Each rule for the apartness `#` is the contrapositive of a law (Metatheorem 6.5), and each step of a derivation from the
seed `T # F` takes one `#` premise. Read backwards, a derivation of `u # v` is a derivation from `K u v` to `K T F`,
step by step: a word put in front or behind is a pull, a word taken out of a context a carry, a transport along a tie or
the symmetry a meet (or the transitivity), the seed the conclusion. -/

/-- F ~ T collapses the letters: the meet with T ~ T -/
theorem col_FT (k : K F T) : K T F := meet T F T (refl carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T) k

/-- T ~ B collapses the letters: carried inside T _ TTT, met with TTTTF ~ TBTTT, pulled out of T T and T T T -/
theorem col_TB (k : K T B) : K T F :=
  pullF T T T F (pullF T T _ _ (meet _ _ _ (carry T B T (tri T T T) k) (kTB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- B ~ F collapses the letters: carried inside T _ FFT, met with TBFFF ~ TFFFT, pulled out of T B and F F -/
theorem col_BF (k : K B F) : K T F :=
  pullF F F T F (pullF T B _ _ (meet _ _ _ (carry B F T (tri F F T) k) (kBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- B ~ T collapses the letters: the meet with T ~ T, then `col_TB` -/
theorem col_BT (k : K B T) : K T F := col_TB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (meet T B T (refl carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T) k)

/-- F ~ B collapses the letters: the meet with B ~ B, then `col_BF` -/
theorem col_FB (k : K F B) : K T F := col_BF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (meet B F B (refl carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B) k)

/-- FFF ~ FTF collapses the letters: carried inside T _ T, met with the regroupings of TFTFT and TFFFT, pulled out of
T F and behind F T, then the meet with T ~ T -/
theorem col_FFF_FTF (k : K (tri F F F) (tri F T F)) : K T F :=
  meet T F T (refl carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T) (pullB F T F T (pullF T F _ _ (meet _ _ _ (kM1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (meet _ _ _ (kM2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (carry _ _ T T k)))))

/-- the cancellation at sigma_7 at the letters: T^7 ~ F^7 collapses the letters (met with the lap T^6 F ~ F^7, pulled
out of T T three times) -/
theorem col_sigma7 (k : K (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F)))) : K T F :=
  pullF T T T F (pullF T T _ _ (pullF T T _ _ (meet _ _ _ k (kS7 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest))))

/-- F ~ T collapses the letters with no meet with a tie of a word with itself: carried inside T _ BBB, along
TBBBT ~ TFBBB, met with TBBBF ~ TTBBB, pulled out of T B and B B -/
theorem col_FT_kept (k : K F T) : K T F :=
  pullF B B T F (pullF T B _ _ (meet _ _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (kFT1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest) (carry F T T (tri B B B) k)) (kFT2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-! The same with no meet with a tie of a word with itself: each ordered pair of letters, through one carry, one meet
with a written tie and one pull at each step. -/
/-- TTT ~ BTT collapses the letters: carried inside T _ T, met with the tie, pulled out of T TTT, then T ~ F -/
theorem col_R1 (k : K (tri T T T) (tri B T T)) : K T F :=
  pullF T (tri T T T) T F (meet _ _ _ (carry _ _ T T k) (kR1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest))

/-- TTFFF ~ FFBBB collapses the letters: carried inside T _ TTT, met with the tie, pulled out of T TTFFF -/
theorem col_R2 (k : K (tri T T (tri F F F)) (tri F F (tri B B B))) : K T F :=
  col_R1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF T (tri T T (tri F F F)) _ _ (meet _ _ _ (carry (tri T T (tri F F F)) (tri F F (tri B B B)) T (tri T T T) k) (kR2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- F ~ T collapses the letters: carried inside T _ TTFFF, met with the tie, pulled out of T F -/
theorem col_FT_right (k : K F T) : K T F :=
  col_R2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF T F _ _ (meet _ _ _ (carry F T T (tri T T (tri F F F)) k) (kR3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- TTT ~ FTT collapses the letters: carried inside T _ T, met with the tie, pulled out of T TTT, then T ~ B -/
theorem col_Rb1 (k : K (tri T T T) (tri F T T)) : K T F :=
  col_TB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF T (tri T T T) T B (meet _ _ _ (carry _ _ T T k) (kRb1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- TTBBB ~ BBFFF collapses the letters: carried inside T _ TTT, met with the tie, pulled out of T TTBBB -/
theorem col_Rb2 (k : K (tri T T (tri B B B)) (tri B B (tri F F F))) : K T F :=
  col_Rb1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF T (tri T T (tri B B B)) _ _ (meet _ _ _ (carry (tri T T (tri B B B)) (tri B B (tri F F F)) T (tri T T T) k) (kRb2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- B ~ T collapses the letters: carried inside T _ TTBBB, met with the tie, pulled out of T B -/
theorem col_BT_right (k : K B T) : K T F :=
  col_Rb2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF T B _ _ (meet _ _ _ (carry B T T (tri T T (tri B B B)) k) (kRb3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- BBB ~ TBB collapses the letters: carried inside B _ B, met with the tie, pulled out of B BBB, then B ~ F -/
theorem col_Rc1 (k : K (tri B B B) (tri T B B)) : K T F :=
  col_BF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF B (tri B B B) B F (meet _ _ _ (carry _ _ B B k) (kRc1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- BBFFF ~ FFTTT collapses the letters: carried inside B _ BBB, met with the tie, pulled out of B BBFFF -/
theorem col_Rc2 (k : K (tri B B (tri F F F)) (tri F F (tri T T T))) : K T F :=
  col_Rc1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF B (tri B B (tri F F F)) _ _ (meet _ _ _ (carry (tri B B (tri F F F)) (tri F F (tri T T T)) B (tri B B B) k) (kRc2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))

/-- F ~ B collapses the letters: carried inside B _ BBFFF, met with the tie, pulled out of B F -/
theorem col_FB_right (k : K F B) : K T F :=
  col_Rc2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (pullF B F _ _ (meet _ _ _ (carry F B B (tri B B (tri F F F)) k) (kRc3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest)))
#print axioms col_FT
#print axioms col_TB
#print axioms col_BF
#print axioms col_BT
#print axioms col_FB
#print axioms col_FFF_FTF
#print axioms col_sigma7
#print axioms col_FT_kept
#print axioms col_R1
#print axioms col_R2
#print axioms col_FT_right
#print axioms col_Rb1
#print axioms col_Rb2
#print axioms col_BT_right
#print axioms col_Rc1
#print axioms col_Rc2
#print axioms col_FB_right

end Lines

end BackChains
end Tristar3
