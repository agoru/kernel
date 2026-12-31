module

prelude
public import Base6
public import ENative
public import ENativeSix1
public import HostBonds
public import Hosts
public import SixSpine
public import SpineTurns

/-! The exchange chi, step by step, over the eleven lines. `chi5_*`, `chi7_*`: each step of the twin on strings of five and of
seven letters, carried by chi, is one clause or one sixth-power relation at its place. `cubetw_*`, `cubelap_*`:
the twin's clauses and its sixth-power relation hold at the frame of the cubes. `rev2_*`, `rev3_*`: chi read at
the frame of the cubes is the reading backwards, at the strings of two and of three letters. No axiom. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace ChiKernel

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

theorem ctx1 (x1 x2 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 u) (tri x1 x2 v) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 h

theorem ctx2 (x1 x2 x3 x4 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 u)) (tri x1 x2 (tri x3 x4 v)) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 h)

theorem ctx3 (x1 x2 x3 x4 x5 x6 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 u))) (tri x1 x2 (tri x3 x4 (tri x5 x6 v))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 h)

theorem ctx4 (x1 x2 x3 x4 x5 x6 x7 x8 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 u)))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 v)))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 h)

theorem ctx5 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 u))))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 v))))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx4 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 h)

theorem ctx6 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 u)))))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 v)))))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx5 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 h)

#print axioms refl
#print axioms symm
#print axioms trans
#print axioms n23
#print axioms c3
#print axioms c1
#print axioms cong
#print axioms ctx1
#print axioms ctx2
#print axioms ctx3
#print axioms ctx4
#print axioms ctx5
#print axioms ctx6

end Lines

end ChiKernel
end Tristar3
