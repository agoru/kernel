module

prelude
public import Base6
public import Any3
public import ENative
public import Ties

/-! Ties over the eleven lines of the readings, each a term over the lines alone (no `Init`, no inductive type, no
recursor, no axiom); the lines are the nine of `Nine.lean` with the six exchanges and the meet (`eleven.py`), word for
word, and each exchange step is an exchange of the prelude, a closed tie at its pivot, at the word of the step
(`Base6.exch_of`). -/

public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace ThmEN1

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
theorem glue (a b c d e : Word) : K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  (ThmEN.glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest a b c d e)
theorem c3 {u v : Word} (a b : Word) (huv : K u v) : K (tri a b u) (tri a b v) :=
  pullB a a _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest a b u a a)
    (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ a a (carry _ _ b a huv)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest a b v a a))))

theorem mid2 (y x1 x2 x3 x4 x5 z : Word) : K (tri y x1 (tri x2 x3 (tri x4 x5 z))) (tri y (tri x1 x2 (tri x3 x4 x5)) z) :=
  (ThmEN.mid2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 x4 x5 z)

theorem snoc2 (x1 x2 x3 x4 x5 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 p q))) (tri (tri x1 x2 (tri x3 x4 x5)) p q) :=
  (ThmEN.snoc2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 x3 x4 x5 p q)

theorem t0001 : K (tri T T (tri F F F)) (tri T F (tri F F B)) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T T (tri F F F) T T) (carry _ _ T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T F F F T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB T)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F F B T))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T F (tri F F B) T T))))))

theorem t0003 : K (tri T F (tri T T T)) (tri T T (tri T T B)) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T F (tri T T T) T T) (carry _ _ T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F T T T T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eFTB T)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T B T))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T T (tri T T B) T T))))))

theorem t0004 : K (tri T F (tri B B B)) (tri T B (tri B B T)) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T F (tri B B B) T T) (carry _ _ T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F B B B T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (Base6.exch_of carry pullF pullB meet nest eFBT T)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B T T))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T B (tri B B T) T T))))))

theorem ctx1 (x1 x2 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 u) (tri x1 x2 v) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 h

theorem ccBF (w : Word) : K (tri B B (tri B F (tri F F w))) (tri T T (tri T B (tri B B w))) :=
  (ThmEN.ccBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w)

theorem mid3 (y x1 x2 x3 x4 x5 x6 x7 z : Word) : K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 z)))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) z) :=
  (ThmEN.mid3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 x4 x5 x6 x7 z)

theorem ctx2 (x1 x2 x3 x4 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 u)) (tri x1 x2 (tri x3 x4 v)) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 h)

theorem ccTB (w : Word) : K (tri T T (tri T B (tri B B w))) (tri F F (tri F T (tri T T w))) :=
  (ThmEN.ccBF carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

theorem lapB (w : Word) : K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

theorem snoc3 (x1 x2 x3 x4 x5 x6 x7 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 p q)))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) p q) :=
  (ThmEN.snoc3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 x3 x4 x5 x6 x7 p q)

theorem t0027 : K (tri T T (tri T F F)) (tri B B (tri T T T)) :=
  (pullB B B _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eBTF F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest B T (tri T T F) B B) (carry _ _ B B (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T F B)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eBTF B))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B T T T B))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest B B (tri T T T) B B))))))

theorem t0077 : K (tri T T (tri T T (tri T T F))) (tri F T (tri T T (tri T T T))) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T T (tri T T F)))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T T T T (tri T T F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T T T) T (tri T T F) T T) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T F T)) (carry _ _ (tri T T T) T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eBTF T)))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B T T T T))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T T T) B (tri T T T) T T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest
  (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (nest T T T B (tri T T T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T B (tri T T T))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eFTB (tri T T T)))))))))

theorem t0085 : K (tri F T (tri T T (tri T T T))) (tri B B (tri B B (tri B B F))) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (Base6.exch_of carry pullF pullB meet nest eFTB (tri T T T))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T B (tri T T T))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T T T B (tri T T T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T T T) B (tri T T T) T T) (carry _ _ (tri T T T) T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B T T T T))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (Base6.exch_of carry pullF pullB meet nest eBTF T)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T F T))) (symm carry pullF pullB eBTF eFTB eTFB
  eBFT eTBF eFBT meet nest (nest (tri T T T) T (tri T T F) T T)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (nest T T T T (tri T T F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T T (tri T T F))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (lapB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F))))))))

theorem snoc4 (x1 x2 x3 x4 x5 x6 x7 x8 x9 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 p q))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 x9)))) p q) :=
  trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (snoc3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 p q)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 x9))) p q))

theorem snoc5 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 p q)))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 x11))))) p q) :=
  trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (snoc4 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 p q)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 x11)))) p q))

theorem snoc6 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 p q))))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 x13)))))) p q) :=
  trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (snoc5 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 p q)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 x13))))) p q))

theorem ctx3 (x1 x2 x3 x4 x5 x6 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 u))) (tri x1 x2 (tri x3 x4 (tri x5 x6 v))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 h)

theorem ctx4 (x1 x2 x3 x4 x5 x6 x7 x8 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 u)))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 v)))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 h)

theorem ctx5 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 u))))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 v))))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx4 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 h)

theorem snoc7 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 p q)))))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 x15))))))) p q) :=
  trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (snoc6 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 p q)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 x15)))))) p q))

theorem snoc8 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 (tri x17 p q))))))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 x17)))))))) p q) :=
  trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (snoc7 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 p q)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 x17))))))) p q))

theorem ctx6 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 u)))))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 v)))))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx5 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 h)

theorem ctx7 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 u))))))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 v))))))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx6 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 h)

theorem ctx8 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 u)))))))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 v)))))))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx7 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 h)

theorem ctx9 (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 (tri x17 x18 u))))))))) (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 (tri x17 x18 v))))))))) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx8 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 h)

theorem t0328 (w1 : Word) : K (tri F F (tri T T (tri T B w1))) (tri T T (tri B B (tri B F w1))) :=
  (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (mid2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F T T T B w1) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ F w1 (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eFTB B)))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (mid2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F T T T B B w1)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eFTB (tri B B w1)))) (ctx1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eTBF w1))))))

theorem t0363 : K (tri T T (tri T F B)) (tri B F (tri T T T)) :=
  (pullB B B _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eBTF B))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest B T (tri T T B) B B) (carry _ _ B B (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T B B)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (Base6.exch_of carry pullF pullB meet nest eFTB B))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F T T T B))) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest B F (tri T T T) B B))))))

theorem t0376 : K (tri T T (tri T T (tri B B B))) (tri F F (tri T T (tri T B F))) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T T (tri B B B)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T T T T (tri B B B)))) (nest (tri T T T) T (tri B B B) T T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B B B T)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (Base6.exch_of carry pullF pullB meet nest eTBF T)) (carry _ _ (tri T T T) T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B F T)))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T T T) B (tri B B F) T T)) (trans
  carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (nest T T T B (tri B B F))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T B (tri B B F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (Base6.exch_of carry pullF pullB meet nest eTBF F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B F F)))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T B (tri B B F) F))))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (carry _ _ T F (Base6.exch_of carry pullF pullB meet nest eTBF F)))
  (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B B (tri B F F) F)) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B F F F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (Base6.exch_of carry pullF pullB meet nest eTBF (tri F F F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B (Base6.exch_of carry pullF pullB meet nest eBFT F))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F F T F))))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB
  eTFB eBFT eTBF eFBT meet nest B B F (tri F F T) F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (carry _ _ B F (Base6.exch_of carry pullF pullB meet nest eBFT T))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B F F (tri F T T) F)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B F (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F T T F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (Base6.exch_of carry pullF pullB meet nest eBFT (tri T T F))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (Base6.exch_of carry pullF pullB meet nest eFTB F)))))))))

theorem t0378 : K (tri T T (tri T T (tri B B B))) (tri B F (tri F F (tri T T F))) :=
  (pullB T T _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T T (tri B B B)))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest T T T T (tri B B B))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T T T) T (tri B B B) T T) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B B B T)) (carry _ _ (tri T T T) T (Base6.exch_of carry pullF pullB meet nest eTBF T))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ (tri T T T) T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B F T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest (tri T T T) B (tri B B F) T T))
  (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (nest T T T B (tri B B F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T T B (tri B B F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (Base6.exch_of carry pullF pullB meet nest eTBF F))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B B F F)))))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T B (tri B B F) F))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (carry _ _ T F (Base6.exch_of carry pullF pullB meet nest eTBF F)))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet
  nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B B (tri B F F) F)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T B (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B F F F))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (Base6.exch_of carry pullF pullB meet nest eTBF (tri F F F)))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B (Base6.exch_of carry pullF pullB meet nest eBFT F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F F T F)))) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B B F (tri F F T) F))))) (trans
  carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (carry _ _ B F (Base6.exch_of carry pullF pullB meet nest eBFT T))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B F F (tri F T T) F)) (ThmEN.c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest B F (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F T T F)))))))))

#print axioms refl
#print axioms symm
#print axioms trans
#print axioms glue
#print axioms c3
#print axioms mid2
#print axioms snoc2
#print axioms t0001
#print axioms t0003
#print axioms t0004
#print axioms ctx1
#print axioms ccBF
#print axioms mid3
#print axioms ctx2
#print axioms ccTB
#print axioms lapB
#print axioms snoc3
#print axioms t0027
#print axioms t0077
#print axioms t0085
#print axioms snoc4
#print axioms snoc5
#print axioms snoc6
#print axioms ctx3
#print axioms ctx4
#print axioms ctx5
#print axioms snoc7
#print axioms snoc8
#print axioms ctx6
#print axioms ctx7
#print axioms ctx8
#print axioms ctx9
#print axioms t0328
#print axioms t0363
#print axioms t0376
#print axioms t0378

end Lines

end ThmEN1
end Tristar3
