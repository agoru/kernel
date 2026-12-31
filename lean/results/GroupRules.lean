module

prelude
public import Parts
public import GroupReading
public import Base6
public import ENative
public import SpineTurns

/-! The group reading written out at named congruences. Each theorem is a term over the eleven lines alone, with no
axiom. A premise is a tie of written words or of its word
variables, a hypothesis of that theorem alone, so a theorem with a premise is a derived rule. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace GroupRules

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
theorem glue (a b c d e : Word) : K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  (ThmEN.glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest a b c d e)
theorem c3 {u v : Word} (a b : Word) (huv : K u v) : K (tri a b u) (tri a b v) :=
  pullB a a _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest a b u a a)
    (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ a a (carry _ _ b a huv)) (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest a b v a a))))
theorem c1 {u v : Word} (b c : Word) (huv : K u v) : K (tri u b c) (tri v b c) :=
  pullF b b _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest b b u b c))
    (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ b c (carry _ _ b b huv)) (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest b b v b c)))
theorem cong {u u' c c' v v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v') :
    K (tri u c v) (tri u' c' v') :=
  trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest c v h1) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ u' v h2) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest u' c' h3))

theorem twolen_word_TF (w v : Word) (h1 : K T w) (h2 : K (tri w F (tri F F v)) (tri F F (tri F w v))) :
    K B T :=
  (pullB v v _ _ (pullF F F _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F B v v)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (carry _ _ F v (pullF F F _ _ (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest ((Base6.exch_of carry pullF pullB meet nest eTFB) v)) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F (tri F F v) h1) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h2 (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F v (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)))))))) (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F T v v)))))

theorem twolen_word_third_TF (w v : Word) (h1 : K T w) (h2 : K (tri w F (tri F F v)) (tri F F (tri F w v))) :
    K F T :=
  GroupReading.third_of_two carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (twolen_word_TF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w v h1 h2)

theorem twolen_word_TB (w v : Word) (h1 : K T w) (h2 : K (tri w B (tri B B v)) (tri B B (tri B w v))) :
    K F T :=
  twolen_word_TF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w v h1 h2

theorem twolen_word_third_TB (w v : Word) (h1 : K T w) (h2 : K (tri w B (tri B B v)) (tri B B (tri B w v))) :
    K B T :=
  GroupReading.third_of_two carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (twolen_word_TB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w v h1 h2)

theorem twolen_word_FT (w v : Word) (h1 : K F w) (h2 : K (tri w T (tri T T v)) (tri T T (tri T w v))) :
    K B F :=
  twolen_word_TF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w v h1 h2

theorem twolen_word_third_FT (w v : Word) (h1 : K F w) (h2 : K (tri w T (tri T T v)) (tri T T (tri T w v))) :
    K T F :=
  GroupReading.third_of_two carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (twolen_word_FT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w v h1 h2)

theorem twolen_word_FB (w v : Word) (h1 : K F w) (h2 : K (tri w B (tri B B v)) (tri B B (tri B w v))) :
    K T F :=
  twolen_word_TF carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w v h1 h2

theorem twolen_word_third_FB (w v : Word) (h1 : K F w) (h2 : K (tri w B (tri B B v)) (tri B B (tri B w v))) :
    K B F :=
  GroupReading.third_of_two carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (twolen_word_FB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w v h1 h2)

theorem twolen_word_BT (w v : Word) (h1 : K B w) (h2 : K (tri w T (tri T T v)) (tri T T (tri T w v))) :
    K F B :=
  twolen_word_TF carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w v h1 h2

theorem twolen_word_third_BT (w v : Word) (h1 : K B w) (h2 : K (tri w T (tri T T v)) (tri T T (tri T w v))) :
    K T B :=
  GroupReading.third_of_two carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (twolen_word_BT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w v h1 h2)

theorem twolen_word_BF (w v : Word) (h1 : K B w) (h2 : K (tri w F (tri F F v)) (tri F F (tri F w v))) :
    K T B :=
  twolen_word_TF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w v h1 h2

theorem twolen_word_third_BF (w v : Word) (h1 : K B w) (h2 : K (tri w F (tri F F v)) (tri F F (tri F w v))) :
    K F B :=
  GroupReading.third_of_two carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (twolen_word_BF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w v h1 h2)

theorem twolen3_third_TF_eleven (h1 : K T (tri F F F)) :
    K F T :=
  GroupReading.third_of_two carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (GroupReading.twolen3_eleven carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen3_TB (h1 : K T (tri B B B)) :
    K F T :=
  GroupReading.twolen3_eleven carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h1

theorem twolen3_third_TB (h1 : K T (tri B B B)) :
    K B T :=
  GroupReading.third_of_two carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (twolen3_TB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen3_FT (h1 : K F (tri T T T)) :
    K B F :=
  GroupReading.twolen3_eleven carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest h1

theorem twolen3_third_FT (h1 : K F (tri T T T)) :
    K T F :=
  GroupReading.third_of_two carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (twolen3_FT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen3_FB (h1 : K F (tri B B B)) :
    K T F :=
  GroupReading.twolen3_eleven carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h1

theorem twolen3_third_FB (h1 : K F (tri B B B)) :
    K B F :=
  GroupReading.third_of_two carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (twolen3_FB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen3_BT (h1 : K B (tri T T T)) :
    K F B :=
  GroupReading.twolen3_eleven carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest h1

theorem twolen3_third_BT (h1 : K B (tri T T T)) :
    K T B :=
  GroupReading.third_of_two carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (twolen3_BT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen3_BF (h1 : K B (tri F F F)) :
    K T B :=
  GroupReading.twolen3_eleven carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h1

theorem twolen3_third_BF (h1 : K B (tri F F F)) :
    K F B :=
  GroupReading.third_of_two carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (twolen3_BF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen5_third_TF_eleven (h1 : K T (tri F F (tri F F F))) :
    K F T :=
  GroupReading.third_of_two carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest (GroupReading.twolen5_eleven carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen5_TB (h1 : K T (tri B B (tri B B B))) :
    K F T :=
  GroupReading.twolen5_eleven carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h1

theorem twolen5_third_TB (h1 : K T (tri B B (tri B B B))) :
    K B T :=
  GroupReading.third_of_two carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest (twolen5_TB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen5_FT (h1 : K F (tri T T (tri T T T))) :
    K B F :=
  GroupReading.twolen5_eleven carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest h1

theorem twolen5_third_FT (h1 : K F (tri T T (tri T T T))) :
    K T F :=
  GroupReading.third_of_two carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (twolen5_FT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen5_FB (h1 : K F (tri B B (tri B B B))) :
    K T F :=
  GroupReading.twolen5_eleven carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h1

theorem twolen5_third_FB (h1 : K F (tri B B (tri B B B))) :
    K B F :=
  GroupReading.third_of_two carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest (twolen5_FB carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen5_BT (h1 : K B (tri T T (tri T T T))) :
    K F B :=
  GroupReading.twolen5_eleven carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest h1

theorem twolen5_third_BT (h1 : K B (tri T T (tri T T T))) :
    K T B :=
  GroupReading.third_of_two carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest (twolen5_BT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem twolen5_BF (h1 : K B (tri F F (tri F F F))) :
    K T B :=
  GroupReading.twolen5_eleven carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h1

theorem twolen5_third_BF (h1 : K B (tri F F (tri F F F))) :
    K F B :=
  GroupReading.third_of_two carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest (twolen5_BF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest h1)

theorem snoc1 (x1 x2 x3 p q : Word) : K (tri x1 x2 (tri x3 p q)) (tri (tri x1 x2 x3) p q) :=
  (Base6.symm meet nest pullF (ThmEN.glue carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 x3 p q))

theorem snoc2 (x1 x2 x3 x4 x5 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 p q))) (tri (tri x1 x2 (tri x3 x4 x5)) p q) :=
  (ThmEN.snoc2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 x3 x4 x5 p q)

theorem snoc3 (x1 x2 x3 x4 x5 x6 x7 p q : Word) : K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 p q)))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) p q) :=
  (ThmEN.snoc3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 x3 x4 x5 x6 x7 p q)

theorem mid1 (y x1 x2 x3 z : Word) : K (tri y x1 (tri x2 x3 z)) (tri y (tri x1 x2 x3) z) :=
  (Base6.symm meet nest pullF (ThmEN.n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 z))

theorem mid2 (y x1 x2 x3 x4 x5 z : Word) : K (tri y x1 (tri x2 x3 (tri x4 x5 z))) (tri y (tri x1 x2 (tri x3 x4 x5)) z) :=
  (ThmEN.mid2 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 x4 x5 z)

theorem mid3 (y x1 x2 x3 x4 x5 x6 x7 z : Word) : K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 z)))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) z) :=
  (ThmEN.mid3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 x4 x5 x6 x7 z)

theorem twolen7_TF (h1 : K T (tri F F (tri F F (tri F F F)))) :
    K B T :=
  twolen_word_TF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest _ F h1 (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest F F (tri F F (tri F F F)) F (tri F F F)) (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (tri F F (tri F F F)) F (tri F F F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (nest F F (tri F F F) F (tri F F F))) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F (tri F (tri F F F) F) F F F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (nest F (tri F F F) F F F))) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (carry _ _ F F (nest F F F F F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (tri F F F) F F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF
  pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (nest F F F F F)))) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F F F F))))))))

theorem twolen7_third_TF (h1 : K T (tri F F (tri F F (tri F F F)))) :
    K F T :=
  twolen_word_third_TF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest _ F h1 (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (nest F F (tri F F (tri F F F)) F (tri F F F)) (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (tri F F (tri F F F)) F (tri F F F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (nest F F (tri F F F) F (tri F F F))) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (symm carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F (tri F (tri F F F) F) F F F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (nest F (tri F F F) F F F))) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (carry _ _ F F (nest F F F F F))))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (tri F F F) F F))) (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry
  pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (nest F F F F F)))) (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (carry _ _ F F (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F (n23 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest F F F F F))))))))

theorem ctx1 (x1 x2 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 u) (tri x1 x2 v) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 h

theorem ccBF (w : Word) : K (tri B B (tri B F (tri F F w))) (tri T T (tri T B (tri B B w))) :=
  (ThmEN.ccBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w)

theorem mid4 (y x1 x2 x3 x4 x5 x6 x7 x8 x9 z : Word) : K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 z))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 x9)))) z) :=
  (ThmEN.mid4 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 z)

theorem ctx2 (x1 x2 x3 x4 : Word) {u v : Word} (h : K u v) : K (tri x1 x2 (tri x3 x4 u)) (tri x1 x2 (tri x3 x4 v)) :=
  c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x1 x2 (ctx1 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest x3 x4 h)

theorem ccTB (w : Word) : K (tri T T (tri T B (tri B B w))) (tri F F (tri F T (tri T T w))) :=
  (Base6.symm meet nest pullF (Spine.Centre.turn1_a carry pullF pullB meet nest eFTB w))

theorem ccTF (w : Word) : K (tri T T (tri T F (tri F F w))) (tri B B (tri B T (tri T T w))) :=
  (ThmEN.ccBF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

theorem lapF (w : Word) : K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  (ThmEN.lapF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w)

theorem lapTF (w : Word) : K (tri T T (tri T T (tri T T w))) (tri F F (tri F F (tri F F w))) :=
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

theorem far_step (u v : Word) (h1 : K u v) :
    K (tri T T (tri T T (tri T T u))) (tri F F (tri F F (tri F F v))) :=
  (trans carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T (c3 carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest T T h1))) (lapTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest v))

#print axioms refl
#print axioms symm
#print axioms trans
#print axioms n23
#print axioms glue
#print axioms c3
#print axioms c1
#print axioms cong
#print axioms twolen_word_TF
#print axioms twolen_word_third_TF
#print axioms twolen_word_TB
#print axioms twolen_word_third_TB
#print axioms twolen_word_FT
#print axioms twolen_word_third_FT
#print axioms twolen_word_FB
#print axioms twolen_word_third_FB
#print axioms twolen_word_BT
#print axioms twolen_word_third_BT
#print axioms twolen_word_BF
#print axioms twolen_word_third_BF
#print axioms twolen3_third_TF_eleven
#print axioms twolen3_TB
#print axioms twolen3_third_TB
#print axioms twolen3_FT
#print axioms twolen3_third_FT
#print axioms twolen3_FB
#print axioms twolen3_third_FB
#print axioms twolen3_BT
#print axioms twolen3_third_BT
#print axioms twolen3_BF
#print axioms twolen3_third_BF
#print axioms twolen5_third_TF_eleven
#print axioms twolen5_TB
#print axioms twolen5_third_TB
#print axioms twolen5_FT
#print axioms twolen5_third_FT
#print axioms twolen5_FB
#print axioms twolen5_third_FB
#print axioms twolen5_BT
#print axioms twolen5_third_BT
#print axioms twolen5_BF
#print axioms twolen5_third_BF
#print axioms snoc1
#print axioms snoc2
#print axioms snoc3
#print axioms mid1
#print axioms mid2
#print axioms mid3
#print axioms twolen7_TF
#print axioms twolen7_third_TF
#print axioms ctx1
#print axioms ccBF
#print axioms mid4
#print axioms ctx2
#print axioms ccTB
#print axioms ccTF
#print axioms lapF
#print axioms lapTF
#print axioms far_step

end Lines

section OverPrelude
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)
include pushM pullM sym eBTF eFTB eTFB eBFT eTBF eFBT nest tsen trans

/-- The rule `twolen3_third_TF_eleven` over the lines of the prelude: its statement, its proof that rule applied, each
line the prelude does not write given by its theorem (`PreludeLines`). -/
theorem twolen3_third_TF (h1 : K T (tri F F F)) :
    K F T :=
  twolen3_third_TF_eleven pushM (PreludeLines.pullF_of pushM pullM sym nest trans) (PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (PreludeLines.meet_of sym trans) nest h1

/-- The rule `twolen5_third_TF_eleven` over the lines of the prelude: its statement, its proof that rule applied, each
line the prelude does not write given by its theorem (`PreludeLines`). -/
theorem twolen5_third_TF (h1 : K T (tri F F (tri F F F))) :
    K F T :=
  twolen5_third_TF_eleven pushM (PreludeLines.pullF_of pushM pullM sym nest trans) (PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (PreludeLines.meet_of sym trans) nest h1

end OverPrelude

end GroupRules
end Tristar3
