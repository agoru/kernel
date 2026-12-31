module

prelude
public import Frame

/-! The different ties, each once, from the exchanges it needs. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Root

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
  (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)
include pushM pullM sym nest tsen trans

theorem B3F_TB3 {B F T : Word} (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B F w)) (tri T B (tri B B w)) :=
  Core.every4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _

theorem B3FT_TFB3 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F T)) (tri T F (tri B B B)) :=
  trans _ _ _ (Core.every4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _)

theorem B6_F6 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri F F (tri F F (tri F F w))) :=
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  Core.every6 pushM pullM sym nest tsen trans lBF _

theorem B3F3_F3T3 {B F T : Word} (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri F F (tri F T (tri T T w))) :=
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (v4 (sym _ _ eTBF) _)) (trans _ _ _ (v4 (sym _ _ eFTB) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eFTB) _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (v4 (sym _ _ eFTB) _))))))

theorem B3F3_F3T3_2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri F F (tri F T (tri T T w))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (Core.every4 pushM pullM sym nest tsen trans eBFT _)) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eBFT _ _ _) (Core.every4 pushM pullM sym nest tsen trans eBFT _))

theorem B3F3_FT3B2 {B F T : Word} (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri F T (tri T T (tri B B w))) :=
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (v4 (sym _ _ eTBF) _)) (v4 (sym _ _ eFTB) _)))

theorem B2F3T_F2T3B {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (w : Word) :
    K (tri B B (tri F F (tri F T w))) (tri F F (tri T T (tri T B w))) :=
  trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eBFT _ _ _) (trans _ _ _ (Core.every4 pushM pullM sym nest tsen trans eBFT _) (Core.pushF pushM pullM sym nest tsen trans _ _ (Core.every4 pushM pullM sym nest tsen trans eFTB _)))

theorem B7_F3TF3 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B B))) (tri F F (tri F T (tri F F F))) :=
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (Core.pushF pushM pullM sym nest tsen trans _ _ (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eTFB) _))

theorem B6F_FB6 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B F))) (tri F B (tri B B (tri B B B))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _)) (Core.every4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _)

theorem B3F3B_FB3F3_2 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri F F B))) (tri F B (tri B B (tri F F F))) :=
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eTFB) _)) (Core.every4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _)

theorem B9_FB3T5 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B B)))) (tri F B (tri B B (tri T T (tri T T T)))) :=
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eFBT _) (Core.every4 pushM pullM sym nest tsen trans eFBT _))) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (Core.every4 pushM pullM sym nest tsen trans eFBT _)))) (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _))

theorem B9_F3B3T3 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F B (tri B B (tri T T T)))) :=
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eFBT _) (Core.every4 pushM pullM sym nest tsen trans eFBT _))) (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _)))

theorem B9_F3T3F3 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F T (tri T T (tri F F F)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eFBT _) (Core.every4 pushM pullM sym nest tsen trans eFBT _))) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eBTF _) (Core.every4 pushM pullM sym nest tsen trans eBTF _))) (Core.in4 pushM pullM sym nest tsen trans eBTF _ _ _)))))

theorem B6F3_F3B6 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri F F F)))) (tri F F (tri F B (tri B B (tri B B B)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eTBF) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _))))) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _ _ _) (pf _ _ (v4 (sym _ _ eFBT) _))))

theorem B6F3_F3T6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F F)))) (tri F F (tri F T (tri T T (tri T T T)))) :=
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFT := Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (Core.pushF pushM pullM sym nest tsen trans _ _ (Core.end6 pushM pullM sym nest tsen trans lFT _))

theorem B3F3B3_F3B3F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F (tri F F (tri B B B)))) (tri F F (tri F B (tri B B (tri F F F)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (v4 eBFT _) (pf _ _ (Core.end4 pushM pullM sym nest tsen trans eTBF _)))) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eBFT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (v4 eBFT _) (pf _ _ (Core.in4 pushM pullM sym nest tsen trans eTBF _ _ _)))))

theorem B3F3B3_T3F6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F (tri F F (tri B B B)))) (tri T T (tri T F (tri F F (tri F F F)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFTB _ _ _) (trans _ _ _ (v4 eFTB _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lBF _)))))))

theorem B3F3T3_T3F3B3 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri B B (tri B F (tri F F (tri T T T)))) (tri T T (tri T F (tri F F (tri B B B)))) :=
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eFTB _) (v4 eFTB _))) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFTB _ _ _) (v4 eBTF _)))) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eBTF _ _ _) (v4 eBTF _))

theorem B3F2T3F_T2F3TB3 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F (tri F T (tri T T F)))) (tri T T (tri F F (tri F T (tri B B B)))) :=
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _)))))))

theorem B3FT3B2_FT3B2T3 {B F T : Word} (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F (tri T T (tri T B B)))) (tri F T (tri T T (tri B B (tri T T T)))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFTB) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eFTB) _)))) (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _ _ _) (trans _ _ _ (pf _ _ (v4 (sym _ _ eTBF) _)) (v4 (sym _ _ eFTB) _))))

theorem B3FT3F2_TF3T2B3 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F (tri T T (tri T F F)))) (tri T F (tri F F (tri T T (tri B B B)))) :=
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (v4 (sym _ _ eTBF) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _)))))))

theorem B9F_TB9 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F w))))) (tri T B (tri B B (tri B B (tri B B (tri B B w))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _))) (Core.in4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _ _ _))) (Core.every4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _)

theorem B6F5_F5B6 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F F))))) (tri F F (tri F F (tri F B (tri B B (tri B B B))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eTBF) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eTBF) _)))))))) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (v4 (sym _ _ eFBT) _)))))))

theorem B12_FB6F5 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F B (tri B B (tri B B (tri B F (tri F F (tri F F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))))))

theorem B12_FB3F3T3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F B (tri B B (tri F F (tri F T (tri T T (tri F F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))))))))))

theorem B12_F2B3F3T3F {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri B B (tri B F (tri F F (tri T T (tri T F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (i4 eBFT _ _ _)))))))))

theorem B12_F3B6F3 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri F B (tri B B (tri B B (tri B F (tri F F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))))))))

theorem B12_F5B6F {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri F F (tri F B (tri B B (tri B B (tri B F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _))))))

theorem B12_F12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _))))

theorem B12_F5T6F {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri F F (tri F T (tri T T (tri T T (tri T F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _))) (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _)))))

theorem B12_F3T3B3T3 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri F T (tri T T (tri B B (tri B T (tri T T w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))))))))))

theorem B12_F2T3F3B3F {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F F (tri T T (tri T F (tri F F (tri B B (tri B F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (v4 eTBF _)))))))))))

theorem B12_FT3F3B3F2 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F T (tri T T (tri F F (tri F B (tri B B (tri F F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _)))))))))

theorem B12_FT6F5 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri F T (tri T T (tri T T (tri T F (tri F F (tri F F w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))))))))))))

theorem B9F3_F3T3B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F w)))))) (tri F F (tri F T (tri T T (tri B B (tri B B (tri B B w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (Core.every4 pushM pullM sym nest tsen trans eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (Core.every4 pushM pullM sym nest tsen trans eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lFB _))))))))

theorem B9F3_F3T9 {B F T : Word} (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F w)))))) (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (trans _ _ _ (pf _ _ (v4 (sym _ _ eTBF) _)) (trans _ _ _ (v4 (sym _ _ eFTB) _) (trans _ _ _ (i4 (sym _ _ eFTB) _ _ _) (pf _ _ (v4 (sym _ _ eFTB) _))))))))) (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eTBF) _) (i4 (sym _ _ eTBF) _ _ _))) (trans _ _ _ (i4 (sym _ _ eFTB) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eFTB) _) (i4 (sym _ _ eFTB) _ _ _)))))))) (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (trans _ _ _ (pf _ _ (v4 (sym _ _ eTBF) _)) (trans _ _ _ (v4 (sym _ _ eFTB) _) (trans _ _ _ (i4 (sym _ _ eFTB) _ _ _) (pf _ _ (v4 (sym _ _ eFTB) _)))))))

theorem B9F3_F3T9_2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F w)))))) (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _)))) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _)))) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _)))) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))

theorem B6F3T3_F3T3B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F F (tri F T (tri T T w)))))) (tri F F (tri F T (tri T T (tri B B (tri B B (tri B B w)))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFT := Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F
  have lTB := Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lTB _)))))

theorem B6FB6F_F2B12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F B (tri B B (tri B B (tri B F w))))))) (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _)))

theorem B15_F3B3F3B3F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F B (tri B B (tri F F (tri F B (tri B B (tri F F F))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTBF _) (v4 eTBF _))) (i4 eTBF _ _ _))))))))))))))

theorem B15_F6B3F6 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F F))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lBF _)))))

theorem B15_F3T3B3F3T3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F T (tri T T (tri B B (tri B F (tri F F (tri T T T))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTBF _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eBFT _) (v4 eBFT _))) (i4 eBFT _ _ _)))))))))))))))

theorem B9F3B3_F3B3F9 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri B B B))))))) (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F F))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lBF _))))))))))

theorem B9F6_F6B9 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B B))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lFB _)))))

theorem B9F3T3_F3B12 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri T T T))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lTB := Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lTB _)))))))))))))

theorem B6F3B3F3_F3B3F3B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri F F F))))))) (tri F F (tri F B (tri B B (tri F F (tri F B (tri B B (tri B B B))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lFB _)))))))

theorem B6F9_F3B12 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lFB _))))))

theorem B6F6T3_T3B6F6 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri T T T))))))) (tri T T (tri T B (tri B B (tri B B (tri B F (tri F F (tri F F F))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  have lTF := Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lTF _)))))))))))))))

theorem B6F3T3F3_F3T3F3B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F T (tri T T (tri F F F))))))) (tri F F (tri F T (tri T T (tri F F (tri F B (tri B B (tri B B B))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  have lFT := Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F
  have lTF := Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lTF _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lFB _)))))))

theorem B3FB3F8_TF2TB3F5B3 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri B B (tri B F (tri F F (tri F F (tri F F F))))))) (tri T F (tri F T (tri B B (tri B F (tri F F (tri F F (tri B B B))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _)))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (i4 (sym _ _ eFTB) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eFTB) _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTFB _) (v4 eTFB _))) (i4 eTFB _ _ _)))))))))))))))))))

theorem B3F3B9_F3B9F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F (tri F F (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri F F F))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTBF _) (v4 eTBF _))) (i4 eTBF _ _ _)))))))))))))

theorem B3F4T3F5_TF2TF3T3F2B3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri F F (tri F T (tri T T (tri F F (tri F F F))))))) (tri T F (tri F T (tri F F (tri F T (tri T T (tri F F (tri B B B))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eBTF) _ _ _)) (v4 (sym _ _ eTFB) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eBTF) _))) (i4 (sym _ _ eTFB) _ _ _))) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFTB _ _ _) (v4 eFTB _))) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (v4 eBTF _)))) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eBFT _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _)))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFTB _ _ _) (v4 eFTB _))) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _)))))))))))))))))))))))))))

theorem B6FB6FB2_F2B2F12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F B (tri B B (tri B B (tri B F (tri B B w)))))))) (tri F F (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _))))))))))

theorem B6FB6FB2_F2B2T12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F B (tri B B (tri B B (tri B F (tri B B w)))))))) (tri F F (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _))))))))))

theorem B3FB3F3B6_TF2TB3F5B3F {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B F (tri B B (tri B F (tri F F (tri B B (tri B B (tri B B w)))))))) (tri T F (tri F T (tri B B (tri B F (tri F F (tri F F (tri B B (tri B F w)))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFT := Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (v4 eTBF _))))))))))))

theorem B3FB3F3T6_TF2TB3F5B3F {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B F (tri B B (tri B F (tri F F (tri T T (tri T T (tri T T w)))))))) (tri T F (tri F T (tri B B (tri B F (tri F F (tri F F (tri B B (tri B F w)))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFT := Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F
  have lTB := Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (i4 eFTB _ _ _))) (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lTB _) (pf _ _ (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _)))) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (i4 eTFB _ _ _))))))))))))))

theorem B3F4T3FB6_TF2TF3T3F2B3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri F F (tri F T (tri T T (tri F B (tri B B (tri B B B)))))))) (tri T F (tri F T (tri F F (tri F T (tri T T (tri F F (tri B B (tri B F F)))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eBTF) _ _ _)) (v4 (sym _ _ eTFB) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTBF _) (v4 eTBF _)))))))))))))))))))))

theorem B3F4T3FT6_TF2TF3T3F2B3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri F F (tri F T (tri T T (tri F T (tri T T (tri T T T)))))))) (tri T F (tri F T (tri F F (tri F T (tri T T (tri F F (tri B B (tri B F F)))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lTF := Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eBTF) _ _ _)) (v4 (sym _ _ eTFB) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eFTB _)) (i4 eFTB _ _ _)))))) (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eBTF _) (v4 eBTF _)))) (trans _ _ _ (i4 eFTB _ _ _) (v4 eFTB _)))) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (i4 (sym _ _ eFBT) _ _ _))))))))))))))))))

theorem B18_FB12F5 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))))))))))))))

theorem B18_FBF6B5F5 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eBTF) _) (trans _ _ _ (i4 (sym _ _ eBTF) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))))))))))))))))))))))))

theorem B18_FBT6B5F5 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eBTF) _) (trans _ _ _ (i4 (sym _ _ eBTF) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))))))))))))))))))

theorem B18_F2B6F10 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _))))))))))))

theorem B18_F2B3F6B3F4 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri B B (tri B F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (i4 eTBF _ _ _))))))))))))))))))))

theorem B18_F4B3F6B3F2 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F B (tri B B (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _))))))))))))))

theorem B18_F5B12F {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _) (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _)))))))))))

theorem B18_F5B5F6BF {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F B (tri B B (tri B B (tri F F (tri F F (tri F F (tri B F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _) (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _))) (Core.every6 pushM pullM sym nest tsen trans lBF _))))))))))

theorem B18_F5B5T6BF {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F B (tri B B (tri B B (tri T T (tri T T (tri T T (tri B F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _) (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _))) (Core.every6 pushM pullM sym nest tsen trans lBT _))))))))))

theorem B18_F10B6F2 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (Core.every4 pushM pullM sym nest tsen trans eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _)) (Core.in4 pushM pullM sym nest tsen trans eTBF _ _ _)))))))))))

theorem B18_F10T6F2 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (Core.every4 pushM pullM sym nest tsen trans eFBT _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _)) (Core.in4 pushM pullM sym nest tsen trans eTBF _ _ _))) (v6 lBT _))))))))))

theorem B18_F5T5B6TF {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F T (tri T T (tri T T (tri B B (tri B B (tri B B (tri T F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eFBT _ _ _)))))))))))))

theorem B18_F5T5F6TF {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F T (tri T T (tri T T (tri F F (tri F F (tri F F (tri T F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eFBT _ _ _))) (Core.every6 pushM pullM sym nest tsen trans lBF _))))))))))))

theorem B18_F5T12F {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in4 pushM pullM sym nest tsen trans eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (Core.every4 pushM pullM sym nest tsen trans eTBF _))) (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _)))))))))))

theorem B18_F4T3F6T3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F T (tri T T (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _))) (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _)))))))))))))))))))

theorem B18_F3T3F3T3F3T3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F T (tri T T (tri F F (tri F T (tri T T (tri F F (tri F T (tri T T w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _)))))))))))))))))

theorem B18_F3T6F3T6 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri F T (tri T T (tri T T (tri T F (tri F F (tri T T (tri T T (tri T T w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _)))))))))))))))))

theorem B18_F2T3F6T3F4 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri T T (tri T F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (i4 eBTF _ _ _))))))))))))))))))

theorem B18_F2T6F10 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _)))))))))))))))))

theorem B18_FTB6T5F5 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _))) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eTFB) _) (trans _ _ _ (i4 (sym _ _ eTFB) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))))))))))))))))))))))))

theorem B18_FTF6T5F5 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))))))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eTFB) _) (trans _ _ _ (i4 (sym _ _ eTFB) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _)))))))))))))))))))))

theorem B18_FT12F5 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _)))))))))))))))))))))))))

theorem B15F3_T3B15 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F w))))))))) (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (pf _ _ (v4 (sym _ _ eTBF) _)))))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (i4 (sym _ _ eFBT) _ _ _)))))) (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (pf _ _ (v4 (sym _ _ eTBF) _))))))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (i4 (sym _ _ eFBT) _ _ _)))))) (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (i4 (sym _ _ eTBF) _ _ _) (pf _ _ (v4 (sym _ _ eTBF) _))))

theorem B6FB6FB4_F2B4F12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F B (tri B B (tri B B (tri B F (tri B B (tri B B w))))))))) (tri F F (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _)))))))))))

theorem B6FB6FB4_F2B4T12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F B (tri B B (tri B B (tri B F (tri B B (tri B B w))))))))) (tri F F (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _)))))))))))

theorem B6F12_F6B12 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (v6 lFB _))))))))

theorem B6F3T3F3T3_F3T3F3T3B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F F (tri F T (tri T T (tri F F (tri F T (tri T T w))))))))) (tri F F (tri F T (tri T T (tri F F (tri F T (tri T T (tri B B (tri B B (tri B B w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFT := Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F
  have lTB := Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T
  have lTF := Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v6 lTF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (pf _ _ (v6 lTB _))))))))))

theorem B3F4T3F2B6_TF2TF3T3F2B3F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B F (tri F F (tri F T (tri T T (tri F F (tri B B (tri B B (tri B B w))))))))) (tri T F (tri F T (tri F F (tri F T (tri T T (tri F F (tri B B (tri B F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eBTF) _ _ _)) (v4 (sym _ _ eTFB) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eBTF) _))) (i4 (sym _ _ eTFB) _ _ _))) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFTB _ _ _) (v4 eFTB _))) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (i4 (sym _ _ eFTB) _ _ _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFTB) _) (trans _ _ _ (i4 (sym _ _ eFTB) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))))))))))))))))))))))))

theorem B3F4T3F2T6_TF2TF3T3F2B3F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B F (tri F F (tri F T (tri T T (tri F F (tri T T (tri T T (tri T T w))))))))) (tri T F (tri F T (tri F F (tri F T (tri T T (tri F F (tri B B (tri B F (tri F F w))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eBTF) _ _ _)) (v4 (sym _ _ eTFB) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eBTF) _))) (i4 (sym _ _ eTFB) _ _ _))) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFTB _ _ _) (v4 eFTB _))) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (v4 eBTF _)))) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _)))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (trans _ _ _ (v4 eFTB _) (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))))))))))))))))))))))))))))))

theorem B6FB6FB6_F2B6F12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F B (tri B B (tri B B (tri B F (tri B B (tri B B (tri B B w)))))))))) (tri F F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _))))))))))))

theorem B6FB6FB6_F2B6T12 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F B (tri B B (tri B B (tri B F (tri B B (tri B B (tri B B w)))))))))) (tri F F (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _)) (trans _ _ _ (v4 (sym _ _ eFBT) _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (trans _ _ _ (i4 (sym _ _ eFBT) _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _) (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _))))))))))))

theorem B21_FB15T5 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri T T (tri T T T)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eFBT _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (i4 eFBT _ _ _))))))))))))))))))

theorem B6F3B3F3B3F3_F3B3F3B3F3B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri F F (tri F B (tri B B (tri F F F)))))))))) (tri F F (tri F B (tri B B (tri F F (tri F B (tri B B (tri F F (tri F B (tri B B (tri B B B)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lFB _))))))))))))

theorem B6F6B6F3_F3B6F6B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri F F F)))))))))) (tri F F (tri F B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F B (tri B B (tri B B B)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lFB _))))))))))

theorem B6F3T3F3T3F3_F3T3F3T3F3B6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F T (tri T T (tri F F (tri F T (tri T T (tri F F F)))))))))) (tri F F (tri F T (tri T T (tri F F (tri F T (tri T T (tri F F (tri F B (tri B B (tri B B B)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  have lFT := Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F
  have lTF := Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v6 lTF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v6 lTF _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lFB _))))))))))))

theorem B4F6B8F3_F3B8F6B4 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri F F F)))))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F B (tri B B B)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eTFB) _ _ _)) (trans _ _ _ (v4 (sym _ _ eBFT) _) (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTFB) _))) (i4 (sym _ _ eBFT) _ _ _)))))) (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTFB _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _)))))))))))))))))))

theorem B3F4B3F4B3F4_TBFTBF3B3F2B3F2B3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri F F (tri F B (tri B B (tri F F (tri F F (tri B B (tri B F (tri F F F)))))))))) (tri T B (tri F T (tri B F (tri F F (tri B B (tri B F (tri F B (tri B B (tri F F (tri B B B)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (v4 (sym _ _ eTBF) _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eBFT) _ _ _)))))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTFB) _))) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTFB) _))) (i4 (sym _ _ eBFT) _ _ _)))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eBFT _) (v4 eBFT _)))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _))))))))))))))))))))))))))))))

theorem B3F4B3FT3F7_TBFTBT3F5B3F2B3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri F F (tri F B (tri B B (tri F T (tri T T (tri F F (tri F F (tri F F F)))))))))) (tri T B (tri F T (tri B T (tri T T (tri F F (tri F F (tri F B (tri B B (tri F F (tri B B B)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (v4 (sym _ _ eTBF) _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (i4 (sym _ _ eBTF) _ _ _))))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTFB) _))) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (i4 (sym _ _ eBFT) _ _ _))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eBFT _) (v4 eBFT _)))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (Core.end4 pushM pullM sym nest tsen trans (sym _ _ eFBT) _))))))))))))))))))))))))))))))

theorem B3F15B3_F3B15F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B B)))))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F F)))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTBF _) (v4 eTBF _))) (i4 eTBF _ _ _)))))))))))))))))))))))))))))))

theorem B23_F3T5F15 {B F T : Word} (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))) (tri F F (tri F T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (i4 (sym _ _ eTFB) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eTFB) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lBF _))))))))))))))))

theorem B3F4B3FT3F3T6_TBFTBT3F5B3F2B3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B F (tri F F (tri F B (tri B B (tri F T (tri T T (tri F F (tri F T (tri T T (tri T T T))))))))))) (tri T B (tri F T (tri B T (tri T T (tri F F (tri F F (tri F B (tri B B (tri F F (tri B B (tri B F F))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lTB := Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T
  trans _ _ _ (v4 (sym _ _ eTBF) _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (i4 (sym _ _ eTBF) _ _ _))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (i4 (sym _ _ eBTF) _ _ _)) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _)))))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eBTF _) (v4 eBTF _))))))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lTB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFBT) _) (i4 (sym _ _ eFBT) _ _ _)))))))))))))))))))))

theorem B24_F3BF15T5 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))) (tri F F (tri F B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T w)))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT
  _))))))))))))))))))))))))))))))))))))))

theorem B24_F24 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (v6 lBF _))))))))))))

theorem B24_FT3B5T15 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))) (tri F T (tri T T (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eBFT) _) (trans _ _ _ (i4 (sym _ _ eBFT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (pf _ _ (pf _ _ (v6 lBT _))))))))))))))))))))

theorem B9F9T6_T6B9F9 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F w)))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  have lTF := Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lTF _)))))))))))

theorem B6F12B6_F6B12F6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B w)))))))))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F w)))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (v6 lBF _))))))))))))

theorem B3F4B3F4B3FB6_TBFTBF3B3F2B3F2B3F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B F (tri F F (tri F B (tri B B (tri F F (tri F F (tri B B (tri B F (tri B B (tri B B (tri B B w)))))))))))) (tri T B (tri F T (tri B F (tri F F (tri B B (tri B F (tri F B (tri B B (tri F F (tri B B (tri B F (tri F F w)))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (v4 (sym _ _ eTBF) _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eBFT) _ _ _)))))) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTFB) _))) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTFB) _))) (i4 (sym _ _ eBFT) _ _ _)))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eFTB) _) (trans _ _ _ (i4 (sym _ _ eFTB) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))))))))))))))))))))))))))))))))))

theorem B6F6B6F6T3_T3B6F6B6F6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri T T T))))))))))))) (tri T T (tri T B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B F (tri F F (tri F F F))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  have lTF := Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lTF _)))))))))))))))))))))))))))))))))))))))))

theorem B9F3B6F3B6F3_F3B6F3B6F3B6T3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri B B (tri B F (tri F F w))))))))))))))) (tri F F (tri F B (tri B B (tri B B (tri B F (tri F F (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri B B (tri B T (tri T T w))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lFB _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))))))))))))))))))))))))))))))))))))

theorem B3F6B3F6B3F9_T3F6B3F6B3F6B3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F w))))))))))))))) (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F B (tri B B w))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (trans _ _ _ (pf _ _ (v4 eFTB _)) (trans _ _ _ (i4 eFTB _ _ _) (trans _ _ _ (v4 eFTB _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _))) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (trans _ _ _ (v4 eTFB _) (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lFB _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTFB _)) (trans _ _ _ (i4 eTFB _ _ _) (v4 eTFB _)))))))))))))))))))))))))))))))))))))))

theorem B36_F6T30 {B F T : Word} (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))) (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (pf _ _ (pf _ _ (v6 lBT _))))))))))))))))))))

theorem B39_F3B15F3B15F3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))))))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F F))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (Core.end4 pushM pullM sym nest tsen trans eTBF _) (v4 eTBF _))) (i4 eTBF _ _ _))))))))))))))))))))))))))))))))))))))))))))))

theorem B48_F3B6T3B6F3B6T3B6F3B6T3 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))))) (tri F F (tri F B (tri B B (tri B B (tri B T (tri T T (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri B B (tri B T (tri T T (tri B B (tri B B (tri B B (tri F F (tri F B (tri B B (tri B B (tri B T (tri T T w)))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B51_F15B3F15B3F15 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lBF
  _))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B51_F6T3F6B3F6T3F6B3F6T3F6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F F))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (pf _ _ (Core.end6 pushM pullM sym nest tsen trans lBF
  _))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F2B3F15B3F15B3F13 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eBTF) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF
  _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (v6 lBF _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F2B3F6T3F6B3F6T3F6B3F6T3F4 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri B B (tri B F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eBTF) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF
  _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (i4 eBTF _ _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F4B3F15B3F15B3F11 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have i6 := @Core.in6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eBFT) _) (trans _ _ _ (i4 (sym _ _ eBFT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _
  _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F4B3F6T3F6B3F6T3F6B3F6T3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri B B (tri B F (tri F F (tri F F (tri F T (tri T T (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have i6 := @Core.in6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.every6 pushM pullM sym nest tsen trans lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _
  (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 (sym _ _ eBFT) _) (trans _ _ _ (i4 (sym _ _ eBFT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F9B3F15B3F15B3F6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (v6 lBF
  _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F11B3F15B3F15B3F4 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (i4 (sym _ _ eBFT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (v4 eBTF _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _
  _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (i4 eTBF _ _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F13B3F15B3F15B3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _
  (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (i4 (sym _ _ eBTF) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eBTF) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F13T3F15T3F15T3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have i6 := @Core.in6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _
  (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F11T3F15T3F15T3F4 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (v4 eTBF _))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _
  (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (i4 eBTF _ _ _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F9T3F15T3F15T3F6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have i6 := @Core.in6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (pf _ _ (pf _ _ (v6 lBF _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F4T3F6B3F6T3F6B3F6T3F6B3F2 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _))) (trans _ _ _ (v6 lBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (i4 (sym _ _ eBTF) _ _ _) (pf _ _ (trans _ _ _ (v4 (sym _ _ eBTF) _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (trans _ _ _ (pf _ _
  (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F4T3F15T3F15T3F11 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have i6 := @Core.in6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (i4 eTBF _ _ _))) (trans _ _ _ (v6 lBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _
  (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _)))) (trans _ _ _ (i6 lBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eFBT _)))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (v6 lBF _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F3T6B3T6F3T6B3T6F3T6B3T6 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F T (tri T T (tri T T (tri T B (tri B B (tri T T (tri T T (tri T T (tri F F (tri F T (tri T T (tri T T (tri T B (tri B B (tri T T (tri T T (tri T T (tri F F (tri F T (tri T T (tri T T (tri T B (tri B B (tri T T (tri T T (tri T T w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (v6 lBT
  _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F3T15F3T15F3T15 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have i6 := @Core.in6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBTF _ _ _) (v4 eBTF _))) (trans _ _ _ (i4 eBTF _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBT _) (pf _ _ (pf _ _ (pf _ _ (v6 lBT _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F2T3F6B3F6T3F6B3F6T3F6B3F4 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F B (tri B B (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (i4 (sym _ _ eBFT) _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (v4 eFBT _)) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (pf _ _ (trans _ _ _ (v4 eBTF _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _
  (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (i4 eTBF _ _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B54_F2T3F15T3F15T3F13 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))))))))))))))))))))) (tri F F (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have lBF := Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  trans _ _ _ (v6 lBF _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eFBT _))) (trans _ _ _ (i4 eFBT _ _ _) (trans _ _ _ (v4 eFBT _) (trans _ _ _ (pf _ _ (v4 eBTF _)) (trans _ _ _ (i4 eBTF _ _ _) (trans _ _ _ (v4 eBTF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (i4 eFBT _ _ _)) (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (Core.in6 pushM pullM sym nest tsen trans lBT _ _ _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eFBT _ _ _) (v4 eTBF _))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (v4 eTBF _) (trans _ _ _ (pf _ _ (v4 eBFT _)) (trans _ _ _ (i4 eBFT _ _ _) (trans _ _ _ (v4 eBFT _) (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _
  _ (v4 eTBF _)) (trans _ _ _ (i4 eTBF _ _ _) (v4 eTBF _)))) (trans _ _ _ (i4 eTBF _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (i4 eBFT _ _ _) (v4 eBFT _))) (trans _ _ _ (i4 eBFT _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lBF _) (pf _ _ (pf _ _ (pf _ _ (v6 lBF _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem B147F49_T49B147 {B F T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (w : Word) :
    K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  have v4 := @Core.every4 _ _ _ pushM pullM sym nest tsen trans
  have i4 := @Core.in4 _ _ _ pushM pullM sym nest tsen trans
  have v6 := @Core.every6 _ _ _ pushM pullM sym nest tsen trans
  have i6 := @Core.in6 _ _ _ pushM pullM sym nest tsen trans
  have lBT := Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B
  have lFB := Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F
  trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (trans _ _ _ (pf _ _ (trans _ _ _ (pf _ _ (pf _ _ (v4 (sym _ _ eTBF) _))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _
  _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (v4 (sym _ _ eTBF) _)))) (i4 (sym _ _ eFBT) _ _ _))) (trans _ _ _ (v4 (sym _ _ eTBF) _) (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (i6 lBT _ _ _) (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf
  _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (trans _ _ _ (v6 lFB _) (pf _ _ (pf _ _ (pf _ _ (v6 lFB _))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Root
end Tristar3
