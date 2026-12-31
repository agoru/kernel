module

prelude
public import ENativeSix1
public import Exchanges
public import Parts
public import Rules
public import TiePlaces
public import TieRoots

/-! Theorems over the twelve lines of the prelude. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem ThmEN1.t0376 :
    K (tri T T (tri T T (tri B B B))) (tri F F (tri T T (tri T B F))) :=
  @Tristar3.ThmEN1.t0376 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.ccBF (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri T T (tri T B (tri B B w))) :=
  @Tristar3.ThmEN1.ccBF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN1.lapB (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.ThmEN1.lapB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN1.snoc5 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 p q)))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 x11))))) p q) :=
  @Tristar3.ThmEN1.snoc5 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 p q

theorem ThmEN1.t0363 :
    K (tri T T (tri T F B)) (tri B F (tri T T T)) :=
  @Tristar3.ThmEN1.t0363 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.t0009 :
    K (tri T T (tri T T (tri T T T))) (tri T F (tri F F (tri F F F))) :=
  Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _)))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (sym _ _ (tsen _ _ _ _ _))) (sym _ _ (tsen _ _ _ _ _)))))) _

theorem ThmEN1.refl (u : Word) :
    K u u :=
  @Tristar3.ThmEN1.refl Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u

theorem ThmEN1.snoc2 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 p q))) (tri (tri x1 x2 (tri x3 x4 x5)) p q) :=
  @Tristar3.ThmEN1.snoc2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 p q

theorem ThmEN1.t0085 :
    K (tri F T (tri T T (tri T T T))) (tri B B (tri B B (tri B B F))) :=
  @Tristar3.ThmEN1.t0085 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.t0001 :
    K (tri T T (tri F F F)) (tri T F (tri F F B)) :=
  @Tristar3.ThmEN1.t0001 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.t0004 :
    K (tri T F (tri B B B)) (tri T B (tri B B T)) :=
  @Tristar3.ThmEN1.t0004 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.t0328 (w1 : Word) :
    K (tri F F (tri T T (tri T B w1))) (tri T T (tri B B (tri B F w1))) :=
  @Tristar3.ThmEN1.t0328 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w1

theorem ThmEN1.t0027 :
    K (tri T T (tri T F F)) (tri B B (tri T T T)) :=
  @Tristar3.ThmEN1.t0027 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.snoc3 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 p q)))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) p q) :=
  @Tristar3.ThmEN1.snoc3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 p q

theorem ThmEN1.snoc6 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 p q))))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 x13)))))) p q) :=
  @Tristar3.ThmEN1.snoc6 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 p q

theorem ThmEN1.t0378 :
    K (tri T T (tri T T (tri B B B))) (tri B F (tri F F (tri T T F))) :=
  @Tristar3.ThmEN1.t0378 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.glue (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  @Tristar3.ThmEN1.glue Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem ThmEN1.ccTB (w : Word) :
    K (tri T T (tri T B (tri B B w))) (tri F F (tri F T (tri T T w))) :=
  @Tristar3.ThmEN1.ccTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem ThmEN1.t0003 :
    K (tri T F (tri T T T)) (tri T T (tri T T B)) :=
  @Tristar3.ThmEN1.t0003 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.t0400 (w1 : Word) (w2 : Word) (w3 : Word) (w4 : Word) :
    K (tri (tri T w1 w2) w3 w4) (tri T (tri w1 w2 w3) w4) :=
    sym _ _ (Place.p013 pushM pullM sym nest tsen trans)

theorem ThmEN1.mid3 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 z)))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) z) :=
  @Tristar3.ThmEN1.mid3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 z

theorem ThmEN1.mid2 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 z))) (tri y (tri x1 x2 (tri x3 x4 x5)) z) :=
  @Tristar3.ThmEN1.mid2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 z

theorem ThmEN1.snoc7 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (x14 : Word) (x15 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 p q)))))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 x15))))))) p q) :=
  @Tristar3.ThmEN1.snoc7 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 p q

theorem ThmEN1.t0077 :
    K (tri T T (tri T T (tri T T F))) (tri F T (tri T T (tri T T T))) :=
  @Tristar3.ThmEN1.t0077 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem ThmEN1.snoc4 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 p q))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 x9)))) p q) :=
  @Tristar3.ThmEN1.snoc4 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 x8 x9 p q

theorem ThmEN1.snoc8 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (x10 : Word) (x11 : Word) (x12 : Word) (x13 : Word) (x14 : Word) (x15 : Word) (x16 : Word) (x17 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 (tri x17 p q))))))))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 (tri x9 x10 (tri x11 x12 (tri x13 x14 (tri x15 x16 x17)))))))) p q) :=
  @Tristar3.ThmEN1.snoc8 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 p q

end

end Restated
end Tristar3
