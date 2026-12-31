module

prelude
public import Base6
public import Exchanges
public import Parts
public import Readings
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
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Readings.glue (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  @Tristar3.Readings.glue Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem Readings.nest_of_right (a : Word) (b : Word) (l : Word) (d : Word) (e : Word) :
    K (tri (tri a b l) d e) (tri a (tri b l d) e) :=
    sym _ _ (Place.p013 pushM pullM sym nest tsen trans)

theorem Readings.nest_iso (p : Word) (q : Word) (a : Word) (b : Word) (l : Word) (d : Word) (e : Word) :
    K (tri (tri (tri (tri a p q) b (tri p q l)) p q) d (tri p q e)) (tri (tri a p q) (tri (tri b p q) l (tri p q d)) (tri p q e)) :=
    sym _ _ (Place.p392 pushM pullM sym nest tsen trans)

theorem Readings.n23 (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  @Tristar3.Readings.n23 Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {F : Word} {B : Word} {T : Word} (g : K (tri B T (tri T T T)) (tri T T (tri T F T)))
include tri K pushM pullM sym nest tsen trans F B T g

theorem Readings.eBTF_of_ground (w : Word) :
    K (tri B T (tri T T w)) (tri T T (tri T F w)) :=
  @Tristar3.Base6.exch_of Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest B T F g w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Readings.refl_r (u : Word) :
    K u u :=
  @Tristar3.Readings.refl_r Word tri K (Tristar3.PreludeLines.meet_of sym trans) (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) tsen u

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {u : Word} {u' : Word} {c : Word} {c' : Word} {v : Word} {v' : Word} (h1 : K u u') (h2 : K c c') (h3 : K v v')
include tri K pushM pullM sym nest tsen trans u u' c c' v v' h1 h2 h3

theorem Readings.cong :
    K (tri u c v) (tri u' c' v') :=
    Rules.cong pushM pullM sym nest tsen trans h1 h2 h3

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Readings.refl (u : Word) :
    K u u :=
  @Tristar3.Readings.refl Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest u

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {F : Word} {B : Word} {T : Word} (g : K (tri B F (tri F F F)) (tri F F (tri F T F)))
include tri K pushM pullM sym nest tsen trans F B T g

theorem Readings.eBFT_of_ground (w : Word) :
    K (tri B F (tri F F w)) (tri F F (tri F T w)) :=
  @Tristar3.Base6.exch_of Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest B F T g w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {F : Word} {B : Word} {T : Word} (g : K (tri T B (tri B B B)) (tri B B (tri B F B)))
include tri K pushM pullM sym nest tsen trans F B T g

theorem Readings.eTBF_of_ground (w : Word) :
    K (tri T B (tri B B w)) (tri B B (tri B F w)) :=
  @Tristar3.Base6.exch_of Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest T B F g w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {F : Word} {B : Word} {T : Word} (g : K (tri F T (tri T T T)) (tri T T (tri T B T)))
include tri K pushM pullM sym nest tsen trans F B T g

theorem Readings.eFTB_of_ground (w : Word) :
    K (tri F T (tri T T w)) (tri T T (tri T B w)) :=
  @Tristar3.Base6.exch_of Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest F T B g w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Readings.n23_iso (p : Word) (q : Word) (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri (tri a p q) (tri (tri b p q) c (tri p q d)) (tri p q e)) (tri (tri a p q) b (tri p q (tri (tri c p q) d (tri p q e)))) :=
    sym _ _ (Place.p386 pushM pullM sym nest tsen trans)

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (a : Word) (b : Word) (c : Word) (h : K (tri b a (tri a a a)) (tri a a (tri a c a)))
include tri K pushM pullM sym nest tsen trans a b c h

theorem Readings.ground_front (w : Word) :
    K (tri b a (tri a a w)) (tri a a (tri a c w)) :=
  @Tristar3.Readings.ground_front Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c h w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {F : Word} {B : Word} {T : Word} (g : K (tri T F (tri F F F)) (tri F F (tri F B F)))
include tri K pushM pullM sym nest tsen trans F B T g

theorem Readings.eTFB_of_ground (w : Word) :
    K (tri T F (tri F F w)) (tri F F (tri F B w)) :=
  @Tristar3.Base6.exch_of Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest T F B g w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) {F : Word} {B : Word} {T : Word} (g : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri K pushM pullM sym nest tsen trans F B T g

theorem Readings.eFBT_of_ground (w : Word) :
    K (tri F B (tri B B w)) (tri B B (tri B T w)) :=
  @Tristar3.Base6.exch_of Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest F B T g w

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c)
include tri K pushM pullM sym nest tsen trans

theorem Readings.nest_op (a : Word) (b : Word) (l : Word) (d : Word) (e : Word) :
    K (tri e d (tri l b a)) (tri e (tri d l b) a) :=
    Place.p009 pushM pullM sym nest tsen trans

end

section
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (a : Word) (b : Word) (c : Word) (h : K (tri b a (tri a a a)) (tri a a (tri a c a)))
include tri K pushM pullM sym nest tsen trans a b c h

theorem Readings.ground_back (u : Word) :
    K (tri (tri u b a) a a) (tri (tri u a a) a c) :=
  @Tristar3.Readings.ground_back Word tri K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) (Tristar3.PreludeLines.meet_of sym trans) nest a b c h u

end

end Restated
end Tristar3
