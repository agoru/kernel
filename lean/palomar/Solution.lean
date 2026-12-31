module

public import Parts
public import Exchanges
public import Core
public import Frame
public import RestatedAny3
public import RestatedSixSpine
public import RestatedLinearLevels

/-!
# The proofs of the theorems of `Challenge`

Each theorem of `Challenge` has the statement of a theorem of the library, and is proved by that theorem applied to its
binders in the library's order; the docstring of each section of `Challenge` names the library's theorems. The library's
files start with `prelude` and import nothing of Lean's core library, which this file imports only because the export
that the comparator reads needs it; the proofs name the library's derivations alone and use no axiom.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace TernaryKernel

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v)
variable (sym : ∀ (a b : Word), K a b → K b a)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e)))
variable (trans : ∀ (a b c : Word), K a b → K b c → K a c)
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (carry : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullF : ∀ (a b u v : Word), K (tri a b u) (tri a b v) → K u v)
variable (pullB : ∀ (a b u v : Word), K (tri u a b) (tri v a b) → K u v)

/-! ## The prelude's parts (Definition 2.4) -/

include tri K pullM sym nest trans in
theorem PreludeLines.refl_of (d : Word) : K d d :=
  @Tristar3.PreludeLines.refl_of Word tri K pullM sym nest trans d

include tri K nest tsen trans in
theorem PreludeLines.glue_of (a b l d e : Word) : K (tri (tri a b l) d e) (tri a b (tri l d e)) :=
  @Tristar3.PreludeLines.glue_of Word tri K nest tsen trans a b l d e

include tri K pushM pullM sym nest trans in
theorem PreludeLines.pushF_of (a b u v : Word) (h : K u v) : K (tri a b u) (tri a b v) :=
  @Tristar3.PreludeLines.pushF_of Word tri K pushM pullM sym nest trans a b u v h

include tri K pushM pullM sym tsen trans in
theorem PreludeLines.pushB_of (a b u v : Word) (h : K u v) : K (tri u a b) (tri v a b) :=
  @Tristar3.PreludeLines.pushB_of Word tri K pushM pullM sym tsen trans a b u v h

include tri K pushM pullM sym nest trans in
theorem PreludeLines.pullF_of (a b u v : Word) (h : K (tri a b u) (tri a b v)) : K u v :=
  @Tristar3.PreludeLines.pullF_of Word tri K pushM pullM sym nest trans a b u v h

include tri K pushM pullM sym tsen trans in
theorem PreludeLines.pullB_of (a b u v : Word) (h : K (tri u a b) (tri v a b)) : K u v :=
  @Tristar3.PreludeLines.pullB_of Word tri K pushM pullM sym tsen trans a b u v h

include K sym trans in
theorem PreludeLines.meet_of (a b c : Word) (h1 : K a c) (h2 : K b c) : K a b :=
  @Tristar3.PreludeLines.meet_of Word K sym trans a b c h1 h2

section
include tri K sym nest trans carry pullF pullB
theorem PreludeLines.pullM_of (a b u v : Word) (h : K (tri a u b) (tri a v b)) : K u v :=
  @Tristar3.PreludeLines.pullM_of Word tri K carry pullF pullB sym trans nest a b u v h
theorem PreludeLines.tsen_of (a b l d e : Word) : K (tri a (tri b l d) e) (tri a b (tri l d e)) :=
  @Tristar3.PreludeLines.tsen_of Word tri K carry pullF pullB sym trans nest a b l d e
end

section
include tri F B T K sym nest trans eTFB eTBF eFBT carry pullF pullB
theorem PreludeLines.eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.PreludeLines.eBTF Word tri F B T K carry pullF pullB eTFB eTBF eFBT sym trans nest
theorem PreludeLines.eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.PreludeLines.eFTB Word tri F B T K carry pullF pullB eTFB eTBF eFBT sym trans nest
theorem PreludeLines.eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.PreludeLines.eBFT Word tri F B T K carry pullF pullB eTFB eTBF eFBT sym trans nest
end

end

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v)
variable (sym : ∀ (a b : Word), K a b → K b a)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e)))
variable (trans : ∀ (a b c : Word), K a b → K b c → K a c)

/-! ## The general lemmas over the core (Derived rule 3.1) -/

section
include tri K pushM pullM sym nest tsen trans
theorem Core.refl (d : Word) : K d d :=
  @Tristar3.Core.refl Word tri K pushM pullM sym nest tsen trans d
theorem Core.glue (a b l d e : Word) : K (tri (tri a b l) d e) (tri a b (tri l d e)) :=
  @Tristar3.Core.glue Word tri K pushM pullM sym nest tsen trans a b l d e
theorem Core.pushF (a b : Word) {u v : Word} (h : K u v) : K (tri a b u) (tri a b v) :=
  @Tristar3.Core.pushF Word tri K pushM pullM sym nest tsen trans a b u v h
theorem Core.pushB (a b : Word) {u v : Word} (h : K u v) : K (tri u a b) (tri v a b) :=
  @Tristar3.Core.pushB Word tri K pushM pullM sym nest tsen trans a b u v h
theorem Core.pullF {a b u v : Word} (h : K (tri a b u) (tri a b v)) : K u v :=
  @Tristar3.Core.pullF Word tri K pushM pullM sym nest tsen trans a b u v h
theorem Core.pullB {a b u v : Word} (h : K (tri u a b) (tri v a b)) : K u v :=
  @Tristar3.Core.pullB Word tri K pushM pullM sym nest tsen trans a b u v h
theorem Core.behind {p q r s w : Word} (h : K (tri p q w) (tri r s w)) (V : Word) : K (tri V p q) (tri V r s) :=
  @Tristar3.Core.behind Word tri K pushM pullM sym nest tsen trans p q r s w h V
theorem Core.front {p q r s w : Word} (h : K (tri w p q) (tri w r s)) (V : Word) : K (tri p q V) (tri r s V) :=
  @Tristar3.Core.front Word tri K pushM pullM sym nest tsen trans p q r s w h V
theorem Core.every {p q r s w : Word} (h : K (tri p q w) (tri r s w)) (V : Word) : K (tri p q V) (tri r s V) :=
  @Tristar3.Core.every Word tri K pushM pullM sym nest tsen trans p q r s w h V
theorem Core.neutral_behind {p q w : Word} (h : K (tri p q w) w) (V : Word) : K (tri V p q) V :=
  @Tristar3.Core.neutral_behind Word tri K pushM pullM sym nest tsen trans p q w h V
theorem Core.neutral_front {p q w : Word} (h : K (tri w p q) w) (V : Word) : K (tri p q V) V :=
  @Tristar3.Core.neutral_front Word tri K pushM pullM sym nest tsen trans p q w h V
theorem Core.row4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (V : Word) :
    K (tri (tri p q r) s V) (tri (tri p' q' r') s' V) :=
  @Tristar3.Core.row4 Word tri K pushM pullM sym nest tsen trans p q r s p' q' r' s' w h V
theorem Core.every4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (V : Word)
    : K (tri p q (tri r s V)) (tri p' q' (tri r' s' V)) :=
  @Tristar3.Core.every4 Word tri K pushM pullM sym nest tsen trans p q r s p' q' r' s' w h V
theorem Core.in4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (x y V : Word)
    : K (tri x p (tri q r (tri s y V))) (tri x p' (tri q' r' (tri s' y V))) :=
  @Tristar3.Core.in4 Word tri K pushM pullM sym nest tsen trans p q r s p' q' r' s' w h x y V
theorem Core.end4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (x : Word) :
    K (tri x p (tri q r s)) (tri x p' (tri q' r' s')) :=
  @Tristar3.Core.end4 Word tri K pushM pullM sym nest tsen trans p q r s p' q' r' s' w h x
theorem Core.row6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r'
    s' (tri t' u' w)))) (V : Word) : K (tri (tri (tri p q r) s t) u V) (tri (tri (tri p' q' r') s' t') u' V) :=
  @Tristar3.Core.row6 Word tri K pushM pullM sym nest tsen trans p q r s t u p' q' r' s' t' u' w h V
theorem Core.every6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r'
    s' (tri t' u' w)))) (V : Word) : K (tri p q (tri r s (tri t u V))) (tri p' q' (tri r' s' (tri t' u' V))) :=
  @Tristar3.Core.every6 Word tri K pushM pullM sym nest tsen trans p q r s t u p' q' r' s' t' u' w h V
theorem Core.in6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r' s'
    (tri t' u' w)))) (x y V : Word) : K (tri x p (tri q r (tri s t (tri u y V)))) (tri x p' (tri q' r' (tri s' t' (tri
    u' y V)))) :=
  @Tristar3.Core.in6 Word tri K pushM pullM sym nest tsen trans p q r s t u p' q' r' s' t' u' w h x y V
theorem Core.end6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r'
    s' (tri t' u' w)))) (x : Word) : K (tri x p (tri q r (tri s t u))) (tri x p' (tri q' r' (tri s' t' u'))) :=
  @Tristar3.Core.end6 Word tri K pushM pullM sym nest tsen trans p q r s t u p' q' r' s' t' u' w h x
theorem Core.carry_tie {t t' a a' b b' w : Word} (ht : K t t') (ha : K a a') (hb : K b b') (h : K (tri t a w) (tri b t
    w)) (V : Word) : K (tri t' a' V) (tri b' t' V) :=
  @Tristar3.Core.carry_tie Word tri K pushM pullM sym nest tsen trans t t' a a' b b' w ht ha hb h V
theorem Core.carry_word {t a b c a' b' c' u v w : Word} (ha : K (tri t a u) (tri a' t u)) (hb : K (tri t b v) (tri b'
    t v)) (hc : K (tri t c w) (tri c' t w)) (V : Word) : K (tri t (tri a b c) V) (tri (tri a' b' c') t V) :=
  @Tristar3.Core.carry_word Word tri K pushM pullM sym nest tsen trans t a b c a' b' c' u v w ha hb hc V
theorem Core.carry_act {r s t a b c d u v w : Word} (hr : K (tri r c u) (tri d r u)) (hs : K (tri s b v) (tri c s v))
    (ht : K (tri t a w) (tri b t w)) (V : Word) : K (tri (tri r s t) a V) (tri d (tri r s t) V) :=
  @Tristar3.Core.carry_act Word tri K pushM pullM sym nest tsen trans r s t a b c d u v w hr hs ht V
theorem Core.carry_row {s t a b c v w : Word} (hs : K (tri s b v) (tri c s v)) (ht : K (tri t a w) (tri b t w)) : K
    (tri s t a) (tri c s t) :=
  @Tristar3.Core.carry_row Word tri K pushM pullM sym nest tsen trans s t a b c v w hs ht
theorem Core.carry_past {m n t a b c w : Word} (hr : K (tri m n b) (tri c m n)) (ht : K (tri t a w) (tri b t w)) (V :
    Word) : K (tri (tri m n t) a V) (tri c (tri m n t) V) :=
  @Tristar3.Core.carry_past Word tri K pushM pullM sym nest tsen trans m n t a b c w hr ht V
theorem Core.row_word {m n a b c a' b' c' : Word} (ha : K (tri m n a) (tri a' m n)) (hb : K (tri m n b) (tri b' m n))
    (hc : K (tri m n c) (tri c' m n)) : K (tri m n (tri a b c)) (tri (tri a' b' c') m n) :=
  @Tristar3.Core.row_word Word tri K pushM pullM sym nest tsen trans m n a b c a' b' c' ha hb hc
theorem Core.carry_rowed {m n t a b w : Word} (hr : K (tri m n t) (tri t m n)) (h : K (tri t a w) (tri b t w)) (V :
    Word) : K (tri t (tri m n a) V) (tri (tri m n b) t V) :=
  @Tristar3.Core.carry_rowed Word tri K pushM pullM sym nest tsen trans m n t a b w hr h V
theorem Core.carry_to {t a a' b b' v w : Word} (h : K (tri t a v) (tri b t v)) (h' : K (tri t a' w) (tri b' t w)) (e :
    K a a') : K b b' :=
  @Tristar3.Core.carry_to Word tri K pushM pullM sym nest tsen trans t a a' b b' v w h h' e
theorem Core.carry_from {t a a' b b' v w : Word} (h : K (tri t a v) (tri b t v)) (h' : K (tri t a' w) (tri b' t w)) (e
    : K b b') : K a a' :=
  @Tristar3.Core.carry_from Word tri K pushM pullM sym nest tsen trans t a a' b b' v w h h' e
theorem Core.carry_carry {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (ha : K (tri s a v) (tri
    a' s v)) (hb : K (tri s b w) (tri b' s w)) (h : K (tri t a x) (tri b t x)) (V : Word) : K (tri t' a' V) (tri b' t'
    V) :=
  @Tristar3.Core.carry_carry Word tri K pushM pullM sym nest tsen trans s t a b t' a' b' u v w x ht ha hb h V
theorem Core.carry_back {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (ha : K (tri s a v) (tri
    a' s v)) (hb : K (tri s b w) (tri b' s w)) (h : K (tri t' a' x) (tri b' t' x)) (V : Word) : K (tri t a V) (tri b t
    V) :=
  @Tristar3.Core.carry_back Word tri K pushM pullM sym nest tsen trans s t a b t' a' b' u v w x ht ha hb h V
theorem Core.carry_past_back {m n t a b c w : Word} (hr : K (tri m n b) (tri c m n)) (h : K (tri (tri m n t) a w) (tri
    c (tri m n t) w)) (V : Word) : K (tri t a V) (tri b t V) :=
  @Tristar3.Core.carry_past_back Word tri K pushM pullM sym nest tsen trans m n t a b c w hr h V
theorem Core.carry_carry_to {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (ha : K (tri s a v)
    (tri a' s v)) (h : K (tri t a x) (tri b t x)) (h' : K (tri t' a' w) (tri b' t' w)) (V : Word) : K (tri s b V) (tri
    b' s V) :=
  @Tristar3.Core.carry_carry_to Word tri K pushM pullM sym nest tsen trans s t a b t' a' b' u v w x ht ha h h' V
theorem Core.carry_carry_from {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (hb : K (tri s b v)
    (tri b' s v)) (h : K (tri t a x) (tri b t x)) (h' : K (tri t' a' w) (tri b' t' w)) (V : Word) : K (tri s a V) (tri
    a' s V) :=
  @Tristar3.Core.carry_carry_from Word tri K pushM pullM sym nest tsen trans s t a b t' a' b' u v w x ht hb h h' V
end

/-! ## The centre (Derived rule 3.2; Derived rule 3.7, item 1) -/

section
include tri K pushM pullM sym nest tsen trans
theorem Frame.pass {a x y v w : Word} (h : K (tri a x v) (tri y a v)) (h' : K (tri a y w) (tri x a w)) : K (tri a a x)
    (tri x a a) :=
  @Tristar3.Frame.pass Word tri K pushM pullM sym nest tsen trans a x y v w h h'
theorem Frame.lap {a b c u v w : Word} (h1 : K (tri c a u) (tri b c u)) (h2 : K (tri c b v) (tri a c v)) (h3 : K (tri
    a c w) (tri b a w)) (V : Word) : K (tri c c V) (tri b b V) :=
  @Tristar3.Frame.lap Word tri K pushM pullM sym nest tsen trans a b c u v w h1 h2 h3 V
theorem Frame.braid {a b c u v w : Word} (h1 : K (tri a b u) (tri c a u)) (h2 : K (tri b a v) (tri c b v)) (l : K (tri
    a a w) (tri b b w)) : K (tri a b a) (tri b a b) :=
  @Tristar3.Frame.braid Word tri K pushM pullM sym nest tsen trans a b c u v w h1 h2 l
theorem Frame.turn3 {a b w : Word} (br : K (tri a b a) (tri b a b)) (p : K (tri a a b) (tri b a a)) (l : K (tri a a w)
    (tri b b w)) (V : Word) : K (tri a b (tri a b (tri a b V))) (tri a a (tri a a (tri a a V))) :=
  @Tristar3.Frame.turn3 Word tri K pushM pullM sym nest tsen trans a b w br p l V
theorem Frame.own (a V : Word) : K (tri (tri a a a) a V) (tri a (tri a a a) V) :=
  @Tristar3.Frame.own Word tri K pushM pullM sym nest tsen trans a V
theorem Frame.six (a V : Word) : K (tri a a (tri a a (tri a a V))) (tri (tri a a a) (tri a a a) V) :=
  @Tristar3.Frame.six Word tri K pushM pullM sym nest tsen trans a V
theorem Frame.cube_row {m n t : Word} (h : K (tri m n t) (tri t m n)) : K (tri (tri m n t) (tri m n t) (tri m n t))
    (tri m n (tri m n (tri m n (tri t t t)))) :=
  @Tristar3.Frame.cube_row Word tri K pushM pullM sym nest tsen trans m n t h
theorem Frame.of_exchange {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) : K (tri (tri
    q q q) r V) (tri p (tri q q q) V) :=
  @Tristar3.Frame.of_exchange Word tri K pushM pullM sym nest tsen trans p q r e V
theorem Frame.to_exchange {p q r w : Word} (h : K (tri (tri q q q) r w) (tri p (tri q q q) w)) (V : Word) : K (tri p q
    (tri q q V)) (tri q q (tri q r V)) :=
  @Tristar3.Frame.to_exchange Word tri K pushM pullM sym nest tsen trans p q r w h V
theorem Frame.past {m n t t' a b w : Word} (c : K (tri m n b) (tri b m n)) (e : K t' (tri m n t)) (h : K (tri t a w)
    (tri b t w)) (V : Word) : K (tri t' a V) (tri b t' V) :=
  @Tristar3.Frame.past Word tri K pushM pullM sym nest tsen trans m n t t' a b w c e h V
theorem Frame.row {m n r : Word} (h : K (tri m n r) (tri r m n)) : K (tri m n (tri m n r)) (tri (tri m n r) m n) :=
  @Tristar3.Frame.row Word tri K pushM pullM sym nest tsen trans m n r h
theorem Frame.shift {m n p q r w : Word} (hp : K (tri m n p) (tri p m n)) (hr : K (tri m n r) (tri r m n)) (h : K (tri
    (tri p p p) q w) (tri r (tri p p p) w)) (V : Word) : K (tri (tri (tri m n p) (tri m n p) (tri m n p)) (tri m n q)
    V) (tri (tri m n r) (tri (tri m n p) (tri m n p) (tri m n p)) V) :=
  @Tristar3.Frame.shift Word tri K pushM pullM sym nest tsen trans m n p q r w hp hr h V
theorem Frame.back {t a b v : Word} (h : K (tri t a v) (tri b t v)) (l : K (tri t t a) (tri a t t)) (V : Word) : K
    (tri t b V) (tri a t V) :=
  @Tristar3.Frame.back Word tri K pushM pullM sym nest tsen trans t a b v h l V
theorem Frame.exchange_back {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q))) (l : K (tri (tri q q q)
    (tri q q q) r) (tri r (tri q q q) (tri q q q))) (V : Word) : K (tri r q (tri q q V)) (tri q q (tri q p V)) :=
  @Tristar3.Frame.exchange_back Word tri K pushM pullM sym nest tsen trans p q r e l V
theorem Frame.lap_pass {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q
    q)) (tri q q (tri q p q))) : K (tri (tri q q q) (tri q q q) p) (tri p (tri q q q) (tri q q q)) :=
  @Tristar3.Frame.lap_pass Word tri K pushM pullM sym nest tsen trans p q r e1 e2
theorem Frame.power_row {q s : Word} (h : K (tri q q s) (tri s q q)) : K (tri q q (tri q q s)) (tri (tri q q s) q q)
    :=
  @Tristar3.Frame.power_row Word tri K pushM pullM sym nest tsen trans q s h
theorem Frame.power_step {p q r s w : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri
    q q q)) (tri q q (tri q p q))) (hs : K (tri q q s) (tri s q q)) (h : K (tri (tri s s s) r w) (tri p (tri s s s)
    w)) (V : Word) : K (tri (tri (tri q q s) (tri q q s) (tri q q s)) r V) (tri p (tri (tri q q s) (tri q q s) (tri q
    q s)) V) :=
  @Tristar3.Frame.power_step Word tri K pushM pullM sym nest tsen trans p q r s w e1 e2 hs h V
theorem Frame.level {P R S w : Word} (h : K (tri (tri S S S) R w) (tri P (tri S S S) w)) (V : Word) : K (tri P S (tri
    S S V)) (tri S S (tri S R V)) :=
  @Tristar3.Frame.level Word tri K pushM pullM sym nest tsen trans P R S w h V
theorem Frame.cubes {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (V : Word) : K (tri (tri p p p) (tri q q q) (tri (tri q q q) (tri q q q) V)) (tri (tri q q
    q) (tri q q q) (tri (tri q q q) (tri r r r) V)) :=
  @Tristar3.Frame.cubes Word tri K pushM pullM sym nest tsen trans p q r e1 e2 V
theorem Frame.fifths {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (V : Word) : K (tri (tri p p (tri p p p)) (tri q q (tri q q q)) (tri (tri q q (tri q q q))
    (tri q q (tri q q q)) V)) (tri (tri q q (tri q q q)) (tri q q (tri q q q)) (tri (tri q q (tri q q q)) (tri r r
    (tri r r r)) V)) :=
  @Tristar3.Frame.fifths Word tri K pushM pullM sym nest tsen trans p q r e1 e2 V
theorem Frame.cube_carry {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) : K (tri (tri
    q q q) (tri r r r) V) (tri (tri p p p) (tri q q q) V) :=
  @Tristar3.Frame.cube_carry Word tri K pushM pullM sym nest tsen trans p q r e1 V
theorem Frame.laps {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (V : Word) : K (tri (tri q q q) (tri q
    q q) V) (tri (tri p p p) (tri p p p) V) :=
  @Tristar3.Frame.laps Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3 V
theorem Frame.turn {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) : K (tri p p (tri p
    q (tri q q V))) (tri q q (tri q r (tri r r V))) :=
  @Tristar3.Frame.turn Word tri K pushM pullM sym nest tsen trans p q r e1 V
theorem Frame.cubes_braid {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q
    q q)) (tri q q (tri q p q))) (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (e4 : K (tri r p (tri p p p))
    (tri p p (tri p q p))) : K (tri (tri p p p) (tri q q q) (tri p p p)) (tri (tri q q q) (tri p p p) (tri q q q)) :=
  @Tristar3.Frame.cubes_braid Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3 e4
theorem Frame.lap6 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (V : Word) : K (tri q q (tri q q (tri
    q q V))) (tri p p (tri p p (tri p p V))) :=
  @Tristar3.Frame.lap6 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3 V
theorem Frame.merge {p q r : Word} (e : K (tri q p (tri p p p)) (tri p p (tri p r p))) (V : Word) : K (tri q q (tri p
    p (tri p r V))) (tri q q (tri q p (tri p p V))) :=
  @Tristar3.Frame.merge Word tri K pushM pullM sym nest tsen trans p q r e V
theorem Frame.merged {p q r : Word} (e : K (tri q p (tri p p p)) (tri p p (tri p r p))) (e' : K (tri p r (tri r r r))
    (tri r r (tri r q r))) (V : Word) : K (tri q q (tri p p (tri p r V))) (tri p p (tri r r (tri r q V))) :=
  @Tristar3.Frame.merged Word tri K pushM pullM sym nest tsen trans p q r e e' V
theorem Frame.lap_own {a m n w : Word} (l : K (tri m n w) (tri (tri a a a) (tri a a a) w)) : K (tri m n a) (tri a m n)
    :=
  @Tristar3.Frame.lap_own Word tri K pushM pullM sym nest tsen trans a m n w l
theorem Frame.lap_third {a b c u v w : Word} (h1 : K (tri b c u) (tri a b u)) (h2 : K (tri b a v) (tri c b v)) (h3 : K
    (tri c b w) (tri a c w)) (V : Word) : K (tri b b V) (tri c c V) :=
  @Tristar3.Frame.lap_third Word tri K pushM pullM sym nest tsen trans a b c u v w h1 h2 h3 V
theorem Frame.pair_1 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri q r (tri r r r)) (tri r r
    (tri r p r)) :=
  @Tristar3.Frame.pair_1 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.pair_2 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri r p (tri p p p)) (tri p p
    (tri p q p)) :=
  @Tristar3.Frame.pair_2 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.pair_3 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri p r (tri r r r)) (tri r r
    (tri r q r)) :=
  @Tristar3.Frame.pair_3 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.pair_4 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) : K (tri p r (tri r r r)) (tri r r
    (tri r q r)) :=
  @Tristar3.Frame.pair_4 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.pair_5 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) : K (tri q p (tri p p p)) (tri p p
    (tri p r p)) :=
  @Tristar3.Frame.pair_5 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.pair_6 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) : K (tri q r (tri r r r)) (tri r r
    (tri r p r)) :=
  @Tristar3.Frame.pair_6 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.mixed_1 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r
    r)) (tri r r (tri r q r))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri r q (tri q q q)) (tri q q
    (tri q p q)) :=
  @Tristar3.Frame.mixed_1 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.mixed_2 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r
    r)) (tri r r (tri r q r))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri q r (tri r r r)) (tri r r
    (tri r p r)) :=
  @Tristar3.Frame.mixed_2 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
theorem Frame.mixed_3 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r
    r)) (tri r r (tri r q r))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri r p (tri p p p)) (tri p p
    (tri p q p)) :=
  @Tristar3.Frame.mixed_3 Word tri K pushM pullM sym nest tsen trans p q r e1 e2 e3
end

end

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v)
variable (sym : ∀ (a b : Word), K a b → K b a)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e)))
variable (trans : ∀ (a b c : Word), K a b → K b c → K a c)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
variable (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))

/-! ## Three clauses give the other three (Derived rule 2.5, item 2) -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTBF eFBT
theorem RG.Any3.of_BTF_FBT_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FBT_TBF_TFB Word tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eTBF
theorem RG.Any3.of_BTF_FBT_TBF_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FBT_TBF_BFT Word tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eTBF
theorem RG.Any3.of_BTF_FBT_TBF_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FBT_TBF_FTB Word tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eTBF
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eFBT
theorem RG.Any3.of_BFT_BTF_FBT_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_FBT_TFB Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFBT
theorem RG.Any3.of_BFT_BTF_FBT_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_FBT_TBF Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFBT
theorem RG.Any3.of_BFT_BTF_FBT_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_FBT_FTB Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFBT
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eFBT
theorem RG.Any3.of_BTF_FBT_FTB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FBT_FTB_TBF Word tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eFTB
theorem RG.Any3.of_BTF_FBT_FTB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FBT_FTB_BFT Word tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eFTB
theorem RG.Any3.of_BTF_FBT_FTB_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FBT_FTB_TFB Word tri K F B T pushM pullM sym nest tsen trans eBTF eFBT eFTB
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT
theorem RG.Any3.of_BFT_BTF_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_TFB_TBF Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTFB
theorem RG.Any3.of_BFT_BTF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_TFB_FTB Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTFB
theorem RG.Any3.of_BFT_BTF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_TFB_FBT Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF
theorem RG.Any3.of_BTF_TBF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_TBF_TFB_FBT Word tri K F B T pushM pullM sym nest tsen trans eBTF eTBF eTFB
theorem RG.Any3.of_BTF_TBF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_TBF_TFB_FTB Word tri K F B T pushM pullM sym nest tsen trans eBTF eTBF eTFB
theorem RG.Any3.of_BTF_TBF_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_TBF_TFB_BFT Word tri K F B T pushM pullM sym nest tsen trans eBTF eTBF eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT eTBF eFBT
theorem RG.Any3.of_BFT_FBT_TBF_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_TBF_FTB Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTBF
theorem RG.Any3.of_BFT_FBT_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_TBF_TFB Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTBF
theorem RG.Any3.of_BFT_FBT_TBF_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_TBF_BTF Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTBF
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT eTBF
theorem RG.Any3.of_BFT_TBF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_TBF_TFB_FBT Word tri K F B T pushM pullM sym nest tsen trans eBFT eTBF eTFB
theorem RG.Any3.of_BFT_TBF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_TBF_TFB_FTB Word tri K F B T pushM pullM sym nest tsen trans eBFT eTBF eTFB
theorem RG.Any3.of_BFT_TBF_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_TBF_TFB_BTF Word tri K F B T pushM pullM sym nest tsen trans eBFT eTBF eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTBF
theorem RG.Any3.of_BTF_FTB_TBF_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FTB_TBF_FBT Word tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTBF
theorem RG.Any3.of_BTF_FTB_TBF_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FTB_TBF_BFT Word tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTBF
theorem RG.Any3.of_BTF_FTB_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FTB_TBF_TFB Word tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTBF
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTBF eFBT
theorem RG.Any3.of_FBT_FTB_TBF_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_FTB_TBF_BTF Word tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTBF
theorem RG.Any3.of_FBT_FTB_TBF_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_FTB_TBF_BFT Word tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTBF
theorem RG.Any3.of_FBT_FTB_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_FTB_TBF_TFB Word tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTBF
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT eFBT
theorem RG.Any3.of_BFT_FBT_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_TFB_TBF Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTFB
theorem RG.Any3.of_BFT_FBT_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_TFB_FTB Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTFB
theorem RG.Any3.of_BFT_FBT_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_TFB_BTF Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF
theorem RG.Any3.of_BFT_BTF_TBF_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_TBF_FBT Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTBF
theorem RG.Any3.of_BFT_BTF_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_TBF_TFB Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTBF
theorem RG.Any3.of_BFT_BTF_TBF_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_TBF_FTB Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eTBF
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT
theorem RG.Any3.of_FBT_FTB_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_FTB_TFB_BFT Word tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTFB
theorem RG.Any3.of_FBT_FTB_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_FTB_TFB_BTF Word tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTFB
theorem RG.Any3.of_FBT_FTB_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_FTB_TFB_TBF Word tri K F B T pushM pullM sym nest tsen trans eFBT eFTB eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT
theorem RG.Any3.of_BFT_BTF_FTB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_FTB_TBF Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFTB
theorem RG.Any3.of_BFT_BTF_FTB_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_FTB_TFB Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFTB
theorem RG.Any3.of_BFT_BTF_FTB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_BTF_FTB_FBT Word tri K F B T pushM pullM sym nest tsen trans eBFT eBTF eFTB
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eTBF eFBT
theorem RG.Any3.of_FBT_TBF_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_TBF_TFB_BFT Word tri K F B T pushM pullM sym nest tsen trans eFBT eTBF eTFB
theorem RG.Any3.of_FBT_TBF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_TBF_TFB_FTB Word tri K F B T pushM pullM sym nest tsen trans eFBT eTBF eTFB
theorem RG.Any3.of_FBT_TBF_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_FBT_TBF_TFB_BTF Word tri K F B T pushM pullM sym nest tsen trans eFBT eTBF eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT
theorem RG.Any3.of_BFT_FBT_FTB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_FTB_BTF Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eFTB
theorem RG.Any3.of_BFT_FBT_FTB_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_FTB_TFB Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eFTB
theorem RG.Any3.of_BFT_FBT_FTB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FBT_FTB_TBF Word tri K F B T pushM pullM sym nest tsen trans eBFT eFBT eFTB
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eTBF
theorem RG.Any3.of_FTB_TBF_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_FTB_TBF_TFB_BTF Word tri K F B T pushM pullM sym nest tsen trans eFTB eTBF eTFB
theorem RG.Any3.of_FTB_TBF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_FTB_TBF_TFB_FBT Word tri K F B T pushM pullM sym nest tsen trans eFTB eTBF eTFB
theorem RG.Any3.of_FTB_TBF_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_FTB_TBF_TFB_BFT Word tri K F B T pushM pullM sym nest tsen trans eFTB eTBF eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB
theorem RG.Any3.of_BTF_FTB_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FTB_TFB_BFT Word tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTFB
theorem RG.Any3.of_BTF_FTB_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FTB_TFB_TBF Word tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTFB
theorem RG.Any3.of_BTF_FTB_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BTF_FTB_TFB_FBT Word tri K F B T pushM pullM sym nest tsen trans eBTF eFTB eTFB
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eBFT
theorem RG.Any3.of_BFT_FTB_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FTB_TFB_BTF Word tri K F B T pushM pullM sym nest tsen trans eBFT eFTB eTFB
theorem RG.Any3.of_BFT_FTB_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FTB_TFB_TBF Word tri K F B T pushM pullM sym nest tsen trans eBFT eFTB eTFB
theorem RG.Any3.of_BFT_FTB_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  @Tristar3.Restated.RG.Any3.of_BFT_FTB_TFB_FBT Word tri K F B T pushM pullM sym nest tsen trans eBFT eFTB eTFB
end

/-! ## The clauses in front of every word (Derived rule 2.5) -/

include tri F B T K pushM pullM sym nest tsen trans eTBF in
theorem Spine.Kernel.tie_F_zzzy (w : Word) : K (tri B B (tri B F w)) (tri T B (tri B B w)) :=
  @Tristar3.Restated.Spine.Kernel.tie_F_zzzy Word tri F B T K pushM pullM sym nest tsen trans eTBF w

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Spine.Kernel.tie_F_yyyz (w : Word) : K (tri F F (tri F B w)) (tri T F (tri F F w)) :=
  @Tristar3.Restated.Spine.Kernel.tie_F_yyyz Word tri F B T K pushM pullM sym nest tsen trans eTFB w

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Spine.Kernel.tie_F_zzzx (w : Word) : K (tri B B (tri B T w)) (tri F B (tri B B w)) :=
  @Tristar3.Restated.Spine.Kernel.tie_F_zzzx Word tri F B T K pushM pullM sym nest tsen trans eFBT w

include tri F B T K pushM pullM sym nest tsen trans eBFT in
theorem Spine.Kernel.tie_F_yyyx (w : Word) : K (tri F F (tri F T w)) (tri B F (tri F F w)) :=
  @Tristar3.Restated.Spine.Kernel.tie_F_yyyx Word tri F B T K pushM pullM sym nest tsen trans eBFT w

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Spine.Kernel.tie_F_xxxy (w : Word) : K (tri T T (tri T F w)) (tri B T (tri T T w)) :=
  @Tristar3.Restated.Spine.Kernel.tie_F_xxxy Word tri F B T K pushM pullM sym nest tsen trans eBTF w

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Spine.Kernel.tie_F_xxxz (w : Word) : K (tri T T (tri T B w)) (tri F T (tri T T w)) :=
  @Tristar3.Restated.Spine.Kernel.tie_F_xxxz Word tri F B T K pushM pullM sym nest tsen trans eFTB w

/-! ## The clauses behind every word (Derived rule 3.5) -/

section
include tri F B T K pushM pullM sym nest tsen trans eTBF
theorem Spine.Kernel.tie_B_xzzz (w : Word) : K (tri (tri w T B) B B) (tri (tri w B B) B F) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_xzzz Word tri F B T K pushM pullM sym nest tsen trans eTBF w
theorem Spine.Kernel.tie_B_zzzy (w : Word) : K (tri (tri w B B) B F) (tri (tri w T B) B B) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_zzzy Word tri F B T K pushM pullM sym nest tsen trans eTBF w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB
theorem Spine.Kernel.tie_B_yyyz (w : Word) : K (tri (tri w F F) F B) (tri (tri w T F) F F) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_yyyz Word tri F B T K pushM pullM sym nest tsen trans eTFB w
theorem Spine.Kernel.tie_B_xyyy (w : Word) : K (tri (tri w T F) F F) (tri (tri w F F) F B) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_xyyy Word tri F B T K pushM pullM sym nest tsen trans eTFB w
end

section
include tri F B T K pushM pullM sym nest tsen trans eFBT
theorem Spine.Kernel.tie_B_yzzz (w : Word) : K (tri (tri w F B) B B) (tri (tri w B B) B T) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_yzzz Word tri F B T K pushM pullM sym nest tsen trans eFBT w
theorem Spine.Kernel.tie_B_zzzx (w : Word) : K (tri (tri w B B) B T) (tri (tri w F B) B B) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_zzzx Word tri F B T K pushM pullM sym nest tsen trans eFBT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT
theorem Spine.Kernel.tie_B_zyyy (w : Word) : K (tri (tri w B F) F F) (tri (tri w F F) F T) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_zyyy Word tri F B T K pushM pullM sym nest tsen trans eBFT w
theorem Spine.Kernel.tie_B_yyyx (w : Word) : K (tri (tri w F F) F T) (tri (tri w B F) F F) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_yyyx Word tri F B T K pushM pullM sym nest tsen trans eBFT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF
theorem Spine.Kernel.tie_B_xxxy (w : Word) : K (tri (tri w T T) T F) (tri (tri w B T) T T) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_xxxy Word tri F B T K pushM pullM sym nest tsen trans eBTF w
theorem Spine.Kernel.tie_B_zxxx (w : Word) : K (tri (tri w B T) T T) (tri (tri w T T) T F) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_zxxx Word tri F B T K pushM pullM sym nest tsen trans eBTF w
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB
theorem Spine.Kernel.tie_B_yxxx (w : Word) : K (tri (tri w F T) T T) (tri (tri w T T) T B) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_yxxx Word tri F B T K pushM pullM sym nest tsen trans eFTB w
theorem Spine.Kernel.tie_B_xxxz (w : Word) : K (tri (tri w T T) T B) (tri (tri w F T) T T) :=
  @Tristar3.Restated.Spine.Kernel.tie_B_xxxz Word tri F B T K pushM pullM sym nest tsen trans eFTB w
end

/-! ## The sixth-power relation (Derived rule 3.6) -/

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SF_z_x (W : Word) : K (tri B B (tri B B (tri B B W))) (tri T T (tri T T (tri T T W))) :=
  @Tristar3.Restated.Spine.Kernel.tie_SF_z_x Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT W

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SF_x_z (W : Word) : K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.Restated.Spine.Kernel.tie_SF_x_z Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT W

include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF in
theorem Spine.Kernel.tie_SF_x_y (W : Word) : K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.Restated.Spine.Kernel.tie_SF_x_y Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF W

include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF in
theorem Spine.Kernel.tie_SF_y_x (W : Word) : K (tri F F (tri F F (tri F F W))) (tri T T (tri T T (tri T T W))) :=
  @Tristar3.Restated.Spine.Kernel.tie_SF_y_x Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF W

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF
theorem Spine.Kernel.tie_SF_z_y (W : Word) : K (tri B B (tri B B (tri B B W))) (tri F F (tri F F (tri F F W))) :=
  @Tristar3.Restated.Spine.Kernel.tie_SF_z_y Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF W
theorem Spine.Kernel.tie_SF_y_z (W : Word) : K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  @Tristar3.Restated.Spine.Kernel.tie_SF_y_z Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF W
end

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SB_y_x (W : Word) : K (tri (tri (tri W F F) F F) F F) (tri (tri (tri W T T) T T) T T) :=
  @Tristar3.Restated.Spine.Kernel.tie_SB_y_x Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT W

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SB_x_y (W : Word) : K (tri (tri (tri W T T) T T) T T) (tri (tri (tri W F F) F F) F F) :=
  @Tristar3.Restated.Spine.Kernel.tie_SB_x_y Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT W

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT
theorem Spine.Kernel.tie_SB_z_y (W : Word) : K (tri (tri (tri W B B) B B) B B) (tri (tri (tri W F F) F F) F F) :=
  @Tristar3.Restated.Spine.Kernel.tie_SB_z_y Word tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT W
theorem Spine.Kernel.tie_SB_y_z (W : Word) : K (tri (tri (tri W F F) F F) F F) (tri (tri (tri W B B) B B) B B) :=
  @Tristar3.Restated.Spine.Kernel.tie_SB_y_z Word tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT W
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF
theorem Spine.Kernel.tie_SB_x_z (W : Word) : K (tri (tri (tri W T T) T T) T T) (tri (tri (tri W B B) B B) B B) :=
  @Tristar3.Restated.Spine.Kernel.tie_SB_x_z Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF W
theorem Spine.Kernel.tie_SB_z_x (W : Word) : K (tri (tri (tri W B B) B B) B B) (tri (tri (tri W T T) T T) T T) :=
  @Tristar3.Restated.Spine.Kernel.tie_SB_z_x Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF W
end

/-! ## The clauses at the cubes (Theorem 5.7) -/

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.colour_F_zx (w : Word) : K (tri (tri B B B) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri
    (tri T T T) (tri T T T) (tri (tri T T T) (tri F F F) w)) :=
  @Tristar3.Restated.Spine.Kernel.colour_F_zx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.colour_F_yx (w : Word) : K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri
    (tri T T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) :=
  @Tristar3.Restated.Spine.Kernel.colour_F_yx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.colour_F_zy (w : Word) : K (tri (tri B B B) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri
    (tri F F F) (tri F F F) (tri (tri F F F) (tri T T T) w)) :=
  @Tristar3.Restated.Spine.Kernel.colour_F_zy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
theorem Spine.Kernel.colour_F_xy (w : Word) : K (tri (tri T T T) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri
    (tri F F F) (tri F F F) (tri (tri F F F) (tri B B B) w)) :=
  @Tristar3.Restated.Spine.Kernel.colour_F_xy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.colour_F_xz (w : Word) : K (tri (tri T T T) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri
    (tri B B B) (tri B B B) (tri (tri B B B) (tri F F F) w)) :=
  @Tristar3.Restated.Spine.Kernel.colour_F_xz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
theorem Spine.Kernel.colour_F_yz (w : Word) : K (tri (tri F F F) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri
    (tri B B B) (tri B B B) (tri (tri B B B) (tri T T T) w)) :=
  @Tristar3.Restated.Spine.Kernel.colour_F_yz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB
theorem Spine.Kernel.colour_B_yx (w : Word) : K (tri (tri w (tri F F F) (tri T T T)) (tri T T T) (tri T T T)) (tri
    (tri w (tri T T T) (tri T T T)) (tri T T T) (tri B B B)) :=
  @Tristar3.Restated.Spine.Kernel.colour_B_yx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w
theorem Spine.Kernel.colour_B_zx (w : Word) : K (tri (tri w (tri B B B) (tri T T T)) (tri T T T) (tri T T T)) (tri
    (tri w (tri T T T) (tri T T T)) (tri T T T) (tri F F F)) :=
  @Tristar3.Restated.Spine.Kernel.colour_B_zx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.colour_B_xy (w : Word) : K (tri (tri w (tri T T T) (tri F F F)) (tri F F F) (tri F F F)) (tri
    (tri w (tri F F F) (tri F F F)) (tri F F F) (tri B B B)) :=
  @Tristar3.Restated.Spine.Kernel.colour_B_xy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
theorem Spine.Kernel.colour_B_zy (w : Word) : K (tri (tri w (tri B B B) (tri F F F)) (tri F F F) (tri F F F)) (tri
    (tri w (tri F F F) (tri F F F)) (tri F F F) (tri T T T)) :=
  @Tristar3.Restated.Spine.Kernel.colour_B_zy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.colour_B_yz (w : Word) : K (tri (tri w (tri F F F) (tri B B B)) (tri B B B) (tri B B B)) (tri
    (tri w (tri B B B) (tri B B B)) (tri B B B) (tri T T T)) :=
  @Tristar3.Restated.Spine.Kernel.colour_B_yz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
theorem Spine.Kernel.colour_B_xz (w : Word) : K (tri (tri w (tri T T T) (tri B B B)) (tri B B B) (tri B B B)) (tri
    (tri w (tri B B B) (tri B B B)) (tri B B B) (tri F F F)) :=
  @Tristar3.Restated.Spine.Kernel.colour_B_xz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
end

/-! ## The clauses at the fifth powers (Theorem 5.7) -/

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.lv5F_yx (w : Word) : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B
    (tri B B B)) w)) :=
  @Tristar3.Restated.Spine.Kernel.lv5F_yx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.lv5F_zx (w : Word) : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F
    (tri F F F)) w)) :=
  @Tristar3.Restated.Spine.Kernel.lv5F_zx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.lv5F_zy (w : Word) : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T
    (tri T T T)) w)) :=
  @Tristar3.Restated.Spine.Kernel.lv5F_zy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
theorem Spine.Kernel.lv5F_xy (w : Word) : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B
    (tri B B B)) w)) :=
  @Tristar3.Restated.Spine.Kernel.lv5F_xy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.lv5F_yz (w : Word) : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T
    (tri T T T)) w)) :=
  @Tristar3.Restated.Spine.Kernel.lv5F_yz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
theorem Spine.Kernel.lv5F_xz (w : Word) : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F
    (tri F F F)) w)) :=
  @Tristar3.Restated.Spine.Kernel.lv5F_xz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB
theorem Spine.Kernel.lv5B_zx (w : Word) : K (tri (tri w (tri B B (tri B B B)) (tri T T (tri T T T))) (tri T T (tri T T
    T)) (tri T T (tri T T T))) (tri (tri w (tri T T (tri T T T)) (tri T T (tri T T T))) (tri T T (tri T T T)) (tri F F
    (tri F F F))) :=
  @Tristar3.Restated.Spine.Kernel.lv5B_zx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w
theorem Spine.Kernel.lv5B_yx (w : Word) : K (tri (tri w (tri F F (tri F F F)) (tri T T (tri T T T))) (tri T T (tri T T
    T)) (tri T T (tri T T T))) (tri (tri w (tri T T (tri T T T)) (tri T T (tri T T T))) (tri T T (tri T T T)) (tri B B
    (tri B B B))) :=
  @Tristar3.Restated.Spine.Kernel.lv5B_yx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.lv5B_xy (w : Word) : K (tri (tri w (tri T T (tri T T T)) (tri F F (tri F F F))) (tri F F (tri F F
    F)) (tri F F (tri F F F))) (tri (tri w (tri F F (tri F F F)) (tri F F (tri F F F))) (tri F F (tri F F F)) (tri B B
    (tri B B B))) :=
  @Tristar3.Restated.Spine.Kernel.lv5B_xy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
theorem Spine.Kernel.lv5B_zy (w : Word) : K (tri (tri w (tri B B (tri B B B)) (tri F F (tri F F F))) (tri F F (tri F F
    F)) (tri F F (tri F F F))) (tri (tri w (tri F F (tri F F F)) (tri F F (tri F F F))) (tri F F (tri F F F)) (tri T T
    (tri T T T))) :=
  @Tristar3.Restated.Spine.Kernel.lv5B_zy Word tri F B T K pushM pullM sym nest tsen trans eTFB eBFT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.lv5B_yz (w : Word) : K (tri (tri w (tri F F (tri F F F)) (tri B B (tri B B B))) (tri B B (tri B B
    B)) (tri B B (tri B B B))) (tri (tri w (tri B B (tri B B B)) (tri B B (tri B B B))) (tri B B (tri B B B)) (tri T T
    (tri T T T))) :=
  @Tristar3.Restated.Spine.Kernel.lv5B_yz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
theorem Spine.Kernel.lv5B_xz (w : Word) : K (tri (tri w (tri T T (tri T T T)) (tri B B (tri B B B))) (tri B B (tri B B
    B)) (tri B B (tri B B B))) (tri (tri w (tri B B (tri B B B)) (tri B B (tri B B B))) (tri B B (tri B B B)) (tri F F
    (tri F F F))) :=
  @Tristar3.Restated.Spine.Kernel.lv5B_xz Word tri F B T K pushM pullM sym nest tsen trans eTBF eFBT w
end

/-! ## The merge (Theorem 5.19) -/

section
include tri B T K pushM pullM sym nest tsen trans
theorem Spine.Kernel.mq_pbF_X_1 (W : Word) : K (tri (tri T T B) (tri T T B) W) (tri T T (tri B T (tri T B W))) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbF_X_1 Word tri B T K pushM pullM sym nest tsen trans W
theorem Spine.Kernel.mq_N12_X (a b d e : Word) : K (tri (tri a b (tri T T B)) d e) (tri a (tri b (tri T T B) d) e) :=
  @Tristar3.Restated.Spine.Kernel.mq_N12_X Word tri B T K pushM pullM sym nest tsen trans a b d e
theorem Spine.Kernel.mq_N23_X (a b d e : Word) : K (tri a (tri b (tri T T B) d) e) (tri a b (tri (tri T T B) d e)) :=
  @Tristar3.Restated.Spine.Kernel.mq_N23_X Word tri B T K pushM pullM sym nest tsen trans a b d e
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT eTBF
theorem Spine.Kernel.mq_B2 (w : Word) : K (tri w (tri T T B) (tri B B F)) (tri w (tri B B F) (tri F F T)) :=
  @Tristar3.Restated.Spine.Kernel.mq_B2 Word tri F B T K pushM pullM sym nest tsen trans eBFT eTBF w
theorem Spine.Kernel.mq_F2 (w : Word) : K (tri (tri T T B) (tri B B F) w) (tri (tri B B F) (tri F F T) w) :=
  @Tristar3.Restated.Spine.Kernel.mq_F2 Word tri F B T K pushM pullM sym nest tsen trans eBFT eTBF w
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTBF
theorem Spine.Kernel.mq_B1 (w : Word) : K (tri w (tri F F T) (tri T T B)) (tri w (tri T T B) (tri B B F)) :=
  @Tristar3.Restated.Spine.Kernel.mq_B1 Word tri F B T K pushM pullM sym nest tsen trans eFTB eTBF w
theorem Spine.Kernel.mq_F1 (w : Word) : K (tri (tri F F T) (tri T T B) w) (tri (tri T T B) (tri B B F) w) :=
  @Tristar3.Restated.Spine.Kernel.mq_F1 Word tri F B T K pushM pullM sym nest tsen trans eFTB eTBF w
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF
theorem Spine.Kernel.mq_pbB_X_1 (W : Word) : K (tri (tri W (tri T T B) (tri T T B)) B B) (tri (tri (tri (tri W B B) B
    F) F B) F F) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbB_X_1 Word tri F B T K pushM pullM sym nest tsen trans eTBF W
theorem Spine.Kernel.mq_pbB_X_2 (W : Word) : K (tri (tri (tri W B B) B F) F B) (tri (tri (tri W T T) B B) B B) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbB_X_2 Word tri F B T K pushM pullM sym nest tsen trans eTBF W
end

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Spine.Kernel.mq_pbF_Z_2 (W : Word) : K (tri F F (tri F B (tri B F W))) (tri T T (tri F F (tri F F W))) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbF_Z_2 Word tri F B T K pushM pullM sym nest tsen trans eTFB W

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Spine.Kernel.mq_pbF_X_2 (W : Word) : K (tri B B (tri B T (tri T B W))) (tri F F (tri B B (tri B B W))) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbF_X_2 Word tri F B T K pushM pullM sym nest tsen trans eFBT W

section
include tri F B T K pushM pullM sym nest tsen trans eBFT
theorem Spine.Kernel.mq_pbB_Z_1 (W : Word) : K (tri (tri W (tri B B F) (tri B B F)) F F) (tri (tri (tri (tri W F F) F
    T) T F) T T) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbB_Z_1 Word tri F B T K pushM pullM sym nest tsen trans eBFT W
theorem Spine.Kernel.mq_pbB_Z_2 (W : Word) : K (tri (tri (tri W F F) F T) T F) (tri (tri (tri W B B) F F) F F) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbB_Z_2 Word tri F B T K pushM pullM sym nest tsen trans eBFT W
end

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Spine.Kernel.mq_pbF_Y_2 (W : Word) : K (tri T T (tri T F (tri F T W))) (tri B B (tri T T (tri T T W))) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbF_Y_2 Word tri F B T K pushM pullM sym nest tsen trans eBTF W

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Spine.Kernel.mq_pbB_Y_1 (W : Word) : K (tri (tri W (tri F F T) (tri F F T)) T T) (tri (tri (tri (tri W F F) T
    T) T T) B B) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbB_Y_1 Word tri F B T K pushM pullM sym nest tsen trans eFTB W

section
include tri F T K pushM pullM sym nest tsen trans
theorem Spine.Kernel.mq_pbF_Y_1 (W : Word) : K (tri (tri F F T) (tri F F T) W) (tri F F (tri T F (tri F T W))) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbF_Y_1 Word tri F T K pushM pullM sym nest tsen trans W
theorem Spine.Kernel.mq_N12_Y (a b d e : Word) : K (tri (tri a b (tri F F T)) d e) (tri a (tri b (tri F F T) d) e) :=
  @Tristar3.Restated.Spine.Kernel.mq_N12_Y Word tri F T K pushM pullM sym nest tsen trans a b d e
theorem Spine.Kernel.mq_N23_Y (a b d e : Word) : K (tri a (tri b (tri F F T) d) e) (tri a b (tri (tri F F T) d e)) :=
  @Tristar3.Restated.Spine.Kernel.mq_N23_Y Word tri F T K pushM pullM sym nest tsen trans a b d e
end

section
include tri F B T K pushM pullM sym nest tsen trans
theorem Spine.Kernel.mq_N12_XYZ (a b d e : Word) : K (tri (tri a b (tri (tri T T B) (tri F F T) (tri B B F))) d e)
    (tri a (tri b (tri (tri T T B) (tri F F T) (tri B B F)) d) e) :=
  @Tristar3.Restated.Spine.Kernel.mq_N12_XYZ Word tri F B T K pushM pullM sym nest tsen trans a b d e
theorem Spine.Kernel.mq_N12_Z (a b d e : Word) : K (tri (tri a b (tri B B F)) d e) (tri a (tri b (tri B B F) d) e) :=
  @Tristar3.Restated.Spine.Kernel.mq_N12_Z Word tri F B T K pushM pullM sym nest tsen trans a b d e
theorem Spine.Kernel.mq_N23_Z (a b d e : Word) : K (tri a (tri b (tri B B F) d) e) (tri a b (tri (tri B B F) d e)) :=
  @Tristar3.Restated.Spine.Kernel.mq_N23_Z Word tri F B T K pushM pullM sym nest tsen trans a b d e
theorem Spine.Kernel.mq_N23_XYZ (a b d e : Word) : K (tri a (tri b (tri (tri T T B) (tri F F T) (tri B B F)) d) e)
    (tri a b (tri (tri (tri T T B) (tri F F T) (tri B B F)) d e)) :=
  @Tristar3.Restated.Spine.Kernel.mq_N23_XYZ Word tri F B T K pushM pullM sym nest tsen trans a b d e
theorem Spine.Kernel.mq_pbF_Z_1 (W : Word) : K (tri (tri B B F) (tri B B F) W) (tri B B (tri F B (tri B F W))) :=
  @Tristar3.Restated.Spine.Kernel.mq_pbF_Z_1 Word tri F B T K pushM pullM sym nest tsen trans W
end

/-! ## The odd powers up to the ninth (Derived rule 3.7; Metatheorem C.2, item 4) -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem LinearLevels.lvl3_BF (w : Word) : K (tri (tri B B B) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F
    F F) (tri F F F) (tri (tri F F F) (tri T T T) w)) :=
  @Tristar3.Restated.LinearLevels.lvl3_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl3_BT (w : Word) : K (tri (tri B B B) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T
    T T) (tri T T T) (tri (tri T T T) (tri F F F) w)) :=
  @Tristar3.Restated.LinearLevels.lvl3_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl3_FB (w : Word) : K (tri (tri F F F) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B
    B B) (tri B B B) (tri (tri B B B) (tri T T T) w)) :=
  @Tristar3.Restated.LinearLevels.lvl3_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl3_FT (w : Word) : K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T
    T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) :=
  @Tristar3.Restated.LinearLevels.lvl3_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl3_TB (w : Word) : K (tri (tri T T T) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B
    B B) (tri B B B) (tri (tri B B B) (tri F F F) w)) :=
  @Tristar3.Restated.LinearLevels.lvl3_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl3_TF (w : Word) : K (tri (tri T T T) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F
    F F) (tri F F F) (tri (tri F F F) (tri B B B) w)) :=
  @Tristar3.Restated.LinearLevels.lvl3_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl5_BF (w : Word) : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T
    (tri T T T)) w)) :=
  @Tristar3.Restated.LinearLevels.lvl5_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl5_BT (w : Word) : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F
    (tri F F F)) w)) :=
  @Tristar3.Restated.LinearLevels.lvl5_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl5_FB (w : Word) : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T
    (tri T T T)) w)) :=
  @Tristar3.Restated.LinearLevels.lvl5_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl5_FT (w : Word) : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B
    (tri B B B)) w)) :=
  @Tristar3.Restated.LinearLevels.lvl5_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl5_TB (w : Word) : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F
    (tri F F F)) w)) :=
  @Tristar3.Restated.LinearLevels.lvl5_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl5_TF (w : Word) : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B
    (tri B B B)) w)) :=
  @Tristar3.Restated.LinearLevels.lvl5_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl7_BF (w : Word) : K (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) (tri
    (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F
    (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl7_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl7_BT (w : Word) : K (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) (tri
    (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T
    (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl7_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl7_FB (w : Word) : K (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) (tri
    (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B
    (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl7_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl7_FT (w : Word) : K (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) (tri
    (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T
    (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl7_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl7_TB (w : Word) : K (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) (tri
    (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B
    (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl7_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl7_TF (w : Word) : K (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) (tri
    (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F
    (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl7_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl9_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F F (tri F F
    (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri
    (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F
    F (tri F F F)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl9_BF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl9_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri T T (tri T T (tri T T
    (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri
    (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T
    T (tri T T T)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl9_BT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl9_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri B B (tri B B (tri B B
    (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri
    (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B
    B (tri B B B)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl9_FB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl9_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri T T (tri T T (tri T T
    (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri
    (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T
    T (tri T T T)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl9_FT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl9_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri B B (tri B B (tri B B
    (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri
    (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B
    B (tri B B B)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl9_TB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.lvl9_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri F F (tri F F (tri F F
    (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri
    (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F
    F (tri F F F)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) :=
  @Tristar3.Restated.LinearLevels.lvl9_TF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT w
theorem LinearLevels.pass2_BFT (u w : Word) : K (tri B B (tri F F (tri F u w))) (tri F F (tri F T (tri T u w))) :=
  @Tristar3.Restated.LinearLevels.pass2_BFT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT u w
theorem LinearLevels.pass2_BTF (u w : Word) : K (tri B B (tri T T (tri T u w))) (tri T T (tri T F (tri F u w))) :=
  @Tristar3.Restated.LinearLevels.pass2_BTF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT u w
theorem LinearLevels.pass2_FBT (u w : Word) : K (tri F F (tri B B (tri B u w))) (tri B B (tri B T (tri T u w))) :=
  @Tristar3.Restated.LinearLevels.pass2_FBT Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT u w
theorem LinearLevels.pass2_FTB (u w : Word) : K (tri F F (tri T T (tri T u w))) (tri T T (tri T B (tri B u w))) :=
  @Tristar3.Restated.LinearLevels.pass2_FTB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT u w
theorem LinearLevels.pass2_TBF (u w : Word) : K (tri T T (tri B B (tri B u w))) (tri B B (tri B F (tri F u w))) :=
  @Tristar3.Restated.LinearLevels.pass2_TBF Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT u w
theorem LinearLevels.pass2_TFB (u w : Word) : K (tri T T (tri F F (tri F u w))) (tri F F (tri F B (tri B u w))) :=
  @Tristar3.Restated.LinearLevels.pass2_TFB Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
    eFBT u w
end

end

end TernaryKernel
