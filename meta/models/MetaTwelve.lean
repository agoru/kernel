module

public import MetaLines
public import Twelve

/-! # Metatheorems: the twelve laws of the prelude and the eleven lines have the same models

`lines_iff`: a sort of words, an act, three letters and a relation hold the eleven lines (`Lines`) exactly when they
hold the twelve laws of the prelude (`Twelve`). So the statements of this folder, written over the eleven, are
statements about the twelve: a tie is the conclusion of a chain over the one exactly when it is over the other
(`chain_iff`), a family of ties gives a tie over the one exactly when it does over the other (`implies_iff`), and a
model in which a tie fails refutes it over the twelve (`not_chain12`, `not_implies12`).
-/

@[expose] public section

namespace Tristar3.Meta

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}

/-- the eleven lines, from the twelve laws -/
theorem Twelve.lines (h : Twelve tri F B T K) : Lines tri F B T K where
  carry := h.pushM
  pullF := h.pullF
  pullB := h.pullB
  eBTF := h.eBTF
  eFTB := h.eFTB
  eTFB := h.eTFB
  eBFT := h.eBFT
  eTBF := h.eTBF
  eFBT := h.eFBT
  meet := h.meet
  nest := h.nest

/-- the twelve laws, from the eleven lines -/
theorem Lines.twelve (h : Lines tri F B T K) : Twelve tri F B T K where
  pushM := h.carry
  pullM := pullM_of h.carry h.pullF h.pullB h.meet h.nest
  sym := sym_of h.pullF h.meet h.nest
  eBTF := h.eBTF
  eFTB := h.eFTB
  eTFB := h.eTFB
  eBFT := h.eBFT
  eTBF := h.eTBF
  eFBT := h.eFBT
  nest := h.nest
  tsen := tsen_of h.carry h.pullF h.pullB h.meet h.nest
  trans := trans_of h.pullF h.meet h.nest

/-- **the two forms have the same models** -/
theorem lines_iff : Lines tri F B T K ↔ Twelve tri F B T K := ⟨Lines.twelve, Twelve.lines⟩

end

/-- the statement of a chain of conclusion `s ~ t` over the twelve laws of the prelude -/
def Chain12 (s t : Tm) : Prop :=
  ∀ (Word : Type) (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop),
    Twelve tri F B T K → ∀ ρ : Nat → Word, K (s.ev tri F B T ρ) (t.ev tri F B T ρ)

/-- the statement that the twelve laws with a family of ties `P` give the tie `a ~ b` -/
def Implies12 (P : Tm → Tm → Prop) (a b : Tm) : Prop :=
  ∀ (Word : Type) (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop),
    Twelve tri F B T K → Holds tri F B T K P → ∀ ρ : Nat → Word, K (a.ev tri F B T ρ) (b.ev tri F B T ρ)

/-- chains over the twelve laws and over the eleven lines have the same conclusions -/
theorem chain_iff {s t : Tm} : Chain s t ↔ Chain12 s t :=
  ⟨fun c W tri F B T K h => c W tri F B T K h.lines, fun c W tri F B T K h => c W tri F B T K h.twelve⟩

/-- a family of ties gives the same ties over the twelve laws and over the eleven lines -/
theorem implies_iff {P : Tm → Tm → Prop} {a b : Tm} : Implies P a b ↔ Implies12 P a b :=
  ⟨fun c W tri F B T K h => c W tri F B T K h.lines, fun c W tri F B T K h => c W tri F B T K h.twelve⟩

/-- what no chain over the eleven lines concludes, no chain over the twelve laws concludes -/
theorem not_chain12 {s t : Tm} (h : Chain s t → False) : Chain12 s t → False := fun c => h (chain_iff.2 c)

/-- what no derived rule over the eleven lines gives, none over the twelve laws gives -/
theorem not_implies12 {P : Tm → Tm → Prop} {a b : Tm} (h : Implies P a b → False) : Implies12 P a b → False :=
  fun c => h (implies_iff.2 c)

end Tristar3.Meta

#print axioms Tristar3.Meta.lines_iff
#print axioms Tristar3.Meta.chain_iff
#print axioms Tristar3.Meta.implies_iff
#print axioms Tristar3.Meta.not_chain12
#print axioms Tristar3.Meta.not_implies12
