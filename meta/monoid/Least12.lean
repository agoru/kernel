module

public import Perms
public import Premise
public import Q6Free
public import Twelve

/-!
# Bridge: the least relation that holds the twelve laws of the prelude

**A bridge**: this file is not a kernel file. `Least12 F B T u v` holds when every relation on words that holds the
twelve laws of the prelude (`Twelve`) at the letters `F`, `B`, `T` ties `u` and `v`; `Least12P P F B T u v`, when every
such relation that ties the two words of each pair of the list `P` does. The files of this folder read the laws in the
eleven-law form (`Least11`, `Least11P`); the two forms hold of the same relations, so the least relations are one.

* `eleven_twelve`, `twelve_eleven`: a relation that holds the one form holds the other.
* `least12_iff`, `least12P_iff`: the two least relations tie the same words, with premises too.
* `q6_free12`: **the twelve laws derive a tie of two words exactly when their strings are equal in `Q6`**.
* `group_reading12`: **with the premises `P`, exactly when their strings are equal in the group of `Q6` with the
  premises as further relations**.
* `core6P_iff`: the six laws of the prelude that name no letter and the five lines that name none give the same ties
  from any premises; so what `cyclic_alone` and `clause_alone` say of the five holds of the six (`cyclic_alone6`,
  `clause_alone6`).
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3 Qn Meta

/-- the least relation on words that holds the twelve laws of the prelude at the letters `F`, `B`, `T` -/
def Least12 (F B T : Word) (u v : Word) : Prop :=
  ∀ (K : Word → Word → Prop), Twelve Word.tri F B T K → K u v

/-- the least relation on words that holds the twelve laws of the prelude at the letters `F`, `B`, `T` and ties the two
words of each pair of the list `P` -/
def Least12P (P : List (Word × Word)) (F B T : Word) (u v : Word) : Prop :=
  ∀ (K : Word → Word → Prop), Twelve Word.tri F B T K → (∀ p : Word × Word, p ∈ P → K p.1 p.2) → K u v

variable {F B T : Word}

/-- what ties two words in every relation that holds the eleven lines ties them in every one that holds the twelve -/
theorem eleven_twelve {u v : Word} (h : Least11 F B T u v) : Least12 F B T u v :=
  fun K t => h K t.pushM t.pullF t.pullB t.eBTF t.eFTB t.eTFB t.eBFT t.eTBF t.eFBT t.meet t.nest

/-- and the other way round -/
theorem twelve_eleven {u v : Word} (h : Least12 F B T u v) : Least11 F B T u v :=
  fun K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest => h K
    ⟨carry, pullM_of carry pullF pullB meet nest, sym_of pullF meet nest, eBTF, eFTB, eTFB, eBFT, eTBF, eFBT, nest,
      tsen_of carry pullF pullB meet nest, trans_of pullF meet nest⟩

/-- the two forms have one least relation -/
theorem least12_iff {u v : Word} : Least12 F B T u v ↔ Least11 F B T u v := ⟨twelve_eleven, eleven_twelve⟩

/-- the two forms have one least relation with the premises `P` -/
theorem least12P_iff {P : List (Word × Word)} {u v : Word} : Least12P P F B T u v ↔ Least11P P F B T u v :=
  ⟨fun h K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest => h K
      ⟨carry, pullM_of carry pullF pullB meet nest, sym_of pullF meet nest, eBTF, eFTB, eTFB, eBFT, eTBF, eFBT, nest,
        tsen_of carry pullF pullB meet nest, trans_of pullF meet nest⟩,
    fun h K t => h K t.pushM t.pullF t.pullB t.eBTF t.eFTB t.eTFB t.eBFT t.eTBF t.eFBT t.meet t.nest⟩

/-- **the twelve laws at the letters derive exactly the equalities of `Q6` between words** -/
theorem q6_free12 {u v : Word} : Least12 Word.C Word.B Word.A u v ↔ QEq (str u) (str v) :=
  least12_iff.trans q6_free11

/-- **the group reading of premises, over the twelve laws** -/
theorem group_reading12 {P : List (Word × Word)} {u v : Word} :
    Least12P P .C .B .A u v ↔ GpEq P (ps (str u)) (ps (str v)) :=
  least12P_iff.trans group_reading

/-- the least relation on words that holds the six laws of the prelude that name no letter and ties the two words of each
pair of the list `P` -/
def Core6P (P : List (Word × Word)) (u v : Word) : Prop :=
  ∀ (K : Word → Word → Prop),
    (∀ u v a c : Word, K u v → K (Word.tri a u c) (Word.tri a v c)) →
    (∀ a b u v : Word, K (Word.tri a u b) (Word.tri a v b) → K u v) →
    (∀ a b : Word, K a b → K b a) →
    (∀ a b l d e : Word, K (Word.tri (Word.tri a b l) d e) (Word.tri a (Word.tri b l d) e)) →
    (∀ a b l d e : Word, K (Word.tri a (Word.tri b l d) e) (Word.tri a b (Word.tri l d e))) →
    (∀ a b c : Word, K a b → K b c → K a c) →
    (∀ p : Word × Word, p ∈ P → K p.1 p.2) →
    K u v

/-- the six laws and the five lines that name no letter give the same ties from the premises `P` -/
theorem core6P_iff {P : List (Word × Word)} {u v : Word} : Core6P P u v ↔ Least5P P u v :=
  ⟨fun h K carry pullF pullB meet nest => h K carry (pullM_of carry pullF pullB meet nest) (sym_of pullF meet nest) nest
      (tsen_of carry pullF pullB meet nest) (trans_of pullF meet nest),
    fun h K pushM pullM sym nest tsen trans => h K pushM
      (fun a b u v h1 => pullM (Word.tri a a b) a u v (trans _ _ _ (nest a a b u a)
        (trans _ _ _ (pushM _ _ a a h1) (sym _ _ (nest a a b v a)))))
      (fun a b u v h1 => pullM b (Word.tri a b b) u v (trans _ _ _ (sym _ _ (tsen b u a b b))
        (trans _ _ _ (pushM _ _ b b h1) (tsen b v a b b))))
      (fun a b c h1 h2 => trans a c b h1 (sym b c h2)) nest⟩

/-- **over the core, the three clauses of a rotation of the letters give no other clause** -/
theorem cyclic_alone6 {a b : G} (n : a ≠ b) :
    (Core6P [clw (.x, .z), clw (.y, .x), clw (.z, .y)] (clw (a, b)).1 (clw (a, b)).2 → b = a.rh) ∧
      (Core6P [clw (.x, .y), clw (.y, .z), clw (.z, .x)] (clw (a, b)).1 (clw (a, b)).2 → a = b.rh) :=
  ⟨fun h => (cyclic_alone n).1 (core6P_iff.1 h), fun h => (cyclic_alone n).2 (core6P_iff.1 h)⟩

/-- **over the core, two clauses give no third one**, unless the three are the clauses of a rotation of the letters -/
theorem clause_alone6 {p q r : G × G} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) (np : r ≠ p) (nq : r ≠ q)
    (h1 : ¬ (p.2 = p.1.rh ∧ q.2 = q.1.rh ∧ r.2 = r.1.rh)) (h2 : ¬ (p.1 = p.2.rh ∧ q.1 = q.2.rh ∧ r.1 = r.2.rh)) :
    ¬ Core6P [clw p, clw q] (clw r).1 (clw r).2 :=
  fun h => clause_alone hp hq hr np nq h1 h2 (core6P_iff.1 h)

/-- no two letters are tied by the twelve laws -/
theorem l12_apart_FB (h : Least12 Word.C Word.B Word.A Word.C Word.B) : False := l11_apart_FB (twelve_eleven h)
theorem l12_apart_BT (h : Least12 Word.C Word.B Word.A Word.B Word.A) : False := l11_apart_BT (twelve_eleven h)
theorem l12_apart_TF (h : Least12 Word.C Word.B Word.A Word.A Word.C) : False := l11_apart_TF (twelve_eleven h)

end Tristar3.Bridge

#print axioms Tristar3.Bridge.least12_iff
#print axioms Tristar3.Bridge.least12P_iff
#print axioms Tristar3.Bridge.q6_free12
#print axioms Tristar3.Bridge.group_reading12
#print axioms Tristar3.Bridge.l12_apart_FB
#print axioms Tristar3.Bridge.l12_apart_BT
#print axioms Tristar3.Bridge.l12_apart_TF
#print axioms Tristar3.Bridge.core6P_iff
#print axioms Tristar3.Bridge.cyclic_alone6
#print axioms Tristar3.Bridge.clause_alone6
