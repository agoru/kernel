module

public import MetaTower

/-! # Metatheorems: permutation models beside the length

**A metatheorem**. Models of rules on words, read with Lean's core library: statements about the rules, never a step of
a derivation (the header of `MetaLines`).

A permutation model reads a word as a permutation of the points `0, ..., n - 1` beside a count `h`, the length
`2h + 1`: the letters are permutations of count `0`, and the act (`ptri`) composes the three places, the first applied
first, with the counts added and one more. The tie (`ptie`) is the same image at every point and the same count. A
permutation is written by its disjoint cycles (`cyc`, `Perm.ofCycles`), as the article writes it, with its inverse the
same cycles read backwards; a point on no cycle is fixed.

`perm_core`: every permutation model holds the five lines that name no letter (`Core`): compatibility and the
Euclidean rule hold for the tie at each point, associativity is that of composition, and the two cancellations hold as
each permutation has its inverse. `perm_lines`: a permutation model that holds the six exchanges holds the eleven lines.
A tie of two written words, and so each exchange, is decided at the `n` points (`decide`). `ptie_front`: the tie is
carried by two places in front, as by the middle place (`carry`).

The same with no count (`qtri`, `qtie`, `qperm_core`, `qperm_lines`, `qtie_front`): a group read with no length, or
beside the length modulo `m` when the `m` points of a rotation, each letter one step, are added to its points. And two
tools on words: the image of a word under the level `s5`, each letter written as its fifth power (`Tm.s5`), the
family of one tie (`Pair`), the word of five letters (`w5`), and a property of every member of a list, decided member
by member (`AllL`). In a model with no count, a string of letters two at a time (`pre`) reads as one permutation
(`qcv`, `qpre_f`), and words with such strings in front of one word are tied exactly when the strings' permutations
agree (`qtie_pre_of`, `qtie_pre_cancel`).

Each statement here is about a model, a carrier with its maps and its points.
-/

@[expose] public section

namespace Tristar3.Meta

/-- each letter written as its fifth power, `a ↦ [a a [a a a]]`: the image under the level `s5` -/
def Tm.s5 : Tm → Tm
  | .F => .tri .F .F (.tri .F .F .F)
  | .B => .tri .B .B (.tri .B .B .B)
  | .T => .tri .T .T (.tri .T .T .T)
  | .v n => .v n
  | .tri a b c => .tri a.s5 b.s5 c.s5

/-- the family of the one tie `u ~ v` -/
def Pair (u v : Tm) (s t : Tm) : Prop := s = u ∧ t = v

/-- the word of five letters `a b c d e`, read `[a b [c d e]]` -/
def w5 (a b c d e : L3) : Tm := .tri a.tm b.tm (.tri c.tm d.tm e.tm)

/-- a property of every member of a list -/
def AllL {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ AllL P l

/-- a property of every member of a list is decided member by member -/
def AllL.dec {α : Type} (P : α → Prop) (d : ∀ a, Decidable (P a)) : ∀ l : List α, Decidable (AllL P l)
  | [] => isTrue trivial
  | a :: l =>
    match d a, AllL.dec P d l with
    | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isFalse h1, _ => isFalse (fun h => h1 h.1)
    | _, isFalse h2 => isFalse (fun h => h2 h.2)

instance {α : Type} (P : α → Prop) [d : DecidablePred P] (l : List α) : Decidable (AllL P l) := AllL.dec P d l

/-- the five lines that name no letter: compatibility (`carry`), the two cancellations (`pullF`, `pullB`), the
Euclidean rule (`meet`) and associativity (`nest`), each the line of that name -/
structure Core {Word : Type} (tri : Word → Word → Word → Word) (K : Word → Word → Prop) : Prop where
  carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)
  pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v
  pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v
  meet : ∀ a b c : Word, K a c → K b c → K a b
  nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)

/-- the point after `i` on the cycle `first, ..., last`, when `i` is on it -/
def stepIn (first : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | [a], i => if a == i then some first else none
  | a :: b :: r, i => if a == i then some b else stepIn first (b :: r) i

/-- the map of the points written as disjoint cycles: a point on a cycle goes to the next, a point on none is fixed -/
def cyc : List (List Nat) → Nat → Nat
  | [], i => i
  | [] :: cs, i => cyc cs i
  | (a :: r) :: cs, i =>
    match stepIn a (a :: r) i with
    | some j => j
    | none => cyc cs i

set_option genInjectivity false in
/-- a permutation of the points `0, ..., n - 1`: a map `f` and its inverse `g`, each taking the points to points -/
structure Perm (n : Nat) : Type where
  f : Nat → Nat
  g : Nat → Nat
  f_lt : ∀ i, i < n → f i < n
  g_lt : ∀ i, i < n → g i < n
  gf : ∀ i, i < n → g (f i) = i
  fg : ∀ i, i < n → f (g i) = i

/-- the permutation written by its disjoint cycles, its inverse the same cycles read backwards; the four conditions are
decided at the points -/
def Perm.ofCycles (n : Nat) (cs : List (List Nat))
    (h1 : ∀ i, i < n → cyc cs i < n) (h2 : ∀ i, i < n → cyc (cs.map List.reverse) i < n)
    (h3 : ∀ i, i < n → cyc (cs.map List.reverse) (cyc cs i) = i)
    (h4 : ∀ i, i < n → cyc cs (cyc (cs.map List.reverse) i) = i) : Perm n :=
  ⟨cyc cs, cyc (cs.map List.reverse), h1, h2, h3, h4⟩

/-- the inverse: the map and its inverse exchanged -/
def Perm.inv {n : Nat} (a : Perm n) : Perm n := ⟨a.g, a.f, a.g_lt, a.f_lt, a.fg, a.gf⟩

/-- the composite, `a` applied first -/
def Perm.comp {n : Nat} (a b : Perm n) : Perm n :=
  ⟨fun i => b.f (a.f i), fun i => a.g (b.g i), fun i h => b.f_lt _ (a.f_lt i h), fun i h => a.g_lt _ (b.g_lt i h),
    fun i h => by
      show a.g (b.g (b.f (a.f i))) = i
      rw [b.gf _ (a.f_lt i h), a.gf i h],
    fun i h => by
      show b.f (a.f (a.g (b.g i))) = i
      rw [a.fg _ (b.g_lt i h), b.fg i h]⟩

set_option genInjectivity false in
/-- an element of a permutation model: a permutation and a count, read as a word of length `2h + 1` -/
structure PE (n : Nat) : Type where
  p : Perm n
  h : Nat

/-- the act: the three permutations composed, the first applied first, the counts added and one more -/
def ptri {n : Nat} (a b c : PE n) : PE n := ⟨(a.p.comp b.p).comp c.p, a.h + b.h + c.h + 1⟩

/-- a letter: a permutation of count `0` -/
def pl {n : Nat} (p : Perm n) : PE n := ⟨p, 0⟩

/-- the tie: the same image at every point, and the same count -/
def ptie {n : Nat} (a b : PE n) : Prop := (∀ i, i < n → a.p.f i = b.p.f i) ∧ a.h = b.h

/-- a tie of two elements is decided at the `n` points and the counts -/
instance {n : Nat} (a b : PE n) : Decidable (ptie a b) :=
  inferInstanceAs (Decidable ((∀ i, i < n → a.p.f i = b.p.f i) ∧ a.h = b.h))

/-- the tie carried by two places in front: `u ~ v` gives `[a b u] ~ [a b v]` -/
theorem ptie_front {n : Nat} (a b u v : PE n) (huv : ptie u v) : ptie (ptri a b u) (ptri a b v) :=
  ⟨fun i hi => by
    show u.p.f (b.p.f (a.p.f i)) = v.p.f (b.p.f (a.p.f i))
    exact huv.1 _ (b.p.f_lt _ (a.p.f_lt i hi)),
  by show a.h + b.h + u.h + 1 = a.h + b.h + v.h + 1; rw [huv.2]⟩

/-- every permutation model holds the five lines that name no letter -/
theorem perm_core (n : Nat) : Core (@ptri n) ptie where
  carry := fun u v a c huv =>
    ⟨fun i hi => by
      show c.p.f (u.p.f (a.p.f i)) = c.p.f (v.p.f (a.p.f i))
      rw [huv.1 _ (a.p.f_lt i hi)],
    by show a.h + u.h + c.h + 1 = a.h + v.h + c.h + 1; rw [huv.2]⟩
  pullF := fun a b u v h =>
    ⟨fun j hj => by
      have e := h.1 (a.p.g (b.p.g j)) (a.p.g_lt _ (b.p.g_lt j hj))
      have e' : b.p.f (a.p.f (a.p.g (b.p.g j))) = j := by rw [a.p.fg _ (b.p.g_lt j hj), b.p.fg j hj]
      show u.p.f j = v.p.f j
      have e2 : u.p.f (b.p.f (a.p.f (a.p.g (b.p.g j)))) = v.p.f (b.p.f (a.p.f (a.p.g (b.p.g j)))) := e
      rw [e'] at e2; exact e2,
    nlc (a.h + b.h) (Nat.succ.inj h.2)⟩
  pullB := fun a b u v h =>
    ⟨fun i hi => by
      have e : b.p.f (a.p.f (u.p.f i)) = b.p.f (a.p.f (v.p.f i)) := h.1 i hi
      have e1 := congrArg b.p.g e
      rw [b.p.gf _ (a.p.f_lt _ (u.p.f_lt i hi)), b.p.gf _ (a.p.f_lt _ (v.p.f_lt i hi))] at e1
      have e2 := congrArg a.p.g e1
      rw [a.p.gf _ (u.p.f_lt i hi), a.p.gf _ (v.p.f_lt i hi)] at e2
      exact e2,
    by
      have e : u.h + a.h + b.h + 1 = v.h + a.h + b.h + 1 := h.2
      exact nrc a.h (nrc b.h (Nat.succ.inj e))⟩
  meet := fun _ _ _ h1 h2 => ⟨fun i hi => (h1.1 i hi).trans (h2.1 i hi).symm, h1.2.trans h2.2.symm⟩
  nest := fun a b l d e => ⟨fun _ _ => rfl, nest_h a.h b.h l.h d.h e.h⟩

/-- a permutation model that holds the six exchanges holds the eleven lines -/
theorem perm_lines {n : Nat} (F B T : PE n)
    (eBTF : ptie (ptri B T (ptri T T T)) (ptri T T (ptri T F T)))
    (eFTB : ptie (ptri F T (ptri T T T)) (ptri T T (ptri T B T)))
    (eTFB : ptie (ptri T F (ptri F F F)) (ptri F F (ptri F B F)))
    (eBFT : ptie (ptri B F (ptri F F F)) (ptri F F (ptri F T F)))
    (eTBF : ptie (ptri T B (ptri B B B)) (ptri B B (ptri B F B)))
    (eFBT : ptie (ptri F B (ptri B B B)) (ptri B B (ptri B T B))) : Lines (@ptri n) F B T ptie :=
  ⟨(perm_core n).carry, (perm_core n).pullF, (perm_core n).pullB, eBTF, eFTB, eTFB, eBFT, eTBF, eFBT,
    (perm_core n).meet, (perm_core n).nest⟩

/-- the permutation model with no count: the act the composite of the three places, the first applied first -/
def qtri {n : Nat} (a b c : Perm n) : Perm n := (a.comp b).comp c

/-- its tie: the same image at every point -/
def qtie {n : Nat} (a b : Perm n) : Prop := ∀ i, i < n → a.f i = b.f i

/-- a tie of two permutations is decided at the `n` points -/
instance {n : Nat} (a b : Perm n) : Decidable (qtie a b) :=
  inferInstanceAs (Decidable (∀ i, i < n → a.f i = b.f i))

/-- every permutation model with no count holds the five lines that name no letter -/
theorem qperm_core (n : Nat) : Core (@qtri n) qtie where
  carry := fun u v a c huv i hi => by
    show c.f (u.f (a.f i)) = c.f (v.f (a.f i))
    rw [huv _ (a.f_lt i hi)]
  pullF := fun a b u v h j hj => by
    have e : u.f (b.f (a.f (a.g (b.g j)))) = v.f (b.f (a.f (a.g (b.g j)))) := h (a.g (b.g j)) (a.g_lt _ (b.g_lt j hj))
    have e' : b.f (a.f (a.g (b.g j))) = j := by rw [a.fg _ (b.g_lt j hj), b.fg j hj]
    rw [e'] at e; exact e
  pullB := fun a b u v h i hi => by
    have e : b.f (a.f (u.f i)) = b.f (a.f (v.f i)) := h i hi
    have e1 := congrArg b.g e
    rw [b.gf _ (a.f_lt _ (u.f_lt i hi)), b.gf _ (a.f_lt _ (v.f_lt i hi))] at e1
    have e2 := congrArg a.g e1
    rw [a.gf _ (u.f_lt i hi), a.gf _ (v.f_lt i hi)] at e2
    exact e2
  meet := fun _ _ _ h1 h2 i hi => (h1 i hi).trans (h2 i hi).symm
  nest := fun _ _ _ _ _ _ _ => rfl

/-- a permutation model with no count that holds the six exchanges holds the eleven lines -/
theorem qperm_lines {n : Nat} (F B T : Perm n)
    (eBTF : qtie (qtri B T (qtri T T T)) (qtri T T (qtri T F T)))
    (eFTB : qtie (qtri F T (qtri T T T)) (qtri T T (qtri T B T)))
    (eTFB : qtie (qtri T F (qtri F F F)) (qtri F F (qtri F B F)))
    (eBFT : qtie (qtri B F (qtri F F F)) (qtri F F (qtri F T F)))
    (eTBF : qtie (qtri T B (qtri B B B)) (qtri B B (qtri B F B)))
    (eFBT : qtie (qtri F B (qtri B B B)) (qtri B B (qtri B T B))) : Lines (@qtri n) F B T qtie :=
  ⟨(qperm_core n).carry, (qperm_core n).pullF, (qperm_core n).pullB, eBTF, eFTB, eTFB, eBFT, eTBF, eFBT,
    (qperm_core n).meet, (qperm_core n).nest⟩

/-- the tie carried by two places in front, in a model with no count -/
theorem qtie_front {n : Nat} (a b u v : Perm n) (huv : qtie u v) : qtie (qtri a b u) (qtri a b v) :=
  fun i hi => by
    show u.f (b.f (a.f i)) = v.f (b.f (a.f i))
    exact huv _ (b.f_lt _ (a.f_lt i hi))

/-- the identity permutation -/
def Perm.one (n : Nat) : Perm n := ⟨fun i => i, fun i => i, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

/-- a letter read at three permutations -/
def L3.q {n : Nat} (F B T : Perm n) : L3 → Perm n
  | .F => F
  | .B => B
  | .T => T

/-- a letter's word read at three permutations is its permutation -/
theorem L3.q_ev {n : Nat} (F B T : Perm n) (ρ : Nat → Perm n) (a : L3) : a.tm.ev qtri F B T ρ = a.q F B T := by
  cases a <;> rfl

/-- the permutation of the letters of `pre l`, composed, the first applied first -/
def qcv {n : Nat} (F B T : Perm n) : List (L3 × L3) → Perm n
  | [] => Perm.one n
  | (p, q) :: l => ((p.q F B T).comp (q.q F B T)).comp (qcv F B T l)

/-- `pre l w` read at a point: the letters of `l`, then `w` -/
theorem qpre_f {n : Nat} (F B T : Perm n) (ρ : Nat → Perm n) (w : Tm) :
    ∀ (l : List (L3 × L3)) (i : Nat), ((pre l w).ev qtri F B T ρ).f i = (w.ev qtri F B T ρ).f ((qcv F B T l).f i)
  | [], _ => rfl
  | (p, q) :: l, i => by
    show ((pre l w).ev qtri F B T ρ).f ((q.tm.ev qtri F B T ρ).f ((p.tm.ev qtri F B T ρ).f i)) = _
    rw [L3.q_ev, L3.q_ev, qpre_f F B T ρ w l]
    rfl

/-- two strings of letters with one permutation give tied words before every word -/
theorem qtie_pre_of {n : Nat} (F B T : Perm n) (ρ : Nat → Perm n) (w : Tm) (l₁ l₂ : List (L3 × L3))
    (h : ∀ i, i < n → (qcv F B T l₁).f i = (qcv F B T l₂).f i) :
    qtie ((pre l₁ w).ev qtri F B T ρ) ((pre l₂ w).ev qtri F B T ρ) := fun i hi => by
  rw [qpre_f, qpre_f, h i hi]

/-- tied words `pre l₁ w` and `pre l₂ w` give one permutation of the two strings -/
theorem qtie_pre_cancel {n : Nat} (F B T : Perm n) (ρ : Nat → Perm n) (w : Tm) (l₁ l₂ : List (L3 × L3))
    (h : qtie ((pre l₁ w).ev qtri F B T ρ) ((pre l₂ w).ev qtri F B T ρ)) :
    ∀ i, i < n → (qcv F B T l₁).f i = (qcv F B T l₂).f i := fun i hi => by
  have e := h i hi
  rw [qpre_f, qpre_f] at e
  have e2 := congrArg (w.ev qtri F B T ρ).g e
  rw [(w.ev qtri F B T ρ).gf _ ((qcv F B T l₁).f_lt i hi), (w.ev qtri F B T ρ).gf _ ((qcv F B T l₂).f_lt i hi)] at e2
  exact e2

#print axioms perm_core
#print axioms perm_lines
#print axioms ptie_front
#print axioms qperm_core
#print axioms qperm_lines
#print axioms qtie_front
#print axioms L3.q_ev
#print axioms qpre_f
#print axioms qtie_pre_of
#print axioms qtie_pre_cancel

end Tristar3.Meta
