module

/-! # Metatheorems: the eleven lines as one structure, chains and derived rules as statements about them

**A metatheorem**. This folder is not the kernel and no proof of the kernel reads it: it is read with Lean's core
library and inductive types, its files import files of `meta/` alone, and the whitelist reads them on a tree of their
own, as semantic, so that no module of derivations imports them. Every statement here is about the rules, proved by ordinary
mathematics with a model, never a step of a derivation.

Here: the words of the signature with word variables (`Tm`) and their reading in any sort of words (`Tm.ev`); the eleven
lines of `prelude/Prelude.lean` as one structure (`Lines`, each field the line of that name, word for word); the
statement of a chain, a tie at every reading of its word variables over every sort, act, letters and relation that
hold the lines (`Chain`); a family of ties holding in a sort of words, each tie at every reading (`Holds`); and the
statement that the lines with a family of ties give a tie (`Implies`), which every derived rule from ties of the family
to that tie proves, a collapse rule among them when the tie is of two letters. A chain of conclusion `s ~ t` is a
proof of `Chain s t`: it takes the lines it uses, each a field of `Lines`, and its word variables, each a value of the
reading `ρ`.

The two theorems that every metatheorem of this folder uses: a model of the lines in which a tie fails at one reading
shows that no chain concludes it (`not_chain`), and a model of the lines in which a family of ties holds and a tie
fails at one reading shows that no derived rule takes the family to that tie (`not_implies`); with two letters apart in
the model, no collapse rule takes the family to them.

A statement over the lines is a Horn clause of ties, which denies no tie; "no chain concludes `s ~ t`" is a statement
about every derivation over the lines.
-/

@[expose] public section

namespace Tristar3.Meta

set_option genInjectivity false in
/-- the words of the signature: the three letters, the word variables, and the act -/
inductive Tm : Type where
  | F : Tm
  | B : Tm
  | T : Tm
  | v : Nat → Tm
  | tri : Tm → Tm → Tm → Tm

/-- a word read in a sort of words, at an act, three letters and a value of each word variable -/
def Tm.ev {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (ρ : Nat → Word) : Tm → Word
  | .F => F
  | .B => B
  | .T => T
  | .v n => ρ n
  | .tri a b c => tri (a.ev tri F B T ρ) (b.ev tri F B T ρ) (c.ev tri F B T ρ)

/-- the eleven lines of the prelude, each field the line of that name word for word -/
structure Lines {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop) : Prop where
  carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)
  pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v
  pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v
  eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))
  eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))
  eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))
  eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))
  eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))
  eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))
  meet : ∀ a b c : Word, K a c → K b c → K a b
  nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)

/-- the statement of a chain of conclusion `s ~ t`: the tie at every reading of its word variables, over every sort of
words, act, letters and relation that hold the eleven lines -/
def Chain (s t : Tm) : Prop :=
  ∀ (Word : Type) (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop),
    Lines tri F B T K → ∀ ρ : Nat → Word, K (s.ev tri F B T ρ) (t.ev tri F B T ρ)

/-- a model of the lines in which the tie fails at one reading: no chain concludes it -/
theorem not_chain {s t : Tm} {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word}
    {K : Word → Word → Prop} (h : Lines tri F B T K) (ρ : Nat → Word)
    (hf : K (s.ev tri F B T ρ) (t.ev tri F B T ρ) → False) : Chain s t → False :=
  fun c => hf (c Word tri F B T K h ρ)

/-- a family of ties holds in a sort of words: each tie `s ~ t` of the family (`P s t`) at every reading of its word
variables -/
def Holds {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (P : Tm → Tm → Prop) : Prop :=
  ∀ s t : Tm, P s t → ∀ ρ : Nat → Word, K (s.ev tri F B T ρ) (t.ev tri F B T ρ)

/-- the statement that the lines with the family of ties `P` give the tie `a ~ b` at every reading: every derived rule
whose premises are ties of the family and whose conclusion is `a ~ b` proves it, and a collapse rule is the case where
`a` and `b` are two letters -/
def Implies (P : Tm → Tm → Prop) (a b : Tm) : Prop :=
  ∀ (Word : Type) (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop),
    Lines tri F B T K → Holds tri F B T K P → ∀ ρ : Nat → Word, K (a.ev tri F B T ρ) (b.ev tri F B T ρ)

/-- a model of the lines in which the family `P` holds and `a ~ b` fails at one reading: no derived rule takes ties of
the family to `a ~ b` -/
theorem not_implies {P : Tm → Tm → Prop} {a b : Tm} {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word}
    {K : Word → Word → Prop} (h : Lines tri F B T K) (hP : Holds tri F B T K P) (ρ : Nat → Word)
    (hab : K (a.ev tri F B T ρ) (b.ev tri F B T ρ) → False) : Implies P a b → False :=
  fun c => hab (c Word tri F B T K h hP ρ)

#print axioms not_chain
#print axioms not_implies

end Tristar3.Meta
