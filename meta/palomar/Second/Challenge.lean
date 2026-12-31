module

/-!
# The metatheorems of the ternary kernel, second part: what a premise does not give, and three readings

This is the second Palomar entry of the metatheorems of the article "A self-similar ternary kernel: the laws of three
letters under one ternary product" (doi:10.5281/zenodo.25063756); the numbers are those of the article.
**Its proofs use induction**: on words, on strings, on derivations and on numbers, with the inductive types and the
library of Lean's core. The theorems are about the laws, proved by ordinary mathematics, and none is proved by a
derivation from the laws. The first entry of the metatheorems is `palomar/Challenge.lean` of this project; the
derivations, from the twelve laws alone and with no induction, are the entries of the folder `lean/`.

**The words and the laws.** The words are the terms `Tm` over the three letters, word variables `v n` and the one
ternary operation `[u c w]` (`Tm.tri`). The letters are written `T`, `F`, `B`: they are `x`, `y`, `z` of the article.
A word is read in any sort of words, at any operation, three letters and value of each word variable (`Tm.ev`). The
prelude is the twelve laws (`Twelve`, Definition 2.4), at any sort of words, operation, letters and relation `K`, a pair
`u ~ v` being a tie. A family of ties `P` holds when each of its ties holds at every reading of its word variables
(`Holds`), and `Implies12 P a b` says that the twelve laws with the family `P` give `a ~ b`: every relation that holds
the laws and the family ties `a` and `b` at every reading. Every derived rule from ties of `P` to `a ~ b` proves it, so
`Implies12 P a b → False` says that no derived rule from `P` gives `a ~ b`. Letters two at a time before a word,
`[(p₁, q₁), (p₂, q₂), …]` and `w`, are the word `[p₁ q₁ [p₂ q₂ […w]]]` (`pre`), and `L = x⁶` is the lap.

**What a premise does not give.** Let `Θ_n` be the group of the six clauses modulo the sixth power and `(xyz)^(2n)`.
At `n = 5` and at `n = 7` the closing `(xyz)^(2n) w ~ Lⁿ w` at every word `w` gives the closing `(xyz)² w ~ L w` at no
word (6.4(2), `closing_five`, `closing_seven`), and the cancellation of `n` copies `uⁿ ~ vⁿ ⇒ u ~ v` is no derived rule
at `u = (xyz)³`, `v = L xyz` (6.3(3), `copies_five`, `copies_seven`), each member a statement of its own. At length
five, `Θ = Θ_1` identifies the nine pairs of words of the family `Nine` and keeps apart the 687 pairs of the list
`thetaRest`, so the twelve laws with the nine give none of the 687 (6.8(2), `theta_rest_count`, `theta_rest`). That the
list holds all the other pairs of words of length five that lengths and vectors identify, that is, with one length and
one image in `G₀/G₀''`, of order 162, is computed in `tests/finality.py` and is not stated here. Of the congruences of
the layers, (P162) and (G*) do not give each other (D.4(2), `p162_not_gstar`, `gstar_not_p162`), (P162) gives neither
(P54) nor (P18), and neither (P54) nor (G*) gives (P18) (D.4(1) and Table 5, `p162_not_p54`, `p162_not_p18`,
`p54_not_p18`, `gstar_not_p18`), each at every relabelling and every word.

**Three readings.** The crossing map `χ`, each letter twisted by the letters before it, is an involution that keeps
the length, and it carries equality in `M_k(X) = ⟨X | b aᵏ = aᵏ τ_a(b), a²ᵏ = b²ᵏ⟩⁺` onto equality in the twin monoid
`Tw_k(X) = ⟨X | a bᵏ = τ_a(b)ᵏ a, a²ᵏ = b²ᵏ⟩⁺` and back, over any involutory quandle and at any odd `k`; at the three
letters it is not a map of monoids, and `Q6` and `Tw` are neither isomorphic nor anti-isomorphic (B.4(1), (2), B.5,
`crossing_involution`, `crossing_length`, `crossing_carries`, `crossing_carries_back`, `crossing_not_hom`, `no_hom`,
`no_anti`). Rules that are the congruence rules and identities none of whose sides is a word variable give no
cancellation, that of the lap among them (B.6, `no_cancel`, `no_cancel_lap`), and the cube clauses, the twin clauses
and a cube past a cube keep each power of one letter alone (B.9(1), `power_alone`). A reading with 27 states carries
each cube clause and each tie of sixth powers, read from each state, to one state with outputs equal in the dual braid
monoid `B₃* = ⟨x, y, z | yx = xz = zy⟩⁺`; the merge `μ(a) = a a ρ(a)` returns to the base state and reads `a δ³`,
`δ = yx` (C.5(2), (3), `sheets_rules`, `merge_read`); and `zzyyxx`, `xxzzyy`, `yyxxzz` are `δ³` there, the identity that
the proof of C.5(4) uses (`doubled_lap`).

**The definitions.** They are those of the library of this project (`models/`, `base/`), written out here under the
same names in the namespace `Tristar3.Meta`; the theorems are in the namespace `TernaryKernel`.
-/

@[expose] public section

namespace Tristar3.Meta

/-! ## The words, the twelve laws, and what the laws give -/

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

/-- a family of ties holds in a sort of words: each tie `s ~ t` of the family (`P s t`) at every reading of its word
variables -/
def Holds {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (P : Tm → Tm → Prop) : Prop :=
  ∀ s t : Tm, P s t → ∀ ρ : Nat → Word, K (s.ev tri F B T ρ) (t.ev tri F B T ρ)

/-- the twelve laws of the prelude, each field the law of that name word for word -/
structure Twelve {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop) : Prop where
  pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)
  pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v
  sym : ∀ a b : Word, K a b → K b a
  eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))
  eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))
  eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))
  eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))
  eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))
  eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))
  nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)
  tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e))
  trans : ∀ a b c : Word, K a b → K b c → K a c

/-- the statement that the twelve laws with a family of ties `P` give the tie `a ~ b` -/
def Implies12 (P : Tm → Tm → Prop) (a b : Tm) : Prop :=
  ∀ (Word : Type) (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop),
    Twelve tri F B T K → Holds tri F B T K P → ∀ ρ : Nat → Word, K (a.ev tri F B T ρ) (b.ev tri F B T ρ)

set_option genInjectivity false in
/-- the three letters -/
inductive L3 : Type where
  | F : L3
  | B : L3
  | T : L3

/-- a letter as a word -/
def L3.tm : L3 → Tm
  | .F => .F
  | .B => .B
  | .T => .T

/-- letters two at a time before a word: `[(p₁, q₁), (p₂, q₂), …]` and `w` give `[p₁ q₁ [p₂ q₂ […w]]]` -/
def pre : List (L3 × L3) → Tm → Tm
  | [], w => w
  | (p, q) :: l, w => .tri p.tm q.tm (pre l w)

/-- the family of the one tie `u ~ v` -/
def Pair (u v : Tm) (s t : Tm) : Prop := s = u ∧ t = v

/-! ## Every order, and the cancellation of copies (Metatheorems 6.4(2) and 6.3(3)) -/

/-- `(xyz)^(2k)`, its letters two at a time: `(x, y), (z, x), (y, z)`, `k` times -/
def xyzp : Nat → List (L3 × L3)
  | 0 => []
  | k + 1 => (.T, .F) :: (.B, .T) :: (.F, .B) :: xyzp k

/-- `L^k = x^(6k)`, its letters two at a time -/
def lp : Nat → List (L3 × L3)
  | 0 => []
  | k + 1 => (.T, .T) :: (.T, .T) :: (.T, .T) :: lp k

/-- the closing at `xyz` at `k`: `(xyz)^(2k) w ~ L^k w`, at every word `w` -/
def Clos (k : Nat) (s t : Tm) : Prop := ∃ w : Tm, s = pre (xyzp k) w ∧ t = pre (lp k) w

/-- a string of letters of odd length as a word, read `[a b [c d [...]]]` -/
def wstr : List L3 → Tm
  | [] => .T
  | [a] => a.tm
  | a :: b :: r => .tri a.tm b.tm (wstr r)

/-- `(xyz)^k` as a string -/
def xyzs : Nat → List L3
  | 0 => []
  | k + 1 => .T :: .F :: .B :: xyzs k

/-- `(L xyz)^k = (x⁶ x y z)^k` as a string -/
def lxyzs : Nat → List L3
  | 0 => []
  | k + 1 => .T :: .T :: .T :: .T :: .T :: .T :: .T :: .F :: .B :: lxyzs k

/-! ## The prelude at a premise of length five, in the model `Θ` (Metatheorem 6.8(2)) -/

/-- the word of five letters `a b c d e`, read `[a b [c d e]]` -/
def w5 (a b c d e : L3) : Tm := .tri a.tm b.tm (.tri c.tm d.tm e.tm)

/-- the nine pairs of length five that `Θ` identifies: those within `{zzzzz, yxzyx, xyzxy}` and its two relabellings -/
def Nine (s t : Tm) : Prop :=
  (s = (w5 .T .T .T .T .T) ∧ t = (w5 .F .B .T .F .B)) ∨
  (s = (w5 .T .T .T .T .T) ∧ t = (w5 .B .F .T .B .F)) ∨
  (s = (w5 .T .F .B .T .F) ∧ t = (w5 .F .T .B .F .T)) ∨
  (s = (w5 .T .F .B .T .F) ∧ t = (w5 .B .B .B .B .B)) ∨
  (s = (w5 .T .B .F .T .B) ∧ t = (w5 .F .F .F .F .F)) ∨
  (s = (w5 .T .B .F .T .B) ∧ t = (w5 .B .T .F .B .T)) ∨
  (s = (w5 .F .T .B .F .T) ∧ t = (w5 .B .B .B .B .B)) ∨
  (s = (w5 .F .F .F .F .F) ∧ t = (w5 .B .T .F .B .T)) ∨
  (s = (w5 .F .B .T .F .B) ∧ t = (w5 .B .F .T .B .F))

/-- the 687 pairs of length five of Metatheorem 6.8(2) that `Θ` keeps apart, each a pair of words `[a b [c d e]]` -/
def thetaRest : List (Tm × Tm) := [
  ((w5 .T .T .T .T .T), (w5 .T .F .T .T .F)), ((w5 .T .T .T .T .T), (w5 .T .B .T .T .B)), ((w5 .T .T .T .T .T), (w5 .F .T .T .F .T)), ((w5 .T .T .T .T .T), (w5 .F .F .T .F .F)), ((w5 .T .T .T .T .T), (w5 .B .T .T .B .T)), ((w5 .T .T .T .T .T), (w5 .B .B .T .B .B)),
  ((w5 .T .T .T .T .F), (w5 .T .F .T .T .B)), ((w5 .T .T .T .T .F), (w5 .F .T .T .F .F)), ((w5 .T .T .T .T .F), (w5 .F .F .T .F .B)), ((w5 .T .T .T .T .F), (w5 .F .B .T .F .T)), ((w5 .T .T .T .T .F), (w5 .B .T .T .B .F)), ((w5 .T .T .T .T .F), (w5 .B .F .T .B .B)),
  ((w5 .T .T .T .T .F), (w5 .B .B .T .B .T)), ((w5 .T .T .T .T .B), (w5 .T .B .T .T .F)), ((w5 .T .T .T .T .B), (w5 .F .T .T .F .B)), ((w5 .T .T .T .T .B), (w5 .F .F .T .F .T)), ((w5 .T .T .T .T .B), (w5 .F .B .T .F .F)), ((w5 .T .T .T .T .B), (w5 .B .T .T .B .B)),
  ((w5 .T .T .T .T .B), (w5 .B .F .T .B .T)), ((w5 .T .T .T .T .B), (w5 .B .B .T .B .F)), ((w5 .T .T .T .F .T), (w5 .T .F .T .F .F)), ((w5 .T .T .T .F .T), (w5 .T .B .T .F .B)), ((w5 .T .T .T .F .T), (w5 .F .T .T .B .T)), ((w5 .T .T .T .F .T), (w5 .F .F .T .B .F)),
  ((w5 .T .T .T .F .T), (w5 .F .B .T .B .B)), ((w5 .T .T .T .F .T), (w5 .B .F .T .T .F)), ((w5 .T .T .T .F .T), (w5 .B .B .T .T .B)), ((w5 .T .T .T .F .F), (w5 .T .F .T .F .B)), ((w5 .T .T .T .F .F), (w5 .T .B .T .F .T)), ((w5 .T .T .T .F .F), (w5 .F .T .T .B .F)),
  ((w5 .T .T .T .F .F), (w5 .F .F .T .B .B)), ((w5 .T .T .T .F .F), (w5 .F .B .T .B .T)), ((w5 .T .T .T .F .F), (w5 .B .F .T .T .B)), ((w5 .T .T .T .F .B), (w5 .T .F .T .F .T)), ((w5 .T .T .T .F .B), (w5 .T .B .T .F .F)), ((w5 .T .T .T .F .B), (w5 .F .T .T .B .B)),
  ((w5 .T .T .T .F .B), (w5 .F .F .T .B .T)), ((w5 .T .T .T .F .B), (w5 .F .B .T .B .F)), ((w5 .T .T .T .F .B), (w5 .B .B .T .T .F)), ((w5 .T .T .T .B .T), (w5 .T .F .T .B .F)), ((w5 .T .T .T .B .T), (w5 .T .B .T .B .B)), ((w5 .T .T .T .B .T), (w5 .F .F .T .T .F)),
  ((w5 .T .T .T .B .T), (w5 .F .B .T .T .B)), ((w5 .T .T .T .B .T), (w5 .B .T .T .F .T)), ((w5 .T .T .T .B .T), (w5 .B .F .T .F .F)), ((w5 .T .T .T .B .T), (w5 .B .B .T .F .B)), ((w5 .T .T .T .B .F), (w5 .T .F .T .B .B)), ((w5 .T .T .T .B .F), (w5 .T .B .T .B .T)),
  ((w5 .T .T .T .B .F), (w5 .F .F .T .T .B)), ((w5 .T .T .T .B .F), (w5 .B .T .T .F .F)), ((w5 .T .T .T .B .F), (w5 .B .F .T .F .B)), ((w5 .T .T .T .B .F), (w5 .B .B .T .F .T)), ((w5 .T .T .T .B .B), (w5 .T .F .T .B .T)), ((w5 .T .T .T .B .B), (w5 .T .B .T .B .F)),
  ((w5 .T .T .T .B .B), (w5 .F .B .T .T .F)), ((w5 .T .T .T .B .B), (w5 .B .T .T .F .B)), ((w5 .T .T .T .B .B), (w5 .B .F .T .F .T)), ((w5 .T .T .T .B .B), (w5 .B .B .T .F .F)), ((w5 .T .T .F .T .T), (w5 .T .F .F .T .F)), ((w5 .T .T .F .T .T), (w5 .T .B .F .T .B)),
  ((w5 .T .T .F .T .T), (w5 .F .T .F .F .T)), ((w5 .T .T .F .T .T), (w5 .F .F .F .F .F)), ((w5 .T .T .F .T .T), (w5 .F .B .F .F .B)), ((w5 .T .T .F .T .T), (w5 .B .T .F .B .T)), ((w5 .T .T .F .T .T), (w5 .B .F .F .B .F)), ((w5 .T .T .F .T .T), (w5 .B .B .F .B .B)),
  ((w5 .T .T .F .T .F), (w5 .T .F .F .T .B)), ((w5 .T .T .F .T .F), (w5 .T .B .F .T .T)), ((w5 .T .T .F .T .F), (w5 .F .T .F .F .F)), ((w5 .T .T .F .T .F), (w5 .F .B .F .F .T)), ((w5 .T .T .F .T .F), (w5 .B .T .F .B .F)), ((w5 .T .T .F .T .F), (w5 .B .F .F .B .B)),
  ((w5 .T .T .F .T .F), (w5 .B .B .F .B .T)), ((w5 .T .T .F .T .B), (w5 .T .F .F .T .T)), ((w5 .T .T .F .T .B), (w5 .T .B .F .T .F)), ((w5 .T .T .F .T .B), (w5 .F .T .F .F .B)), ((w5 .T .T .F .T .B), (w5 .F .F .F .F .T)), ((w5 .T .T .F .T .B), (w5 .B .T .F .B .B)),
  ((w5 .T .T .F .T .B), (w5 .B .F .F .B .T)), ((w5 .T .T .F .T .B), (w5 .B .B .F .B .F)), ((w5 .T .T .F .F .T), (w5 .T .F .F .F .F)), ((w5 .T .T .F .F .T), (w5 .T .B .F .F .B)), ((w5 .T .T .F .F .T), (w5 .F .T .F .B .T)), ((w5 .T .T .F .F .T), (w5 .F .B .F .B .B)),
  ((w5 .T .T .F .F .T), (w5 .B .T .F .T .T)), ((w5 .T .T .F .F .T), (w5 .B .F .F .T .F)), ((w5 .T .T .F .F .T), (w5 .B .B .F .T .B)), ((w5 .T .T .F .F .F), (w5 .T .B .F .F .T)), ((w5 .T .T .F .F .F), (w5 .F .T .F .B .F)), ((w5 .T .T .F .F .F), (w5 .F .B .F .B .T)),
  ((w5 .T .T .F .F .F), (w5 .B .T .F .T .F)), ((w5 .T .T .F .F .F), (w5 .B .F .F .T .B)), ((w5 .T .T .F .F .F), (w5 .B .B .F .T .T)), ((w5 .T .T .F .F .B), (w5 .T .F .F .F .T)), ((w5 .T .T .F .F .B), (w5 .F .T .F .B .B)), ((w5 .T .T .F .F .B), (w5 .F .B .F .B .F)),
  ((w5 .T .T .F .F .B), (w5 .B .T .F .T .B)), ((w5 .T .T .F .F .B), (w5 .B .F .F .T .T)), ((w5 .T .T .F .F .B), (w5 .B .B .F .T .F)), ((w5 .T .T .F .B .T), (w5 .T .F .F .B .F)), ((w5 .T .T .F .B .T), (w5 .T .B .F .B .B)), ((w5 .T .T .F .B .T), (w5 .F .T .F .T .T)),
  ((w5 .T .T .F .B .T), (w5 .F .F .F .T .F)), ((w5 .T .T .F .B .T), (w5 .F .B .F .T .B)), ((w5 .T .T .F .B .T), (w5 .B .T .F .F .T)), ((w5 .T .T .F .B .T), (w5 .B .B .F .F .B)), ((w5 .T .T .F .B .F), (w5 .T .F .F .B .B)), ((w5 .T .T .F .B .F), (w5 .T .B .F .B .T)),
  ((w5 .T .T .F .B .F), (w5 .F .T .F .T .F)), ((w5 .T .T .F .B .F), (w5 .F .F .F .T .B)), ((w5 .T .T .F .B .F), (w5 .F .B .F .T .T)), ((w5 .T .T .F .B .F), (w5 .B .B .F .F .T)), ((w5 .T .T .F .B .B), (w5 .T .F .F .B .T)), ((w5 .T .T .F .B .B), (w5 .T .B .F .B .F)),
  ((w5 .T .T .F .B .B), (w5 .F .T .F .T .B)), ((w5 .T .T .F .B .B), (w5 .F .F .F .T .T)), ((w5 .T .T .F .B .B), (w5 .F .B .F .T .F)), ((w5 .T .T .F .B .B), (w5 .B .T .F .F .B)), ((w5 .T .T .B .T .T), (w5 .T .F .B .T .F)), ((w5 .T .T .B .T .T), (w5 .T .B .B .T .B)),
  ((w5 .T .T .B .T .T), (w5 .F .T .B .F .T)), ((w5 .T .T .B .T .T), (w5 .F .F .B .F .F)), ((w5 .T .T .B .T .T), (w5 .F .B .B .F .B)), ((w5 .T .T .B .T .T), (w5 .B .T .B .B .T)), ((w5 .T .T .B .T .T), (w5 .B .F .B .B .F)), ((w5 .T .T .B .T .T), (w5 .B .B .B .B .B)),
  ((w5 .T .T .B .T .F), (w5 .T .F .B .T .B)), ((w5 .T .T .B .T .F), (w5 .T .B .B .T .T)), ((w5 .T .T .B .T .F), (w5 .F .T .B .F .F)), ((w5 .T .T .B .T .F), (w5 .F .F .B .F .B)), ((w5 .T .T .B .T .F), (w5 .F .B .B .F .T)), ((w5 .T .T .B .T .F), (w5 .B .T .B .B .F)),
  ((w5 .T .T .B .T .F), (w5 .B .F .B .B .B)), ((w5 .T .T .B .T .B), (w5 .T .F .B .T .T)), ((w5 .T .T .B .T .B), (w5 .T .B .B .T .F)), ((w5 .T .T .B .T .B), (w5 .F .T .B .F .B)), ((w5 .T .T .B .T .B), (w5 .F .F .B .F .T)), ((w5 .T .T .B .T .B), (w5 .F .B .B .F .F)),
  ((w5 .T .T .B .T .B), (w5 .B .T .B .B .B)), ((w5 .T .T .B .T .B), (w5 .B .F .B .B .T)), ((w5 .T .T .B .F .T), (w5 .T .F .B .F .F)), ((w5 .T .T .B .F .T), (w5 .T .B .B .F .B)), ((w5 .T .T .B .F .T), (w5 .F .T .B .B .T)), ((w5 .T .T .B .F .T), (w5 .F .F .B .B .F)),
  ((w5 .T .T .B .F .T), (w5 .F .B .B .B .B)), ((w5 .T .T .B .F .T), (w5 .B .T .B .T .T)), ((w5 .T .T .B .F .T), (w5 .B .F .B .T .F)), ((w5 .T .T .B .F .F), (w5 .T .F .B .F .B)), ((w5 .T .T .B .F .F), (w5 .T .B .B .F .T)), ((w5 .T .T .B .F .F), (w5 .F .T .B .B .F)),
  ((w5 .T .T .B .F .F), (w5 .F .F .B .B .B)), ((w5 .T .T .B .F .F), (w5 .B .T .B .T .F)), ((w5 .T .T .B .F .F), (w5 .B .F .B .T .B)), ((w5 .T .T .B .F .B), (w5 .T .F .B .F .T)), ((w5 .T .T .B .F .B), (w5 .T .B .B .F .F)), ((w5 .T .T .B .F .B), (w5 .F .T .B .B .B)),
  ((w5 .T .T .B .F .B), (w5 .F .F .B .B .T)), ((w5 .T .T .B .F .B), (w5 .B .T .B .T .B)), ((w5 .T .T .B .F .B), (w5 .B .F .B .T .T)), ((w5 .T .T .B .B .T), (w5 .T .F .B .B .F)), ((w5 .T .T .B .B .T), (w5 .T .B .B .B .B)), ((w5 .T .T .B .B .T), (w5 .F .T .B .T .T)),
  ((w5 .T .T .B .B .T), (w5 .F .F .B .T .F)), ((w5 .T .T .B .B .T), (w5 .F .B .B .T .B)), ((w5 .T .T .B .B .T), (w5 .B .T .B .F .T)), ((w5 .T .T .B .B .T), (w5 .B .F .B .F .F)), ((w5 .T .T .B .B .F), (w5 .T .F .B .B .B)), ((w5 .T .T .B .B .F), (w5 .F .T .B .T .F)),
  ((w5 .T .T .B .B .F), (w5 .F .F .B .T .B)), ((w5 .T .T .B .B .F), (w5 .F .B .B .T .T)), ((w5 .T .T .B .B .F), (w5 .B .T .B .F .F)), ((w5 .T .T .B .B .F), (w5 .B .F .B .F .B)), ((w5 .T .T .B .B .B), (w5 .T .F .B .B .T)), ((w5 .T .T .B .B .B), (w5 .F .T .B .T .B)),
  ((w5 .T .T .B .B .B), (w5 .F .F .B .T .T)), ((w5 .T .T .B .B .B), (w5 .F .B .B .T .F)), ((w5 .T .T .B .B .B), (w5 .B .T .B .F .B)), ((w5 .T .T .B .B .B), (w5 .B .F .B .F .T)), ((w5 .T .F .T .T .F), (w5 .T .B .T .T .B)), ((w5 .T .F .T .T .F), (w5 .F .T .T .F .T)),
  ((w5 .T .F .T .T .F), (w5 .F .F .T .F .F)), ((w5 .T .F .T .T .F), (w5 .F .B .T .F .B)), ((w5 .T .F .T .T .F), (w5 .B .T .T .B .T)), ((w5 .T .F .T .T .F), (w5 .B .F .T .B .F)), ((w5 .T .F .T .T .F), (w5 .B .B .T .B .B)), ((w5 .T .F .T .T .B), (w5 .F .T .T .F .F)),
  ((w5 .T .F .T .T .B), (w5 .F .F .T .F .B)), ((w5 .T .F .T .T .B), (w5 .F .B .T .F .T)), ((w5 .T .F .T .T .B), (w5 .B .T .T .B .F)), ((w5 .T .F .T .T .B), (w5 .B .F .T .B .B)), ((w5 .T .F .T .T .B), (w5 .B .B .T .B .T)), ((w5 .T .F .T .F .T), (w5 .T .B .T .F .F)),
  ((w5 .T .F .T .F .T), (w5 .F .T .T .B .B)), ((w5 .T .F .T .F .T), (w5 .F .F .T .B .T)), ((w5 .T .F .T .F .T), (w5 .F .B .T .B .F)), ((w5 .T .F .T .F .T), (w5 .B .B .T .T .F)), ((w5 .T .F .T .F .F), (w5 .T .B .T .F .B)), ((w5 .T .F .T .F .F), (w5 .F .T .T .B .T)),
  ((w5 .T .F .T .F .F), (w5 .F .F .T .B .F)), ((w5 .T .F .T .F .F), (w5 .F .B .T .B .B)), ((w5 .T .F .T .F .F), (w5 .B .F .T .T .F)), ((w5 .T .F .T .F .F), (w5 .B .B .T .T .B)), ((w5 .T .F .T .F .B), (w5 .T .B .T .F .T)), ((w5 .T .F .T .F .B), (w5 .F .T .T .B .F)),
  ((w5 .T .F .T .F .B), (w5 .F .F .T .B .B)), ((w5 .T .F .T .F .B), (w5 .F .B .T .B .T)), ((w5 .T .F .T .F .B), (w5 .B .F .T .T .B)), ((w5 .T .F .T .B .T), (w5 .T .B .T .B .F)), ((w5 .T .F .T .B .T), (w5 .F .B .T .T .F)), ((w5 .T .F .T .B .T), (w5 .B .T .T .F .B)),
  ((w5 .T .F .T .B .T), (w5 .B .F .T .F .T)), ((w5 .T .F .T .B .T), (w5 .B .B .T .F .F)), ((w5 .T .F .T .B .F), (w5 .T .B .T .B .B)), ((w5 .T .F .T .B .F), (w5 .F .F .T .T .F)), ((w5 .T .F .T .B .F), (w5 .F .B .T .T .B)), ((w5 .T .F .T .B .F), (w5 .B .T .T .F .T)),
  ((w5 .T .F .T .B .F), (w5 .B .F .T .F .F)), ((w5 .T .F .T .B .F), (w5 .B .B .T .F .B)), ((w5 .T .F .T .B .B), (w5 .T .B .T .B .T)), ((w5 .T .F .T .B .B), (w5 .F .F .T .T .B)), ((w5 .T .F .T .B .B), (w5 .B .T .T .F .F)), ((w5 .T .F .T .B .B), (w5 .B .F .T .F .B)),
  ((w5 .T .F .T .B .B), (w5 .B .B .T .F .T)), ((w5 .T .F .F .T .T), (w5 .T .B .F .T .F)), ((w5 .T .F .F .T .T), (w5 .F .T .F .F .B)), ((w5 .T .F .F .T .T), (w5 .F .F .F .F .T)), ((w5 .T .F .F .T .T), (w5 .B .T .F .B .B)), ((w5 .T .F .F .T .T), (w5 .B .F .F .B .T)),
  ((w5 .T .F .F .T .T), (w5 .B .B .F .B .F)), ((w5 .T .F .F .T .F), (w5 .T .B .F .T .B)), ((w5 .T .F .F .T .F), (w5 .F .T .F .F .T)), ((w5 .T .F .F .T .F), (w5 .F .F .F .F .F)), ((w5 .T .F .F .T .F), (w5 .F .B .F .F .B)), ((w5 .T .F .F .T .F), (w5 .B .T .F .B .T)),
  ((w5 .T .F .F .T .F), (w5 .B .F .F .B .F)), ((w5 .T .F .F .T .F), (w5 .B .B .F .B .B)), ((w5 .T .F .F .T .B), (w5 .T .B .F .T .T)), ((w5 .T .F .F .T .B), (w5 .F .T .F .F .F)), ((w5 .T .F .F .T .B), (w5 .F .B .F .F .T)), ((w5 .T .F .F .T .B), (w5 .B .T .F .B .F)),
  ((w5 .T .F .F .T .B), (w5 .B .F .F .B .B)), ((w5 .T .F .F .T .B), (w5 .B .B .F .B .T)), ((w5 .T .F .F .F .T), (w5 .F .T .F .B .B)), ((w5 .T .F .F .F .T), (w5 .F .B .F .B .F)), ((w5 .T .F .F .F .T), (w5 .B .T .F .T .B)), ((w5 .T .F .F .F .T), (w5 .B .F .F .T .T)),
  ((w5 .T .F .F .F .T), (w5 .B .B .F .T .F)), ((w5 .T .F .F .F .F), (w5 .T .B .F .F .B)), ((w5 .T .F .F .F .F), (w5 .F .T .F .B .T)), ((w5 .T .F .F .F .F), (w5 .F .B .F .B .B)), ((w5 .T .F .F .F .F), (w5 .B .T .F .T .T)), ((w5 .T .F .F .F .F), (w5 .B .F .F .T .F)),
  ((w5 .T .F .F .F .F), (w5 .B .B .F .T .B)), ((w5 .T .F .F .B .T), (w5 .T .B .F .B .F)), ((w5 .T .F .F .B .T), (w5 .F .T .F .T .B)), ((w5 .T .F .F .B .T), (w5 .F .F .F .T .T)), ((w5 .T .F .F .B .T), (w5 .F .B .F .T .F)), ((w5 .T .F .F .B .T), (w5 .B .T .F .F .B)),
  ((w5 .T .F .F .B .F), (w5 .T .B .F .B .B)), ((w5 .T .F .F .B .F), (w5 .F .T .F .T .T)), ((w5 .T .F .F .B .F), (w5 .F .F .F .T .F)), ((w5 .T .F .F .B .F), (w5 .F .B .F .T .B)), ((w5 .T .F .F .B .F), (w5 .B .T .F .F .T)), ((w5 .T .F .F .B .F), (w5 .B .B .F .F .B)),
  ((w5 .T .F .F .B .B), (w5 .T .B .F .B .T)), ((w5 .T .F .F .B .B), (w5 .F .T .F .T .F)), ((w5 .T .F .F .B .B), (w5 .F .F .F .T .B)), ((w5 .T .F .F .B .B), (w5 .F .B .F .T .T)), ((w5 .T .F .F .B .B), (w5 .B .B .F .F .T)), ((w5 .T .F .B .T .T), (w5 .T .B .B .T .F)),
  ((w5 .T .F .B .T .T), (w5 .F .T .B .F .B)), ((w5 .T .F .B .T .T), (w5 .F .F .B .F .T)), ((w5 .T .F .B .T .T), (w5 .F .B .B .F .F)), ((w5 .T .F .B .T .T), (w5 .B .T .B .B .B)), ((w5 .T .F .B .T .T), (w5 .B .F .B .B .T)), ((w5 .T .F .B .T .F), (w5 .T .B .B .T .B)),
  ((w5 .T .F .B .T .F), (w5 .F .F .B .F .F)), ((w5 .T .F .B .T .F), (w5 .F .B .B .F .B)), ((w5 .T .F .B .T .F), (w5 .B .T .B .B .T)), ((w5 .T .F .B .T .F), (w5 .B .F .B .B .F)), ((w5 .T .F .B .T .B), (w5 .T .B .B .T .T)), ((w5 .T .F .B .T .B), (w5 .F .T .B .F .F)),
  ((w5 .T .F .B .T .B), (w5 .F .F .B .F .B)), ((w5 .T .F .B .T .B), (w5 .F .B .B .F .T)), ((w5 .T .F .B .T .B), (w5 .B .T .B .B .F)), ((w5 .T .F .B .T .B), (w5 .B .F .B .B .B)), ((w5 .T .F .B .F .T), (w5 .T .B .B .F .F)), ((w5 .T .F .B .F .T), (w5 .F .T .B .B .B)),
  ((w5 .T .F .B .F .T), (w5 .F .F .B .B .T)), ((w5 .T .F .B .F .T), (w5 .B .T .B .T .B)), ((w5 .T .F .B .F .T), (w5 .B .F .B .T .T)), ((w5 .T .F .B .F .F), (w5 .T .B .B .F .B)), ((w5 .T .F .B .F .F), (w5 .F .T .B .B .T)), ((w5 .T .F .B .F .F), (w5 .F .F .B .B .F)),
  ((w5 .T .F .B .F .F), (w5 .F .B .B .B .B)), ((w5 .T .F .B .F .F), (w5 .B .T .B .T .T)), ((w5 .T .F .B .F .F), (w5 .B .F .B .T .F)), ((w5 .T .F .B .F .B), (w5 .T .B .B .F .T)), ((w5 .T .F .B .F .B), (w5 .F .T .B .B .F)), ((w5 .T .F .B .F .B), (w5 .F .F .B .B .B)),
  ((w5 .T .F .B .F .B), (w5 .B .T .B .T .F)), ((w5 .T .F .B .F .B), (w5 .B .F .B .T .B)), ((w5 .T .F .B .B .T), (w5 .F .T .B .T .B)), ((w5 .T .F .B .B .T), (w5 .F .F .B .T .T)), ((w5 .T .F .B .B .T), (w5 .F .B .B .T .F)), ((w5 .T .F .B .B .T), (w5 .B .T .B .F .B)),
  ((w5 .T .F .B .B .T), (w5 .B .F .B .F .T)), ((w5 .T .F .B .B .F), (w5 .T .B .B .B .B)), ((w5 .T .F .B .B .F), (w5 .F .T .B .T .T)), ((w5 .T .F .B .B .F), (w5 .F .F .B .T .F)), ((w5 .T .F .B .B .F), (w5 .F .B .B .T .B)), ((w5 .T .F .B .B .F), (w5 .B .T .B .F .T)),
  ((w5 .T .F .B .B .F), (w5 .B .F .B .F .F)), ((w5 .T .F .B .B .B), (w5 .F .T .B .T .F)), ((w5 .T .F .B .B .B), (w5 .F .F .B .T .B)), ((w5 .T .F .B .B .B), (w5 .F .B .B .T .T)), ((w5 .T .F .B .B .B), (w5 .B .T .B .F .F)), ((w5 .T .F .B .B .B), (w5 .B .F .B .F .B)),
  ((w5 .T .B .T .T .F), (w5 .F .T .T .F .B)), ((w5 .T .B .T .T .F), (w5 .F .F .T .F .T)), ((w5 .T .B .T .T .F), (w5 .F .B .T .F .F)), ((w5 .T .B .T .T .F), (w5 .B .T .T .B .B)), ((w5 .T .B .T .T .F), (w5 .B .F .T .B .T)), ((w5 .T .B .T .T .F), (w5 .B .B .T .B .F)),
  ((w5 .T .B .T .T .B), (w5 .F .T .T .F .T)), ((w5 .T .B .T .T .B), (w5 .F .F .T .F .F)), ((w5 .T .B .T .T .B), (w5 .F .B .T .F .B)), ((w5 .T .B .T .T .B), (w5 .B .T .T .B .T)), ((w5 .T .B .T .T .B), (w5 .B .F .T .B .F)), ((w5 .T .B .T .T .B), (w5 .B .B .T .B .B)),
  ((w5 .T .B .T .F .T), (w5 .F .T .T .B .F)), ((w5 .T .B .T .F .T), (w5 .F .F .T .B .B)), ((w5 .T .B .T .F .T), (w5 .F .B .T .B .T)), ((w5 .T .B .T .F .T), (w5 .B .F .T .T .B)), ((w5 .T .B .T .F .F), (w5 .F .T .T .B .B)), ((w5 .T .B .T .F .F), (w5 .F .F .T .B .T)),
  ((w5 .T .B .T .F .F), (w5 .F .B .T .B .F)), ((w5 .T .B .T .F .F), (w5 .B .B .T .T .F)), ((w5 .T .B .T .F .B), (w5 .F .T .T .B .T)), ((w5 .T .B .T .F .B), (w5 .F .F .T .B .F)), ((w5 .T .B .T .F .B), (w5 .F .B .T .B .B)), ((w5 .T .B .T .F .B), (w5 .B .F .T .T .F)),
  ((w5 .T .B .T .F .B), (w5 .B .B .T .T .B)), ((w5 .T .B .T .B .T), (w5 .F .F .T .T .B)), ((w5 .T .B .T .B .T), (w5 .B .T .T .F .F)), ((w5 .T .B .T .B .T), (w5 .B .F .T .F .B)), ((w5 .T .B .T .B .T), (w5 .B .B .T .F .T)), ((w5 .T .B .T .B .F), (w5 .F .B .T .T .F)),
  ((w5 .T .B .T .B .F), (w5 .B .T .T .F .B)), ((w5 .T .B .T .B .F), (w5 .B .F .T .F .T)), ((w5 .T .B .T .B .F), (w5 .B .B .T .F .F)), ((w5 .T .B .T .B .B), (w5 .F .F .T .T .F)), ((w5 .T .B .T .B .B), (w5 .F .B .T .T .B)), ((w5 .T .B .T .B .B), (w5 .B .T .T .F .T)),
  ((w5 .T .B .T .B .B), (w5 .B .F .T .F .F)), ((w5 .T .B .T .B .B), (w5 .B .B .T .F .B)), ((w5 .T .B .F .T .T), (w5 .F .T .F .F .F)), ((w5 .T .B .F .T .T), (w5 .F .B .F .F .T)), ((w5 .T .B .F .T .T), (w5 .B .T .F .B .F)), ((w5 .T .B .F .T .T), (w5 .B .F .F .B .B)),
  ((w5 .T .B .F .T .T), (w5 .B .B .F .B .T)), ((w5 .T .B .F .T .F), (w5 .F .T .F .F .B)), ((w5 .T .B .F .T .F), (w5 .F .F .F .F .T)), ((w5 .T .B .F .T .F), (w5 .B .T .F .B .B)), ((w5 .T .B .F .T .F), (w5 .B .F .F .B .T)), ((w5 .T .B .F .T .F), (w5 .B .B .F .B .F)),
  ((w5 .T .B .F .T .B), (w5 .F .T .F .F .T)), ((w5 .T .B .F .T .B), (w5 .F .B .F .F .B)), ((w5 .T .B .F .T .B), (w5 .B .F .F .B .F)), ((w5 .T .B .F .T .B), (w5 .B .B .F .B .B)), ((w5 .T .B .F .F .T), (w5 .F .T .F .B .F)), ((w5 .T .B .F .F .T), (w5 .F .B .F .B .T)),
  ((w5 .T .B .F .F .T), (w5 .B .T .F .T .F)), ((w5 .T .B .F .F .T), (w5 .B .F .F .T .B)), ((w5 .T .B .F .F .T), (w5 .B .B .F .T .T)), ((w5 .T .B .F .F .B), (w5 .F .T .F .B .T)), ((w5 .T .B .F .F .B), (w5 .F .B .F .B .B)), ((w5 .T .B .F .F .B), (w5 .B .T .F .T .T)),
  ((w5 .T .B .F .F .B), (w5 .B .F .F .T .F)), ((w5 .T .B .F .F .B), (w5 .B .B .F .T .B)), ((w5 .T .B .F .B .T), (w5 .F .T .F .T .F)), ((w5 .T .B .F .B .T), (w5 .F .F .F .T .B)), ((w5 .T .B .F .B .T), (w5 .F .B .F .T .T)), ((w5 .T .B .F .B .T), (w5 .B .B .F .F .T)),
  ((w5 .T .B .F .B .F), (w5 .F .T .F .T .B)), ((w5 .T .B .F .B .F), (w5 .F .F .F .T .T)), ((w5 .T .B .F .B .F), (w5 .F .B .F .T .F)), ((w5 .T .B .F .B .F), (w5 .B .T .F .F .B)), ((w5 .T .B .F .B .B), (w5 .F .T .F .T .T)), ((w5 .T .B .F .B .B), (w5 .F .F .F .T .F)),
  ((w5 .T .B .F .B .B), (w5 .F .B .F .T .B)), ((w5 .T .B .F .B .B), (w5 .B .T .F .F .T)), ((w5 .T .B .F .B .B), (w5 .B .B .F .F .B)), ((w5 .T .B .B .T .T), (w5 .F .T .B .F .F)), ((w5 .T .B .B .T .T), (w5 .F .F .B .F .B)), ((w5 .T .B .B .T .T), (w5 .F .B .B .F .T)),
  ((w5 .T .B .B .T .T), (w5 .B .T .B .B .F)), ((w5 .T .B .B .T .T), (w5 .B .F .B .B .B)), ((w5 .T .B .B .T .F), (w5 .F .T .B .F .B)), ((w5 .T .B .B .T .F), (w5 .F .F .B .F .T)), ((w5 .T .B .B .T .F), (w5 .F .B .B .F .F)), ((w5 .T .B .B .T .F), (w5 .B .T .B .B .B)),
  ((w5 .T .B .B .T .F), (w5 .B .F .B .B .T)), ((w5 .T .B .B .T .B), (w5 .F .T .B .F .T)), ((w5 .T .B .B .T .B), (w5 .F .F .B .F .F)), ((w5 .T .B .B .T .B), (w5 .F .B .B .F .B)), ((w5 .T .B .B .T .B), (w5 .B .T .B .B .T)), ((w5 .T .B .B .T .B), (w5 .B .F .B .B .F)),
  ((w5 .T .B .B .T .B), (w5 .B .B .B .B .B)), ((w5 .T .B .B .F .T), (w5 .F .T .B .B .F)), ((w5 .T .B .B .F .T), (w5 .F .F .B .B .B)), ((w5 .T .B .B .F .T), (w5 .B .T .B .T .F)), ((w5 .T .B .B .F .T), (w5 .B .F .B .T .B)), ((w5 .T .B .B .F .F), (w5 .F .T .B .B .B)),
  ((w5 .T .B .B .F .F), (w5 .F .F .B .B .T)), ((w5 .T .B .B .F .F), (w5 .B .T .B .T .B)), ((w5 .T .B .B .F .F), (w5 .B .F .B .T .T)), ((w5 .T .B .B .F .B), (w5 .F .T .B .B .T)), ((w5 .T .B .B .F .B), (w5 .F .F .B .B .F)), ((w5 .T .B .B .F .B), (w5 .F .B .B .B .B)),
  ((w5 .T .B .B .F .B), (w5 .B .T .B .T .T)), ((w5 .T .B .B .F .B), (w5 .B .F .B .T .F)), ((w5 .T .B .B .B .B), (w5 .F .T .B .T .T)), ((w5 .T .B .B .B .B), (w5 .F .F .B .T .F)), ((w5 .T .B .B .B .B), (w5 .F .B .B .T .B)), ((w5 .T .B .B .B .B), (w5 .B .T .B .F .T)),
  ((w5 .T .B .B .B .B), (w5 .B .F .B .F .F)), ((w5 .F .T .T .F .T), (w5 .F .F .T .F .F)), ((w5 .F .T .T .F .T), (w5 .F .B .T .F .B)), ((w5 .F .T .T .F .T), (w5 .B .T .T .B .T)), ((w5 .F .T .T .F .T), (w5 .B .F .T .B .F)), ((w5 .F .T .T .F .T), (w5 .B .B .T .B .B)),
  ((w5 .F .T .T .F .F), (w5 .F .F .T .F .B)), ((w5 .F .T .T .F .F), (w5 .F .B .T .F .T)), ((w5 .F .T .T .F .F), (w5 .B .T .T .B .F)), ((w5 .F .T .T .F .F), (w5 .B .F .T .B .B)), ((w5 .F .T .T .F .F), (w5 .B .B .T .B .T)), ((w5 .F .T .T .F .B), (w5 .F .F .T .F .T)),
  ((w5 .F .T .T .F .B), (w5 .F .B .T .F .F)), ((w5 .F .T .T .F .B), (w5 .B .T .T .B .B)), ((w5 .F .T .T .F .B), (w5 .B .F .T .B .T)), ((w5 .F .T .T .F .B), (w5 .B .B .T .B .F)), ((w5 .F .T .T .B .T), (w5 .F .F .T .B .F)), ((w5 .F .T .T .B .T), (w5 .F .B .T .B .B)),
  ((w5 .F .T .T .B .T), (w5 .B .F .T .T .F)), ((w5 .F .T .T .B .T), (w5 .B .B .T .T .B)), ((w5 .F .T .T .B .F), (w5 .F .F .T .B .B)), ((w5 .F .T .T .B .F), (w5 .F .B .T .B .T)), ((w5 .F .T .T .B .F), (w5 .B .F .T .T .B)), ((w5 .F .T .T .B .B), (w5 .F .F .T .B .T)),
  ((w5 .F .T .T .B .B), (w5 .F .B .T .B .F)), ((w5 .F .T .T .B .B), (w5 .B .B .T .T .F)), ((w5 .F .T .F .T .T), (w5 .F .F .F .T .F)), ((w5 .F .T .F .T .T), (w5 .F .B .F .T .B)), ((w5 .F .T .F .T .T), (w5 .B .T .F .F .T)), ((w5 .F .T .F .T .T), (w5 .B .B .F .F .B)),
  ((w5 .F .T .F .T .F), (w5 .F .F .F .T .B)), ((w5 .F .T .F .T .F), (w5 .F .B .F .T .T)), ((w5 .F .T .F .T .F), (w5 .B .B .F .F .T)), ((w5 .F .T .F .T .B), (w5 .F .F .F .T .T)), ((w5 .F .T .F .T .B), (w5 .F .B .F .T .F)), ((w5 .F .T .F .T .B), (w5 .B .T .F .F .B)),
  ((w5 .F .T .F .F .T), (w5 .F .F .F .F .F)), ((w5 .F .T .F .F .T), (w5 .F .B .F .F .B)), ((w5 .F .T .F .F .T), (w5 .B .T .F .B .T)), ((w5 .F .T .F .F .T), (w5 .B .F .F .B .F)), ((w5 .F .T .F .F .T), (w5 .B .B .F .B .B)), ((w5 .F .T .F .F .F), (w5 .F .B .F .F .T)),
  ((w5 .F .T .F .F .F), (w5 .B .T .F .B .F)), ((w5 .F .T .F .F .F), (w5 .B .F .F .B .B)), ((w5 .F .T .F .F .F), (w5 .B .B .F .B .T)), ((w5 .F .T .F .F .B), (w5 .F .F .F .F .T)), ((w5 .F .T .F .F .B), (w5 .B .T .F .B .B)), ((w5 .F .T .F .F .B), (w5 .B .F .F .B .T)),
  ((w5 .F .T .F .F .B), (w5 .B .B .F .B .F)), ((w5 .F .T .F .B .T), (w5 .F .B .F .B .B)), ((w5 .F .T .F .B .T), (w5 .B .T .F .T .T)), ((w5 .F .T .F .B .T), (w5 .B .F .F .T .F)), ((w5 .F .T .F .B .T), (w5 .B .B .F .T .B)), ((w5 .F .T .F .B .F), (w5 .F .B .F .B .T)),
  ((w5 .F .T .F .B .F), (w5 .B .T .F .T .F)), ((w5 .F .T .F .B .F), (w5 .B .F .F .T .B)), ((w5 .F .T .F .B .F), (w5 .B .B .F .T .T)), ((w5 .F .T .F .B .B), (w5 .F .B .F .B .F)), ((w5 .F .T .F .B .B), (w5 .B .T .F .T .B)), ((w5 .F .T .F .B .B), (w5 .B .F .F .T .T)),
  ((w5 .F .T .F .B .B), (w5 .B .B .F .T .F)), ((w5 .F .T .B .T .T), (w5 .F .F .B .T .F)), ((w5 .F .T .B .T .T), (w5 .F .B .B .T .B)), ((w5 .F .T .B .T .T), (w5 .B .T .B .F .T)), ((w5 .F .T .B .T .T), (w5 .B .F .B .F .F)), ((w5 .F .T .B .T .F), (w5 .F .F .B .T .B)),
  ((w5 .F .T .B .T .F), (w5 .F .B .B .T .T)), ((w5 .F .T .B .T .F), (w5 .B .T .B .F .F)), ((w5 .F .T .B .T .F), (w5 .B .F .B .F .B)), ((w5 .F .T .B .T .B), (w5 .F .F .B .T .T)), ((w5 .F .T .B .T .B), (w5 .F .B .B .T .F)), ((w5 .F .T .B .T .B), (w5 .B .T .B .F .B)),
  ((w5 .F .T .B .T .B), (w5 .B .F .B .F .T)), ((w5 .F .T .B .F .T), (w5 .F .F .B .F .F)), ((w5 .F .T .B .F .T), (w5 .F .B .B .F .B)), ((w5 .F .T .B .F .T), (w5 .B .T .B .B .T)), ((w5 .F .T .B .F .T), (w5 .B .F .B .B .F)), ((w5 .F .T .B .F .F), (w5 .F .F .B .F .B)),
  ((w5 .F .T .B .F .F), (w5 .F .B .B .F .T)), ((w5 .F .T .B .F .F), (w5 .B .T .B .B .F)), ((w5 .F .T .B .F .F), (w5 .B .F .B .B .B)), ((w5 .F .T .B .F .B), (w5 .F .F .B .F .T)), ((w5 .F .T .B .F .B), (w5 .F .B .B .F .F)), ((w5 .F .T .B .F .B), (w5 .B .T .B .B .B)),
  ((w5 .F .T .B .F .B), (w5 .B .F .B .B .T)), ((w5 .F .T .B .B .T), (w5 .F .F .B .B .F)), ((w5 .F .T .B .B .T), (w5 .F .B .B .B .B)), ((w5 .F .T .B .B .T), (w5 .B .T .B .T .T)), ((w5 .F .T .B .B .T), (w5 .B .F .B .T .F)), ((w5 .F .T .B .B .F), (w5 .F .F .B .B .B)),
  ((w5 .F .T .B .B .F), (w5 .B .T .B .T .F)), ((w5 .F .T .B .B .F), (w5 .B .F .B .T .B)), ((w5 .F .T .B .B .B), (w5 .F .F .B .B .T)), ((w5 .F .T .B .B .B), (w5 .B .T .B .T .B)), ((w5 .F .T .B .B .B), (w5 .B .F .B .T .T)), ((w5 .F .F .T .T .F), (w5 .F .B .T .T .B)),
  ((w5 .F .F .T .T .F), (w5 .B .T .T .F .T)), ((w5 .F .F .T .T .F), (w5 .B .F .T .F .F)), ((w5 .F .F .T .T .F), (w5 .B .B .T .F .B)), ((w5 .F .F .T .T .B), (w5 .B .T .T .F .F)), ((w5 .F .F .T .T .B), (w5 .B .F .T .F .B)), ((w5 .F .F .T .T .B), (w5 .B .B .T .F .T)),
  ((w5 .F .F .T .F .T), (w5 .F .B .T .F .F)), ((w5 .F .F .T .F .T), (w5 .B .T .T .B .B)), ((w5 .F .F .T .F .T), (w5 .B .F .T .B .T)), ((w5 .F .F .T .F .T), (w5 .B .B .T .B .F)), ((w5 .F .F .T .F .F), (w5 .F .B .T .F .B)), ((w5 .F .F .T .F .F), (w5 .B .T .T .B .T)),
  ((w5 .F .F .T .F .F), (w5 .B .F .T .B .F)), ((w5 .F .F .T .F .F), (w5 .B .B .T .B .B)), ((w5 .F .F .T .F .B), (w5 .F .B .T .F .T)), ((w5 .F .F .T .F .B), (w5 .B .T .T .B .F)), ((w5 .F .F .T .F .B), (w5 .B .F .T .B .B)), ((w5 .F .F .T .F .B), (w5 .B .B .T .B .T)),
  ((w5 .F .F .T .B .T), (w5 .F .B .T .B .F)), ((w5 .F .F .T .B .T), (w5 .B .B .T .T .F)), ((w5 .F .F .T .B .F), (w5 .F .B .T .B .B)), ((w5 .F .F .T .B .F), (w5 .B .F .T .T .F)), ((w5 .F .F .T .B .F), (w5 .B .B .T .T .B)), ((w5 .F .F .T .B .B), (w5 .F .B .T .B .T)),
  ((w5 .F .F .T .B .B), (w5 .B .F .T .T .B)), ((w5 .F .F .F .T .T), (w5 .F .B .F .T .F)), ((w5 .F .F .F .T .T), (w5 .B .T .F .F .B)), ((w5 .F .F .F .T .F), (w5 .F .B .F .T .B)), ((w5 .F .F .F .T .F), (w5 .B .T .F .F .T)), ((w5 .F .F .F .T .F), (w5 .B .B .F .F .B)),
  ((w5 .F .F .F .T .B), (w5 .F .B .F .T .T)), ((w5 .F .F .F .T .B), (w5 .B .B .F .F .T)), ((w5 .F .F .F .F .T), (w5 .B .T .F .B .B)), ((w5 .F .F .F .F .T), (w5 .B .F .F .B .T)), ((w5 .F .F .F .F .T), (w5 .B .B .F .B .F)), ((w5 .F .F .F .F .F), (w5 .F .B .F .F .B)),
  ((w5 .F .F .F .F .F), (w5 .B .F .F .B .F)), ((w5 .F .F .F .F .F), (w5 .B .B .F .B .B)), ((w5 .F .F .B .T .T), (w5 .F .B .B .T .F)), ((w5 .F .F .B .T .T), (w5 .B .T .B .F .B)), ((w5 .F .F .B .T .T), (w5 .B .F .B .F .T)), ((w5 .F .F .B .T .F), (w5 .F .B .B .T .B)),
  ((w5 .F .F .B .T .F), (w5 .B .T .B .F .T)), ((w5 .F .F .B .T .F), (w5 .B .F .B .F .F)), ((w5 .F .F .B .T .B), (w5 .F .B .B .T .T)), ((w5 .F .F .B .T .B), (w5 .B .T .B .F .F)), ((w5 .F .F .B .T .B), (w5 .B .F .B .F .B)), ((w5 .F .F .B .F .T), (w5 .F .B .B .F .F)),
  ((w5 .F .F .B .F .T), (w5 .B .T .B .B .B)), ((w5 .F .F .B .F .T), (w5 .B .F .B .B .T)), ((w5 .F .F .B .F .F), (w5 .F .B .B .F .B)), ((w5 .F .F .B .F .F), (w5 .B .T .B .B .T)), ((w5 .F .F .B .F .F), (w5 .B .F .B .B .F)), ((w5 .F .F .B .F .F), (w5 .B .B .B .B .B)),
  ((w5 .F .F .B .F .B), (w5 .F .B .B .F .T)), ((w5 .F .F .B .F .B), (w5 .B .T .B .B .F)), ((w5 .F .F .B .F .B), (w5 .B .F .B .B .B)), ((w5 .F .F .B .B .T), (w5 .B .T .B .T .B)), ((w5 .F .F .B .B .T), (w5 .B .F .B .T .T)), ((w5 .F .F .B .B .F), (w5 .F .B .B .B .B)),
  ((w5 .F .F .B .B .F), (w5 .B .T .B .T .T)), ((w5 .F .F .B .B .F), (w5 .B .F .B .T .F)), ((w5 .F .F .B .B .B), (w5 .B .T .B .T .F)), ((w5 .F .F .B .B .B), (w5 .B .F .B .T .B)), ((w5 .F .B .T .T .F), (w5 .B .T .T .F .B)), ((w5 .F .B .T .T .F), (w5 .B .F .T .F .T)),
  ((w5 .F .B .T .T .F), (w5 .B .B .T .F .F)), ((w5 .F .B .T .T .B), (w5 .B .T .T .F .T)), ((w5 .F .B .T .T .B), (w5 .B .F .T .F .F)), ((w5 .F .B .T .T .B), (w5 .B .B .T .F .B)), ((w5 .F .B .T .F .T), (w5 .B .T .T .B .F)), ((w5 .F .B .T .F .T), (w5 .B .F .T .B .B)),
  ((w5 .F .B .T .F .T), (w5 .B .B .T .B .T)), ((w5 .F .B .T .F .F), (w5 .B .T .T .B .B)), ((w5 .F .B .T .F .F), (w5 .B .F .T .B .T)), ((w5 .F .B .T .F .F), (w5 .B .B .T .B .F)), ((w5 .F .B .T .F .B), (w5 .B .T .T .B .T)), ((w5 .F .B .T .F .B), (w5 .B .B .T .B .B)),
  ((w5 .F .B .T .B .T), (w5 .B .F .T .T .B)), ((w5 .F .B .T .B .F), (w5 .B .B .T .T .F)), ((w5 .F .B .T .B .B), (w5 .B .F .T .T .F)), ((w5 .F .B .T .B .B), (w5 .B .B .T .T .B)), ((w5 .F .B .F .T .T), (w5 .B .B .F .F .T)), ((w5 .F .B .F .T .F), (w5 .B .T .F .F .B)),
  ((w5 .F .B .F .T .B), (w5 .B .T .F .F .T)), ((w5 .F .B .F .T .B), (w5 .B .B .F .F .B)), ((w5 .F .B .F .F .T), (w5 .B .T .F .B .F)), ((w5 .F .B .F .F .T), (w5 .B .F .F .B .B)), ((w5 .F .B .F .F .T), (w5 .B .B .F .B .T)), ((w5 .F .B .F .F .B), (w5 .B .T .F .B .T)),
  ((w5 .F .B .F .F .B), (w5 .B .F .F .B .F)), ((w5 .F .B .F .F .B), (w5 .B .B .F .B .B)), ((w5 .F .B .F .B .T), (w5 .B .T .F .T .F)), ((w5 .F .B .F .B .T), (w5 .B .F .F .T .B)), ((w5 .F .B .F .B .T), (w5 .B .B .F .T .T)), ((w5 .F .B .F .B .F), (w5 .B .T .F .T .B)),
  ((w5 .F .B .F .B .F), (w5 .B .F .F .T .T)), ((w5 .F .B .F .B .F), (w5 .B .B .F .T .F)), ((w5 .F .B .F .B .B), (w5 .B .T .F .T .T)), ((w5 .F .B .F .B .B), (w5 .B .F .F .T .F)), ((w5 .F .B .F .B .B), (w5 .B .B .F .T .B)), ((w5 .F .B .B .T .T), (w5 .B .T .B .F .F)),
  ((w5 .F .B .B .T .T), (w5 .B .F .B .F .B)), ((w5 .F .B .B .T .F), (w5 .B .T .B .F .B)), ((w5 .F .B .B .T .F), (w5 .B .F .B .F .T)), ((w5 .F .B .B .T .B), (w5 .B .T .B .F .T)), ((w5 .F .B .B .T .B), (w5 .B .F .B .F .F)), ((w5 .F .B .B .F .T), (w5 .B .T .B .B .F)),
  ((w5 .F .B .B .F .T), (w5 .B .F .B .B .B)), ((w5 .F .B .B .F .F), (w5 .B .T .B .B .B)), ((w5 .F .B .B .F .F), (w5 .B .F .B .B .T)), ((w5 .F .B .B .F .B), (w5 .B .T .B .B .T)), ((w5 .F .B .B .F .B), (w5 .B .F .B .B .F)), ((w5 .F .B .B .F .B), (w5 .B .B .B .B .B)),
  ((w5 .F .B .B .B .B), (w5 .B .T .B .T .T)), ((w5 .F .B .B .B .B), (w5 .B .F .B .T .F)), ((w5 .B .T .T .F .T), (w5 .B .F .T .F .F)), ((w5 .B .T .T .F .T), (w5 .B .B .T .F .B)), ((w5 .B .T .T .F .F), (w5 .B .F .T .F .B)), ((w5 .B .T .T .F .F), (w5 .B .B .T .F .T)),
  ((w5 .B .T .T .F .B), (w5 .B .F .T .F .T)), ((w5 .B .T .T .F .B), (w5 .B .B .T .F .F)), ((w5 .B .T .T .B .T), (w5 .B .F .T .B .F)), ((w5 .B .T .T .B .T), (w5 .B .B .T .B .B)), ((w5 .B .T .T .B .F), (w5 .B .F .T .B .B)), ((w5 .B .T .T .B .F), (w5 .B .B .T .B .T)),
  ((w5 .B .T .T .B .B), (w5 .B .F .T .B .T)), ((w5 .B .T .T .B .B), (w5 .B .B .T .B .F)), ((w5 .B .T .F .T .T), (w5 .B .F .F .T .F)), ((w5 .B .T .F .T .T), (w5 .B .B .F .T .B)), ((w5 .B .T .F .T .F), (w5 .B .F .F .T .B)), ((w5 .B .T .F .T .F), (w5 .B .B .F .T .T)),
  ((w5 .B .T .F .T .B), (w5 .B .F .F .T .T)), ((w5 .B .T .F .T .B), (w5 .B .B .F .T .F)), ((w5 .B .T .F .F .T), (w5 .B .B .F .F .B)), ((w5 .B .T .F .B .T), (w5 .B .F .F .B .F)), ((w5 .B .T .F .B .T), (w5 .B .B .F .B .B)), ((w5 .B .T .F .B .F), (w5 .B .F .F .B .B)),
  ((w5 .B .T .F .B .F), (w5 .B .B .F .B .T)), ((w5 .B .T .F .B .B), (w5 .B .F .F .B .T)), ((w5 .B .T .F .B .B), (w5 .B .B .F .B .F)), ((w5 .B .T .B .T .T), (w5 .B .F .B .T .F)), ((w5 .B .T .B .T .F), (w5 .B .F .B .T .B)), ((w5 .B .T .B .T .B), (w5 .B .F .B .T .T)),
  ((w5 .B .T .B .F .T), (w5 .B .F .B .F .F)), ((w5 .B .T .B .F .F), (w5 .B .F .B .F .B)), ((w5 .B .T .B .F .B), (w5 .B .F .B .F .T)), ((w5 .B .T .B .B .T), (w5 .B .F .B .B .F)), ((w5 .B .T .B .B .T), (w5 .B .B .B .B .B)), ((w5 .B .T .B .B .F), (w5 .B .F .B .B .B)),
  ((w5 .B .T .B .B .B), (w5 .B .F .B .B .T)), ((w5 .B .F .T .T .F), (w5 .B .B .T .T .B)), ((w5 .B .F .T .F .T), (w5 .B .B .T .F .F)), ((w5 .B .F .T .F .F), (w5 .B .B .T .F .B)), ((w5 .B .F .T .F .B), (w5 .B .B .T .F .T)), ((w5 .B .F .T .B .T), (w5 .B .B .T .B .F)),
  ((w5 .B .F .T .B .F), (w5 .B .B .T .B .B)), ((w5 .B .F .T .B .B), (w5 .B .B .T .B .T)), ((w5 .B .F .F .T .T), (w5 .B .B .F .T .F)), ((w5 .B .F .F .T .F), (w5 .B .B .F .T .B)), ((w5 .B .F .F .T .B), (w5 .B .B .F .T .T)), ((w5 .B .F .F .B .T), (w5 .B .B .F .B .F)),
  ((w5 .B .F .F .B .F), (w5 .B .B .F .B .B)), ((w5 .B .F .F .B .B), (w5 .B .B .F .B .T)), ((w5 .B .F .B .B .F), (w5 .B .B .B .B .B))
  ]
/-! ## The congruences of the layers (Metatheorem D.4(1), (2), and Table 5) -/

/-- (P18): `x²x³y³ w` and `x³y³x² w`, that is `x² R w` and `R x² w` with `R = x³y³` -/
def p18l (x y : L3) : List (L3 × L3) := [(x, x), (x, x), (x, y), (y, y)]
def p18r (x y : L3) : List (L3 × L3) := [(x, x), (x, y), (y, y), (x, x)]

/-- (P18) as a family: at every relabelling `x y` and every word `w` -/
def P18 (s t : Tm) : Prop := ∃ (x y : L3) (w : Tm), s = pre (p18l x y) w ∧ t = pre (p18r x y) w

/-- (P54), the hexagon: `x²y²z² w` and `x⁶ w` -/
def p54l (x y z : L3) : List (L3 × L3) := [(x, x), (y, y), (z, z)]
def p54r (x : L3) : List (L3 × L3) := [(x, x), (x, x), (x, x)]

/-- (P54) as a family: at every relabelling `x y z` of the three letters and every word `w` -/
def P54 (s t : Tm) : Prop :=
  ∃ (x y z : L3) (w : Tm), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s = pre (p54l x y z) w ∧ t = pre (p54r x) w

/-- (G*): `x²y² w` and `y²x² w` -/
def gsl (x y : L3) : List (L3 × L3) := [(x, x), (y, y)]
def gsr (x y : L3) : List (L3 × L3) := [(y, y), (x, x)]

/-- (G*) as a family: at every relabelling `x y` and every word `w` -/
def Gstar (s t : Tm) : Prop := ∃ (x y : L3) (w : Tm), s = pre (gsl x y) w ∧ t = pre (gsr x y) w

/-- (P162): `R x² R x⁴ w` and `x² R x⁴ R w`, with `R = x³y³` -/
def p162l (x y : L3) : List (L3 × L3) := [(x, x), (x, y), (y, y), (x, x), (x, x), (x, y), (y, y), (x, x), (x, x)]
def p162r (x y : L3) : List (L3 × L3) := [(x, x), (x, x), (x, y), (y, y), (x, x), (x, x), (x, x), (x, y), (y, y)]

/-- (P162) as a family: at every relabelling `x y` and every word `w` -/
def P162 (s t : Tm) : Prop := ∃ (x y : L3) (w : Tm), s = pre (p162l x y) w ∧ t = pre (p162r x y) w

/-! ## No cancellation from identities, and every power alone (Metatheorems B.6 and B.9(1)) -/

/-- the form of the prelude: reflexivity, the Euclidean rule with the common word on the left, and compatibility with
the act in its three places -/
structure Form {Word : Type} (tri : Word → Word → Word → Word) (K : Word → Word → Prop) : Prop where
  refl : ∀ w : Word, K w w
  eucl : ∀ s a c : Word, K s a → K s c → K a c
  compat : ∀ u u' c c' v v' : Word, K u u' → K c c' → K v v' → K (tri u c v) (tri u' c' v')

/-- the rule from `a ~ b` to `c ~ d` holds in every model of the form and of the identities `I`: at every sort of words,
act, letters and relation that hold them, and at every reading of the word variables -/
def Gives (I : Tm → Tm → Prop) (a b c d : Tm) : Prop :=
  ∀ (Word : Type) (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop),
    Form tri K → Holds tri F B T K I → ∀ ρ : Nat → Word,
      K (a.ev tri F B T ρ) (b.ev tri F B T ρ) → K (c.ev tri F B T ρ) (d.ev tri F B T ρ)

set_option genInjectivity false in
/-- a word that is not a word variable: a letter or an act -/
inductive Tm.Compound : Tm → Prop where
  | F : Tm.Compound .F
  | B : Tm.Compound .B
  | T : Tm.Compound .T
  | tri (p q r : Tm) : Tm.Compound (.tri p q r)

/-- the lap `L = x⁶` before a word -/
def lap (w : Tm) : Tm := pre [(.T, .T), (.T, .T), (.T, .T)] w

/-- the letter that the exchange keeping `a` puts in place of `b`: the third letter when `b` is not `a` -/
def L3.tau : L3 → L3 → L3
  | .F, .F => .F
  | .F, .B => .T
  | .F, .T => .B
  | .B, .F => .T
  | .B, .B => .B
  | .B, .T => .F
  | .T, .F => .B
  | .T, .B => .F
  | .T, .T => .T

set_option genInjectivity false in
/-- the relations on strings: a cube clause `b aaa = aaa c`, a twin clause `a bbb = ccc a` and a cube past a cube
`aaa bbb = ccc aaa`, `c = τ_a(b)`, at every letter `a` and every other letter `b` -/
inductive SRel : List L3 → List L3 → Prop where
  | cube (a b : L3) : (a = b → False) → SRel [b, a, a, a] [a, a, a, L3.tau a b]
  | twin (a b : L3) : (a = b → False) → SRel [a, b, b, b] [L3.tau a b, L3.tau a b, L3.tau a b, a]
  | cubes (a b : L3) : (a = b → False) →
      SRel [a, a, a, b, b, b] [L3.tau a b, L3.tau a b, L3.tau a b, a, a, a]

set_option genInjectivity false in
/-- equality in the monoid that the relations present: the congruence on strings that they generate -/
inductive SEq : List L3 → List L3 → Prop where
  | refl (w : List L3) : SEq w w
  | eucl (s p c : List L3) : SEq s p → SEq s c → SEq p c
  | compat (s s' t t' : List L3) : SEq s s' → SEq t t' → SEq (s ++ t) (s' ++ t')
  | rel (s t : List L3) : SRel s t → SEq s t

set_option genInjectivity false in
/-- a string of the one letter `a` -/
inductive Pure (a : L3) : List L3 → Prop where
  | nil : Pure a []
  | cons (w : List L3) : Pure a w → Pure a (a :: w)

/-! ## The crossing map on the monoids (Metatheorem B.4, Remark B.5) -/

section Quandle

variable {X : Type}

/-- the crossing map: each letter twisted by the letters before it -/
def chi (τ : X → X → X) : List X → List X
  | [] => []
  | a :: w => a :: (chi τ w).map (τ a)

set_option genInjectivity false in
/-- the relations of `M_k(X)`, `k = 2j + 1`: `b aᵏ = aᵏ τ_a(b)` and `a²ᵏ = b²ᵏ` -/
inductive MRel (τ : X → X → X) (j : Nat) : List X → List X → Prop where
  | cube (a b : X) : MRel τ j (b :: List.replicate (2 * j + 1) a) (List.replicate (2 * j + 1) a ++ [τ a b])
  | sixth (a b : X) : MRel τ j (List.replicate (2 * (2 * j + 1)) a) (List.replicate (2 * (2 * j + 1)) b)

set_option genInjectivity false in
/-- the relations of the twin monoid `Tw_k(X)`, `k = 2j + 1`: `a bᵏ = τ_a(b)ᵏ a` and `a²ᵏ = b²ᵏ` -/
inductive TRel (τ : X → X → X) (j : Nat) : List X → List X → Prop where
  | twin (a b : X) : TRel τ j (a :: List.replicate (2 * j + 1) b) (List.replicate (2 * j + 1) (τ a b) ++ [a])
  | sixth (a b : X) : TRel τ j (List.replicate (2 * (2 * j + 1)) a) (List.replicate (2 * (2 * j + 1)) b)

set_option genInjectivity false in
/-- equality in the monoid of the relations `R`: the congruence on strings that they generate -/
inductive Cong (R : List X → List X → Prop) : List X → List X → Prop where
  | refl (w : List X) : Cong R w w
  | eucl (s p c : List X) : Cong R s p → Cong R s c → Cong R p c
  | compat (s s' t t' : List X) : Cong R s s' → Cong R t t' → Cong R (s ++ t) (s' ++ t')
  | rel (s t : List X) : R s t → Cong R s t

end Quandle

/-- the relations of `Q₆ = M_3` of the three letters -/
abbrev QRel : List L3 → List L3 → Prop := MRel L3.tau 1

/-- the relations of the twin monoid `Tw` of the three letters -/
abbrev WRel : List L3 → List L3 → Prop := TRel L3.tau 1

/-- a map of strings onto `Tw` from `Q₆`: it keeps equality, carries products to products, and every string is equal
in `Tw` to an image -/
structure QHom (f : List L3 → List L3) : Prop where
  keep : ∀ u w, Cong QRel u w → Cong WRel (f u) (f w)
  mul : ∀ u v, Cong WRel (f (u ++ v)) (f u ++ f v)
  onto : ∀ w, ∃ u, Cong WRel (f u) w

/-- the same with products carried to products in the reversed order -/
structure QAnti (f : List L3 → List L3) : Prop where
  keep : ∀ u w, Cong QRel u w → Cong WRel (f u) (f w)
  mul : ∀ u v, Cong WRel (f (u ++ v)) (f v ++ f u)
  onto : ∀ w, ∃ u, Cong WRel (f u) w

/-! ## The cube law read back into the law of `B₃*` through 27 states (Metatheorem C.5) -/

-- Lean shares one helper of a `match` between two definitions of one file whose matches are the same; the
-- library has `L3.tau` and `dPair2` in two files, each with a helper of its own, and this option, which skips only
-- the compiled code of the helper, keeps the two apart here as well.
set_option bootstrap.genMatcherCode false in
/-- the three pairs of letters tied to `d = yx` in the monoid `M`, which is `B₃*`: `yx`, `xz`, `zy` -/
def dPair2 : L3 → L3 → Bool
  | .F, .F => false | .F, .B => false | .F, .T => true
  | .B, .F => true | .B, .B => false | .B, .T => false
  | .T, .F => false | .T, .B => true | .T, .T => false

/-- the three strings of `M` tied to `d = yx`: `yx`, `xz`, `zy` -/
def DPair : List L3 → Bool
  | [] => false
  | [_] => false
  | [a, b] => dPair2 a b
  | _ :: _ :: _ :: _ => false

set_option genInjectivity false in
/-- the relations of `M = B₃*`: any two of `yx`, `xz`, `zy` -/
inductive MR : List L3 → List L3 → Prop where
  | tie (u v : List L3) : DPair u = true → DPair v = true → MR u v

/-- equality in `M = B₃*` -/
abbrev MEq : List L3 → List L3 → Prop := Cong MR

/-- the lap of `M`, `d d d` with `d = yx` -/
def lapM : List L3 := [.F, .T, .F, .T, .F, .T]

/-- the next state: at the state `s` and the letter `a` -/
def nxt : Nat → L3 → Nat
  | 0, .T => 1 | 0, .F => 3 | 0, .B => 5 | 1, .T => 2 | 1, .F => 17 | 1, .B => 9
  | 2, .T => 18 | 2, .F => 26 | 2, .B => 0 | 3, .T => 12 | 3, .F => 4 | 3, .B => 22
  | 4, .T => 0 | 4, .F => 13 | 4, .B => 10 | 5, .T => 15 | 5, .F => 20 | 5, .B => 6
  | 6, .T => 7 | 6, .F => 0 | 6, .B => 21 | 7, .T => 8 | 7, .F => 8 | 7, .B => 8
  | 8, .T => 9 | 8, .F => 15 | 8, .B => 4 | 9, .T => 10 | 9, .F => 11 | 9, .B => 18
  | 10, .T => 16 | 10, .F => 16 | 10, .B => 16 | 11, .T => 3 | 11, .F => 5 | 11, .B => 1
  | 12, .T => 13 | 12, .F => 7 | 12, .B => 11 | 13, .T => 14 | 13, .F => 23 | 13, .B => 19
  | 14, .T => 4 | 14, .F => 6 | 14, .B => 2 | 15, .T => 21 | 15, .F => 10 | 15, .B => 24
  | 16, .T => 22 | 16, .F => 2 | 16, .B => 20 | 17, .T => 24 | 17, .F => 18 | 17, .B => 7
  | 18, .T => 23 | 18, .F => 19 | 18, .B => 14 | 19, .T => 20 | 19, .F => 9 | 19, .B => 12
  | 20, .T => 11 | 20, .F => 21 | 20, .B => 26 | 21, .T => 19 | 21, .F => 14 | 21, .B => 23
  | 22, .T => 26 | 22, .F => 24 | 22, .B => 13 | 23, .T => 17 | 23, .F => 22 | 23, .B => 15
  | 24, .T => 5 | 24, .F => 1 | 24, .B => 3 | 25, .T => 6 | 25, .F => 12 | 25, .B => 17
  | 26, .T => 25 | 26, .F => 25 | 26, .B => 25 | _, _ => 0

/-- the output: at the state `s` and the letter `a`, a string of `M` -/
def lab : Nat → L3 → List L3
  | 0, .T => [.T] | 0, .F => [.B] | 0, .B => [.B] | 1, .T => [.B]
  | 1, .F => [.B] | 1, .B => [.T] | 2, .T => [.F, .T, .F] | 2, .F => [.T]
  | 2, .B => [.F, .T, .F, .T, .T] | 3, .T => [.B] | 3, .F => [.F] | 3, .B => [.F]
  | 4, .T => [.F, .T, .F, .T, .F] | 4, .F => [.F, .T, .T] | 4, .B => [.F, .T, .T] | 5, .T => [.T]
  | 5, .F => [.F] | 5, .B => [.T] | 6, .T => [.B] | 6, .F => [.F, .T, .F, .T, .F]
  | 6, .B => [.B] | 7, .T => [.F, .T, .B] | 7, .F => [.F, .T, .B] | 7, .B => [.F, .T, .B]
  | 8, .T => [.F, .T, .T] | 8, .F => [.F, .B, .T] | 8, .B => [.F, .T, .B] | 9, .T => [.B, .T, .T]
  | 9, .F => [.B, .T, .T] | 9, .B => [.B, .T, .F] | 10, .T => [.F, .T, .T] | 10, .F => [.F, .T, .T]
  | 10, .B => [.F, .T, .T] | 11, .T => [.F, .T, .B] | 11, .F => [.F, .T, .B] | 11, .B => [.F, .T, .T]
  | 12, .T => [.F, .B, .T] | 12, .F => [.F] | 12, .B => [.F, .T, .B] | 13, .T => [.B]
  | 13, .F => [.B] | 13, .B => [.B] | 14, .T => [.F, .T, .T] | 14, .F => [.F, .T, .T]
  | 14, .B => [.F, .T, .B] | 15, .T => [.B] | 15, .F => [.B, .B, .T] | 15, .B => [.B, .B, .B]
  | 16, .T => [.B] | 16, .F => [.B] | 16, .B => [.B] | 17, .T => [.T, .F, .B]
  | 17, .F => [.F, .T, .F] | 17, .B => [.T] | 18, .T => [.T] | 18, .F => [.T]
  | 18, .B => [.T] | 19, .T => [.F, .T, .B] | 19, .F => [.B, .T, .T] | 19, .B => [.F, .T, .B]
  | 20, .T => [.F, .T, .B] | 20, .F => [.T] | 20, .B => [.T] | 21, .T => [.F, .T, .T]
  | 21, .F => [.F, .T, .T] | 21, .B => [.F, .T, .T] | 22, .T => [.T] | 22, .F => [.F, .F, .B]
  | 22, .B => [.F, .T, .T] | 23, .T => [.F, .T, .F] | 23, .F => [.F, .T, .B] | 23, .B => [.B, .B, .T]
  | 24, .T => [.F, .F, .B] | 24, .F => [.F, .T, .B] | 24, .B => [.F, .F, .B] | 25, .T => [.B, .T, .T]
  | 25, .F => [.F, .T, .T] | 25, .B => [.B, .T, .F] | 26, .T => [.B, .T, .T] | 26, .F => [.B, .T, .T]
  | 26, .B => [.B, .T, .T] | _, _ => []

/-- a string read from the state `s`: the state it ends at and the outputs written -/
def read : Nat → List L3 → Nat × List L3
  | s, [] => (s, [])
  | s, a :: u => ((read (nxt s a) u).1, lab s a ++ (read (nxt s a) u).2)

set_option genInjectivity false in
/-- the rules of the cube law with no premise: the cube clauses `b aaa ~ aaa c`, `c` the third letter, and the ties
of sixth powers `a⁶ ~ b⁶` -/
inductive CRule : List L3 → List L3 → Prop where
  | cube (a b : L3) : a ≠ b → CRule [b, a, a, a] [a, a, a, L3.tau a b]
  | sixth (a b : L3) : CRule [a, a, a, a, a, a] [b, b, b, b, b, b]

/-- the merge's third letter: `x ↦ z ↦ y ↦ x` -/
def rho : L3 → L3
  | .T => .B
  | .B => .F
  | .F => .T

end Tristar3.Meta

namespace TernaryKernel

open Tristar3.Meta

/-! ## Every order, and the cancellation of copies (Metatheorems 6.4(2) and 6.3(3), at `n = 5` and `n = 7`) -/

/-- **The closing at 5 gives no closing at 1** (Metatheorem 6.4(2), `n = 5`). The twelve laws with the closing
`(xyz)^10 w ~ L⁵ w` at every word `w` give `(xyz)² w ~ L w` at no word `w`. -/
theorem closing_five (w : Tm) : Implies12 (Clos 5) (pre (xyzp 1) w) (pre (lp 1) w) → False := sorry

/-- **Five copies need not cancel** (Metatheorem 6.3(3), `p = 5`). The twelve laws with `((xyz)³)⁵ ~ (L xyz)⁵` do not
give `(xyz)³ ~ L xyz`. -/
theorem copies_five :
    Implies12 (Pair (wstr (xyzs 15)) (wstr (lxyzs 5))) (wstr (xyzs 3)) (wstr (lxyzs 1)) → False := sorry

/-- **The closing at 7 gives no closing at 1** (Metatheorem 6.4(2), `n = 7`). The twelve laws with the closing
`(xyz)^14 w ~ L⁷ w` at every word `w` give `(xyz)² w ~ L w` at no word `w`. -/
theorem closing_seven (w : Tm) : Implies12 (Clos 7) (pre (xyzp 1) w) (pre (lp 1) w) → False := sorry

/-- **Seven copies need not cancel** (Metatheorem 6.3(3), `p = 7`). The twelve laws with `((xyz)³)⁷ ~ (L xyz)⁷` do not
give `(xyz)³ ~ L xyz`. -/
theorem copies_seven :
    Implies12 (Pair (wstr (xyzs 21)) (wstr (lxyzs 7))) (wstr (xyzs 3)) (wstr (lxyzs 1)) → False := sorry

/-! ## The prelude at a premise of length five (Metatheorem 6.8(2)) -/

/-- The list `thetaRest` has 687 members, the number of the pairs of length five that lengths and vectors identify and `Θ`
keeps apart (Metatheorem 6.8(2)). That it holds all of them is computed in `tests/finality.py`, not stated here. -/
theorem theta_rest_count : thetaRest.length = 687 := sorry

/-- **The nine give none of the 687** (Metatheorem 6.8(2)). The twelve laws with the nine pairs of length five that `Θ`
identifies, each at every reading, give none of the other 687 pairs. -/
theorem theta_rest : ∀ q, q ∈ thetaRest → Implies12 Nine q.1 q.2 → False := sorry

/-! ## The congruences of the layers: which does not give which, over the twelve laws

(P162) and (G*) do not give each other (Metatheorem D.4(2)); the other four theorems follow from Metatheorem D.4(1) and
Table 5.

Each premise is the whole family, at every relabelling of the letters and every word; each conclusion is at any
relabelling `x' y'` (`x' y' z'`) of distinct letters and any word `w`. -/

/-- (P162) does not give (G*). -/
theorem p162_not_gstar (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 P162 (pre (gsl x' y') w) (pre (gsr x' y') w) → False := sorry

/-- (G*) does not give (P162). -/
theorem gstar_not_p162 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 Gstar (pre (p162l x' y') w) (pre (p162r x' y') w) → False := sorry

/-- (P162) does not give (P54). -/
theorem p162_not_p54 (x' y' z' : L3) (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z') (w : Tm) :
    Implies12 P162 (pre (p54l x' y' z') w) (pre (p54r x') w) → False := sorry

/-- (P162) does not give (P18). -/
theorem p162_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 P162 (pre (p18l x' y') w) (pre (p18r x' y') w) → False := sorry

/-- (P54) does not give (P18). -/
theorem p54_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 P54 (pre (p18l x' y') w) (pre (p18r x' y') w) → False := sorry

/-- (G*) does not give (P18). -/
theorem gstar_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 Gstar (pre (p18l x' y') w) (pre (p18r x' y') w) → False := sorry

/-! ## The crossing map (Metatheorem B.4(1), (2); over any involutory quandle, Remark B.5) -/

/-- **The crossing map is an involution** (Metatheorem B.4(1), Remark B.5), over any involutory quandle. -/
theorem crossing_involution {X : Type} (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) : ∀ w : List X, chi τ (chi τ w) = w := sorry

/-- The crossing map keeps the length (Metatheorem B.4(1)). -/
theorem crossing_length {X : Type} (τ : X → X → X) : ∀ w : List X, (chi τ w).length = w.length := sorry

/-- **The crossing map carries `M_k(X)` onto `Tw_k(X)`** (Metatheorem B.4(1), Remark B.5). Over any involutory quandle
and at `k = 2j + 1`, two strings are equal in `M_k(X)` exactly when their crossings are equal in `Tw_k(X)`. -/
theorem crossing_carries {X : Type} (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (u w : List X) :
    Cong (MRel τ j) u w ↔ Cong (TRel τ j) (chi τ u) (chi τ w) := sorry

/-- **And back** (Metatheorem B.4(1), Remark B.5): two strings are equal in `Tw_k(X)` exactly when their crossings are
equal in `M_k(X)`. -/
theorem crossing_carries_back {X : Type} (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (u w : List X) :
    Cong (TRel τ j) u w ↔ Cong (MRel τ j) (chi τ u) (chi τ w) := sorry

/-- **The crossing map is not a map of monoids** (Metatheorem B.4(1)): `χ(xy) = xz` and `χ(x) χ(y) = xy` are apart in
`Tw`. -/
theorem crossing_not_hom :
    Cong WRel (chi L3.tau ([.T] ++ [.F])) (chi L3.tau [.T] ++ chi L3.tau [.F]) → False := sorry

/-- **`Q6` and `Tw` are not isomorphic** (Metatheorem B.4(2)): no map of monoids from `Q6` onto `Tw`. -/
theorem no_hom (f : List L3 → List L3) (h : QHom f) : False := sorry

/-- **`Q6` and `Tw` are not anti-isomorphic** (Metatheorem B.4(2)): no anti-map of monoids from `Q6` onto `Tw`. -/
theorem no_anti (f : List L3 → List L3) (h : QAnti f) : False := sorry

/-! ## No cancellation from identities, and every power alone (Metatheorems B.6 and B.9(1)) -/

/-- **No cancellation from identities** (Metatheorem B.6). With the form of the prelude and identities none of whose
sides is a word variable, no rule from `a ~ b`, two words that are not word variables, to `v 0 ~ v 1` holds in every
model. -/
theorem no_cancel (I : Tm → Tm → Prop) (hs : ∀ s t : Tm, I s t → s.Compound)
    (ht : ∀ s t : Tm, I s t → t.Compound) (a b : Tm) (ha : a.Compound) (hb : b.Compound) :
    Gives I a b (.v 0) (.v 1) → False := sorry

/-- **The lap need not cancel** (Metatheorem B.6): the rule `L g ~ L h ⇒ g ~ h` does not hold in every model of the form
and of such identities. -/
theorem no_cancel_lap (I : Tm → Tm → Prop) (hs : ∀ s t : Tm, I s t → s.Compound)
    (ht : ∀ s t : Tm, I s t → t.Compound) : Gives I (lap (.v 0)) (lap (.v 1)) (.v 0) (.v 1) → False := sorry

/-- **Every power alone** (Metatheorem B.9(1)). Over the cube clauses, the twin clauses and a cube past a cube, with no
cancellation and no sixth-power relation, a string of one letter is equal to itself alone. -/
theorem power_alone : ∀ {u w : List L3}, SEq u w → ∀ a : L3, (Pure a u → u = w) ∧ (Pure a w → u = w) := sorry

/-! ## The cube law read through 27 states (Metatheorem C.5(2), (3), and the identity in the proof of (4)) -/

/-- **Each rule of the cube law is read to one state, with equal outputs** (Metatheorem C.5(2)). Each cube clause and
each tie of sixth powers, read from each of the 27 states, ends at one state on both sides, with outputs equal in
`B₃*`. -/
theorem sheets_rules (s : Nat) (hs : s < 27) {l r : List L3} (h : CRule l r) :
    (read s l).1 = (read s r).1 ∧ MEq (read s l).2 (read s r).2 := sorry

/-- **The merge returns** (Metatheorem C.5(3)): `μ(a) = a a ρ(a)`, read from the state `0`, returns to `0` and reads
`a δ³`. -/
theorem merge_read (a : L3) : (read 0 [a, a, rho a]).1 = 0 ∧ MEq (read 0 [a, a, rho a]).2 (a :: lapM) := sorry

/-- `zzyyxx`, `xxzzyy` and `yyxxzz` are `δ³` in `B₃*`, the identity that the proof of Metatheorem C.5(4) uses. -/
theorem doubled_lap :
    MEq [.B, .B, .F, .F, .T, .T] lapM ∧ MEq [.T, .T, .B, .B, .F, .F] lapM ∧ MEq [.F, .F, .T, .T, .B, .B] lapM := sorry

end TernaryKernel
