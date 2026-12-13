module

/-!
# The odd part of the dual braid monoid of three strands, presented by one ternary act

Let `M = ⟨x, y, z | yx = xz = zy⟩⁺` be the dual braid monoid of three strands of Birman, Ko and Lee, with Garside
element `δ = yx`, and let `D` be its anti-involution that exchanges `x` and `z`, keeps `y` and reverses products.

The words are the closed terms of three letters `A`, `B`, `C` and one ternary act `[u c w]`. Read with `A`, `C`, `B` as
`x`, `y`, `z`, a word's string is its letters in order; `D` acts on words as the duality `dualW` (`A ↔ B`, `C` kept,
every act read backwards). The kernel's tie `KTie` is the least relation on words that is reflexive, Euclidean, a
congruence of the act, closed under `D`, and holds

* the relations of `M` in front of every word: `[C A w] ~ [A B w] ~ [B C w]`, that is `[y x w] ~ [x z w] ~ [z y w]`;
* the nesting `[[a b c] d e] ~ [a [b c d] e]`, whose image under `D` is the other nesting
  `[a [b c d] e] ~ [a b [c d e]]`: together, ternary associativity.

The three theorems below say that its classes are exactly the elements of odd length of `M`:

* `kernel`: two words are tied exactly when their strings are equal in `M`;
* `odd`: the string of every word has odd length;
* `onto`: every string of odd length is the string of a word.

So the classes of the tie, with the act `[u c w] ↦ ucw`, are the ternary semigroup of the elements of odd length of
`M`. The theory is positive: it has no identity element, no inverse and no negation.

The words are written in Church form (`Word`), so no inductive type and no recursor is needed to state or derive the
tie; the monoid `M` is read in a model built with lists (`MEq`: strings of generators up to the moves of the
presentation).
-/

@[expose] public section

namespace Tristar3

/-- A word: a closed term of the three letters and the ternary act, in Church form. -/
def Word : Type 1 := ∀ (X : Type), X → X → X → (X → X → X → X) → X

/-- The letter `A`, read as the generator `x`. -/
noncomputable def Word.A : Word := fun _ a _ _ _ => a

/-- The letter `B`, read as the generator `z`. -/
noncomputable def Word.B : Word := fun _ _ b _ _ => b

/-- The letter `C`, read as the generator `y`. -/
noncomputable def Word.C : Word := fun _ _ _ c _ => c

/-- The ternary act `[u c v]`. -/
noncomputable def Word.tri (u c v : Word) : Word := fun X p q r t => t (u X p q r t) (c X p q r t) (v X p q r t)

/-- `l` is one of the three letters `x`, `y`, `z`. -/
def Leg (x y z l : Word) : Prop := ∀ (Q : Word → Prop), Q x → Q y → Q z → Q l

/-- `w` is written from the letters `x`, `y`, `z` by the act: the least predicate holding the letters and closed under
the act. -/
def Spelled (x y z w : Word) : Prop :=
  ∀ (Q : Word → Prop), (∀ (l : Word), Leg x y z l → Q l) →
    (∀ (u c v : Word), Q u → Q c → Q v → Q (Word.tri u c v)) → Q w

/-- The tie of the TriStar at three words `x`, `y`, `z` (the dual legs `x`, `z` and the self-dual leg `y`): the least
relation on words that is reflexive, Euclidean, a congruence of the act, holds ternary associativity (both nestings),
and holds the relations `yx ~ xz ~ zy` of `M` in front of every word and behind every word. -/
def TTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    (∀ (w : Word), R (Word.tri y x w) (Word.tri x z w)) →
    (∀ (w : Word), R (Word.tri x z w) (Word.tri z y w)) →
    (∀ (w : Word), R (Word.tri w y x) (Word.tri w x z)) →
    (∀ (w : Word), R (Word.tri w x z) (Word.tri w z y)) →
    R u v

/-- The braid relation of the dual pair, `xzx ~ zxz`, at every three words. -/
theorem meet_xz {x y z : Word} :
    TTie x y z (Word.tri x z x)
      (Word.tri z x z) :=
  sorry

/-- The braid relation `xyx ~ yxy`, at every three words. -/
theorem meet_xy {x y z : Word} :
    TTie x y z (Word.tri x y x)
      (Word.tri y x y) :=
  sorry

/-- The braid relation `yzy ~ zyz`, at every three words. -/
theorem meet_yz {x y z : Word} :
    TTie x y z (Word.tri y z y)
      (Word.tri z y z) :=
  sorry

/-- The Garside automorphism on `x`: `δ x ~ z δ` (`yx.x ~ z.zy`), in every context. -/
theorem turn_x {x y z : Word} (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri x P W))
      (Word.tri z z (Word.tri y P W)) :=
  sorry

/-- The Garside automorphism on `y`: `δ y ~ x δ` (`yx.y ~ x.zy`), in every context. -/
theorem turn_y {x y z : Word} (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y P W))
      (Word.tri x z (Word.tri y P W)) :=
  sorry

/-- The Garside automorphism on `z`: `δ z ~ y δ` (`yx.z ~ y.zy`), in every context. -/
theorem turn_z {x y z : Word} (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri z P W))
      (Word.tri y z (Word.tri y P W)) :=
  sorry

/-- The full twist `Δ² = δ³` commutes with `x`: `(yx)³ x ~ x (xz)³`, in every context. -/
theorem lap_central_x {x y z : Word} (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri x P W))))
      (Word.tri x x (Word.tri z x (Word.tri z x (Word.tri z P W)))) :=
  sorry

/-- The full twist `Δ² = δ³` commutes with `y`: `(yx)³ y ~ y (xz)³`, in every context. -/
theorem lap_central_y {x y z : Word} (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y P W))))
      (Word.tri y x (Word.tri z x (Word.tri z x (Word.tri z P W)))) :=
  sorry

/-- The full twist `Δ² = δ³` commutes with `z`: `(yx)³ z ~ z (xz)³`, in every context. -/
theorem lap_central_z {x y z : Word} (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri z P W))))
      (Word.tri z x (Word.tri z x (Word.tri z x (Word.tri z P W)))) :=
  sorry

end Tristar3

namespace Tristar3.Bridge
open Tristar3

/-- The generators of `M`. -/
inductive G : Type where
  | x | y | z

/-- The anti-involution `D` on a generator: exchanges `x` and `z`, keeps `y`. -/
def G.phi : G → G
  | .x => .z
  | .y => .y
  | .z => .x

/-- The three writings of the Garside element `δ`: `yx`, `xz`, `zy`. -/
inductive Wr : G → G → Prop where
  | yx : Wr .y .x
  | xz : Wr .x .z
  | zy : Wr .z .y

/-- One move of the presentation of `M`: a writing of `δ` replaced by another at two consecutive places. -/
inductive Step : List G → List G → Prop where
  | mk (l r : List G) {p q p' q' : G} : Wr p q → Wr p' q' → Step (l ++ p :: q :: r) (l ++ p' :: q' :: r)

/-- Equality in `M` of two strings of generators: the least equivalence relation holding the moves. -/
inductive MEq : List G → List G → Prop where
  | refl (l : List G) : MEq l l
  | step {a b : List G} : Step a b → MEq a b
  | symm {a b : List G} : MEq a b → MEq b a
  | trans {a b c : List G} : MEq a b → MEq b c → MEq a c

/-- The value of a letter: its string and the string of its image under `D`. -/
def lf (g : G) : List G × List G := ([g], [g.phi])

/-- The act on values: `(u c w, D(w) D(c) D(u))`. -/
def act3 (a c w : List G × List G) : List G × List G := (a.1 ++ c.1 ++ w.1, w.2 ++ c.2 ++ a.2)

/-- The evaluation of a word, read off its own Church form, with the letters `A`, `B`, `C` sent to `gA`, `gB`, `gC`;
its first component is the string of the word. -/
def ev (gA gB gC : G) (u : Word) : List G × List G := u (List G × List G) (lf gA) (lf gB) (lf gC) act3

/-- The duality `D` on words: `A ↔ B`, `C` kept, every act read backwards. -/
noncomputable def dualW (w : Word) : Word := fun X a b c t => w X b a c (fun p q r => t r q p)

/-- The kernel's tie: the least relation on words that is reflexive, Euclidean, a congruence of the act, closed under
`D`, and holds the relations `[C A w] ~ [A B w] ~ [B C w]` of `M` in front of every word and the nesting
`[[a b c] d e] ~ [a [b c d] e]` (with its image under `D`, ternary associativity). -/
def KTie (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ {u v : Word}, R u v → R (dualW u) (dualW v)) →
    (∀ (w : Word), R (Word.tri Word.C Word.A w) (Word.tri Word.A Word.B w)) →
    (∀ (w : Word), R (Word.tri Word.A Word.B w) (Word.tri Word.B Word.C w)) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    R u v

/-- Strings of odd length: one generator, then pairs. -/
inductive OddL : List G → Prop where
  | one (a : G) : OddL [a]
  | two (a b : G) {r : List G} : OddL r → OddL (a :: b :: r)

/-- Two words written from the letters are tied by the kernel's tie exactly when their strings are equal in `M`. -/
theorem kernel {u v : Word} (hu : Spelled Word.A Word.C Word.B u) (hv : Spelled Word.A Word.C Word.B v) :
    KTie u v ↔ MEq (ev .x .z .y u).1 (ev .x .z .y v).1 :=
  sorry

/-- The string of every word written from the letters has odd length. -/
theorem odd {u : Word} (hu : Spelled Word.A Word.C Word.B u) : OddL (ev .x .z .y u).1 :=
  sorry

/-- Every string of odd length is the string of a word written from the letters. -/
theorem onto {s : List G} (h : OddL s) : ∃ (u : Word), Spelled Word.A Word.C Word.B u ∧ (ev .x .z .y u).1 = s :=
  sorry

end Tristar3.Bridge
