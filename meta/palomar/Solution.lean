module

public import Q6Number
public import Twelve
public import Amalgam
public import Perms

/-!
# The proofs of the theorems of `Challenge`

The proofs use induction, on words, strings, derivations and numbers, and Lean's core library; they use no axiom. The
definitions are those of `Challenge`, word for word. The last six theorems are proved here, from the laws at any three
words, and each of the others by a theorem of the library, read through a translation. The library reads the laws in the
eleven-law form, so each of its theorems in which the form of the laws matters is first proved here over that form, under
its name with `_e` added, and then over the twelve laws, by `twelve_eleven`, which derives each form's laws from the
other's (`Core.eleven`, and `ElevenCore.core` by `meta/base/Twelve.lean`). The lemmas beside a definition translate it:
`toWd` and `ofWd` carry the words over a set of letters to the library's and back, and `lib` those over `x`, `y`, `z`,
which are the constants `A`, `C`, `B` of the library's words. The library states what the rules derive as the least
relation that holds them, and each monoid and group as an equivalence on strings. The proofs are in these files, under
the numbers of the article:

* 4.3(1), (4), `Invariant`: every rule keeps the invariant, and beside the `2k`-th powers a string is that of its reduced
  word followed by `k`-th powers. 4.3(5), `Scales`.
* 4.4, `Q6Model`, `Q6Free`, `Least11`, `Q6Number`: a normal form of `Q6`, on which a letter acts one to one, so `Q6`
  cancels; each rule holds in `Q6`, and each relation of `Q6` is derived at any two places of a word; the normal forms
  are counted by a recurrence.
* 4.6, `Premise`. 4.5(1), `Amalgam`. 5.15, `MergeInj`: the normal form of `Q6` read on the images of the normal strings
  of the dual braid monoid.
* 5.8(3), `Endo`: an element of order two is a conjugate of the cube of a letter, and what commutes with `x³` is a power
  of `x`.
* 6.7(2), `Solvable`: the quotient of two letters lies in every member of the derived series. 6.3(4), `Three`: a chain of
  strings at each pair that collapses, and a model in `PGL(2, 7)` at the three others; at any words, `collapse_words`
  reads the collapse through `derives_at`.
* 2.6(1), (2), 6.12(2), (3) and 7.4(6), `Perms`: permutations of finitely many points as models.
* 2.4, 2.5, 3.2, 3.5, 3.6 and 5.19, at any three words: rewriting of strings by the laws, one pair of words at a time, and
  the cases of the three letters. 3.7(1): each clause at closed words is an equality in `Q6`, which the power map keeps
  (`word_problem`, `keeps_iff`), and `derives_at` reads it at the three words.
-/

@[expose] public section

namespace TernaryKernel

/-- The three letters `x`, `y`, `z`. -/
abbrev Letter : Type := Tristar3.Bridge.G

/-- The group `S₃`, as the permutations of the letters. -/
abbrev S3 : Type := Tristar3.Bridge.Pm

/-- Groups on a type. -/
abbrev Group (α : Type) : Type := Tristar3.Bridge.Gp α

/-- `tau a` exchanges the two letters other than `a`. -/
def tau : Letter → Letter → Letter
  | .x, .x => .x | .x, .y => .z | .x, .z => .y
  | .y, .x => .z | .y, .y => .y | .y, .z => .x
  | .z, .x => .y | .z, .y => .x | .z, .z => .z

/-- The rotation `x ↦ z ↦ y ↦ x` of the letters. -/
def rot : Letter → Letter
  | .x => .z | .y => .x | .z => .y

/-! ## The laws -/

/-- The core: the six laws of the prelude that name no letter, on a relation `K`, for one ternary operation `tri`. -/
structure Core {W : Type} (tri : W → W → W → W) (K : W → W → Prop) : Prop where
  /-- compatibility in the middle place -/
  pushM : ∀ u v a c : W, K u v → K (tri a u c) (tri a v c)
  /-- cancellation in the middle place -/
  pullM : ∀ a b u v : W, K (tri a u b) (tri a v b) → K u v
  /-- symmetry -/
  sym : ∀ a b : W, K a b → K b a
  /-- ternary associativity: the bracket moved from the first place to the middle one -/
  nest : ∀ a b l d e : W, K (tri (tri a b l) d e) (tri a (tri b l d) e)
  /-- its second link: the bracket moved from the middle place to the last -/
  tsen : ∀ a b l d e : W, K (tri a (tri b l d) e) (tri a b (tri l d e))
  /-- transitivity -/
  trans : ∀ a b c : W, K a b → K b c → K a c

/-- The left side of the cube clause of `p = (a, b)`, at three words `X x`, `X y`, `X z`: `b a³` in front of `a`. -/
def lhs {W : Type} (tri : W → W → W → W) (X : Letter → W) (p : Letter × Letter) : W :=
  tri (X p.2) (X p.1) (tri (X p.1) (X p.1) (X p.1))

/-- The right side of the cube clause of `p = (a, b)`: `a³ τ_a(b)` in front of `a`. -/
def rhs {W : Type} (tri : W → W → W → W) (X : Letter → W) (p : Letter × Letter) : W :=
  tri (X p.1) (X p.1) (tri (X p.1) (X (tau p.1 p.2)) (X p.1))

/-- The prelude at three words `X x`, `X y`, `X z`, twelve laws: the core and the six exchanges `b a³ ~ a³ τ_a(b)`, each a
closed tie at its pivot `a`, one for each letter `a` and each other letter `b`. -/
structure Laws {W : Type} (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop) : Prop extends Core tri K where
  clause : ∀ a b : Letter, a ≠ b → K (lhs tri X (a, b)) (rhs tri X (a, b))

/-- The five laws that name no letter in the eleven-law form of the prelude. -/
structure ElevenCore {W : Type} (tri : W → W → W → W) (K : W → W → Prop) : Prop where
  /-- compatibility in the middle place -/
  compat : ∀ u v a c : W, K u v → K (tri a u c) (tri a v c)
  /-- left cancellation -/
  cancel_left : ∀ a b u v : W, K (tri a b u) (tri a b v) → K u v
  /-- right cancellation -/
  cancel_right : ∀ a b u v : W, K (tri u a b) (tri v a b) → K u v
  /-- the meet, or Euclidean rule -/
  euclid : ∀ a b c : W, K a c → K b c → K a b
  /-- ternary associativity -/
  assoc : ∀ a b c d e : W, K (tri (tri a b c) d e) (tri a (tri b c d) e)

/-- The eleven-law form of the prelude at three words: the five laws above and the six exchanges. -/
structure ElevenLaws {W : Type} (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop) : Prop
    extends ElevenCore tri K where
  clause : ∀ a b : Letter, a ≠ b → K (lhs tri X (a, b)) (rhs tri X (a, b))

/-- A word over a set of letters: a closed term of the ternary operation. -/
inductive Word (X : Type) : Type where
  | letter (a : X)
  | tri (u c v : Word X)

/-- The string of letters of a word. -/
def Word.str {X : Type} : Word X → List X
  | .letter a => [a]
  | .tri u c v => u.str ++ (c.str ++ v.str)

/-- The twelve laws, for a relation on the words over the three letters. -/
abbrev Twelve : (Word Letter → Word Letter → Prop) → Prop := Laws Word.tri Word.letter

/-- The eleven laws, for a relation on the words over the three letters. -/
abbrev Eleven : (Word Letter → Word Letter → Prop) → Prop := ElevenLaws Word.tri Word.letter

/-- The rules `H` derive `u ~ v` from the premises `P`: every relation that holds the rules and ties the two words of each
pair of `P` ties `u` and `v`. The rules are Horn clauses, so this is the least such relation. -/
def Derives {X : Type} (H : (Word X → Word X → Prop) → Prop) (P : List (Word X × Word X)) (u v : Word X) : Prop :=
  ∀ K : Word X → Word X → Prop, H K → (∀ p : Word X × Word X, p ∈ P → K p.1 p.2) → K u v

/-- Equality in the monoid presented by the generators `A` and the relations `R`: the least congruence on strings that
holds the relations. -/
inductive Pres {A : Type} (R : List A → List A → Prop) : List A → List A → Prop where
  | refl (s : List A) : Pres R s s
  | rel (l r : List A) {s t : List A} : R s t → Pres R (l ++ (s ++ r)) (l ++ (t ++ r))
  | symm {s t : List A} : Pres R s t → Pres R t s
  | trans {s t r : List A} : Pres R s t → Pres R t r → Pres R s r

/-! ## Involutory quandles, and the invariant (Metatheorem 4.3) -/

/-- An involutory quandle: at each letter `a` an involution `tau a` that fixes `a`, with
`tau (tau a b) = tau a ∘ tau b ∘ tau a`. -/
structure Quandle (X : Type) where
  tau : X → X → X
  fix : ∀ a, tau a a = a
  invol : ∀ a b, tau a (tau a b) = b
  dist : ∀ a b c, tau (tau a b) c = tau a (tau b (tau a c))

/-- The quandle of the three letters, that of the three transpositions of `S₃`. -/
def letters : Quandle Letter where
  tau := tau
  fix a := by cases a <;> rfl
  invol a b := by cases a <;> cases b <;> rfl
  dist a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The odd number `2 j + 1`; the exponent is `k = odd j`. -/
def odd (j : Nat) : Nat := j + j + 1

section
variable {X : Type}

/-- The relations of the monoid `M_k(X) = ⟨X | b a^k = a^k τ_a(b), a^(2k) = b^(2k)⟩⁺` at `k = odd j`. -/
inductive MonoidRel (q : Quandle X) (j : Nat) : List X → List X → Prop where
  | clause (a b : X) : MonoidRel q j (b :: List.replicate (odd j) a) (List.replicate (odd j) a ++ [q.tau a b])
  | power (a b : X) : MonoidRel q j (List.replicate (odd j + odd j) a) (List.replicate (odd j + odd j) b)

/-- The word `a^(2n) w`. -/
def front (a : X) : Nat → Word X → Word X
  | 0, w => w
  | n + 1, w => .tri (.letter a) (.letter a) (front a n w)

/-- The rules over an involutory quandle at the exponent `k = odd j`: the core, the clauses `b a^k ~ a^k τ_a(b)` and the
ties `a^(2k) ~ b^(2k)`, in front of every word. -/
structure Rules (q : Quandle X) (j : Nat) (K : Word X → Word X → Prop) : Prop extends Core Word.tri K where
  clause : ∀ (a b : X) (w : Word X),
    K (.tri (.letter b) (.letter a) (front a j w)) (front a j (.tri (.letter a) (.letter (q.tau a b)) w))
  power : ∀ (a b : X) (w : Word X), K (front a (odd j) w) (front b (odd j) w)

/-- The same rules over the core of the eleven-law form. -/
structure Rules5 (q : Quandle X) (j : Nat) (K : Word X → Word X → Prop) : Prop extends ElevenCore Word.tri K where
  clause : ∀ (a b : X) (w : Word X),
    K (.tri (.letter b) (.letter a) (front a j w)) (front a j (.tri (.letter a) (.letter (q.tau a b)) w))
  power : ∀ (a b : X) (w : Word X), K (front a (odd j) w) (front b (odd j) w)

/-- The relations of the group of the quandle, `⟨t_a, a ∈ X | t_a², t_a t_b t_a = t_(τ_a(b))⟩`. -/
inductive QuandleGroup (q : Quandle X) : List X → List X → Prop where
  | sq (a : X) : QuandleGroup q [a, a] []
  | conj (a b : X) : QuandleGroup q [a, b, a] [q.tau a b]

variable [DecidableEq X]

/-- The product `s_a h` in the free product of the cyclic groups `⟨s_a | s_a^k⟩`, `a ∈ X`. An element `h` is written as its
reduced word, a list of syllables `(b, e)` for `s_b^e`, `0 < e < k`, no two neighbours with one letter. -/
def mulGen (k : Nat) (a : X) : List (X × Nat) → List (X × Nat)
  | [] => if k = 1 then [] else [(a, 1)]
  | (b, e) :: h =>
    if a = b then (if e + 1 = k then h else (a, e + 1) :: h)
    else if k = 1 then (b, e) :: h else (a, 1) :: (b, e) :: h

/-- The free product component of the invariant: the letter `a` acts by `h ↦ s_a τ_a(h)`, where `τ_a` carries `s_b` to
`s_(τ_a(b))`. -/
def freePart (q : Quandle X) (k : Nat) (s : List X) : List (X × Nat) :=
  s.foldr (fun a h => mulGen k a (h.map fun p => (q.tau a p.1, p.2))) []

/-- The invariant agrees at two strings. It is the homomorphism from `M_k(X)` into the free product of the groups `ℤ/k`,
one for each letter, extended by the group of the quandle, beside the length. -/
def SameInvariant (q : Quandle X) (j : Nat) (s t : List X) : Prop :=
  freePart q (odd j) s = freePart q (odd j) t ∧ Pres (QuandleGroup q) s t ∧ s.length = t.length

end

/-! The words, read as those of the library. -/

open Tristar3 Tristar3.Bridge

/-- The quandle with the test of equality of its letters. -/
def Quandle.qd {X : Type} [DecidableEq X] (q : Quandle X) : Qn.Qd X where
  tw := q.tau
  self := q.fix
  invol := q.invol
  dist := q.dist
  same a b := decide (a = b)
  same_eq := of_decide_eq_true
  same_self _ := decide_eq_true rfl

/-- A word as a term of the library, and back. -/
def toWd {X : Type} : Word X → Qn.Wd X
  | .letter a => .lf a
  | .tri u c v => .tri (toWd u) (toWd c) (toWd v)
def ofWd {X : Type} : Qn.Wd X → Word X
  | .lf a => .letter a
  | .tri u c v => .tri (ofWd u) (ofWd c) (ofWd v)

theorem of_to {X : Type} : ∀ u : Word X, ofWd (toWd u) = u
  | .letter _ => rfl
  | .tri u c v => by
    show Word.tri (ofWd (toWd u)) (ofWd (toWd c)) (ofWd (toWd v)) = _
    rw [of_to u, of_to c, of_to v]

theorem to_of {X : Type} : ∀ u : Qn.Wd X, toWd (ofWd u) = u
  | .lf _ => rfl
  | .tri u c v => by
    show Qn.Wd.tri (toWd (ofWd u)) (toWd (ofWd c)) (toWd (ofWd v)) = _
    rw [to_of u, to_of c, to_of v]

theorem st_to {X : Type} : ∀ u : Word X, Qn.st (toWd u) = u.str
  | .letter _ => rfl
  | .tri u c v => by
    show Qn.st (toWd u) ++ (Qn.st (toWd c) ++ Qn.st (toWd v)) = u.str ++ (c.str ++ v.str)
    rw [st_to u, st_to c, st_to v]

theorem to_front {X : Type} (a : X) (w : Word X) : ∀ n : Nat, toWd (front a n w) = Qn.fr a n (toWd w)
  | 0 => rfl
  | n + 1 => congrArg (Qn.Wd.tri (.lf a) (.lf a)) (to_front a w n)

theorem of_front {X : Type} (a : X) (w : Qn.Wd X) : ∀ n : Nat, ofWd (Qn.fr a n w) = front a n (ofWd w)
  | 0 => rfl
  | n + 1 => congrArg (Word.tri (.letter a) (.letter a)) (of_front a w n)

theorem rep_rp {X : Type} (a : X) : ∀ n : Nat, List.replicate n a = Qn.rp a n
  | 0 => rfl
  | n + 1 => congrArg (a :: ·) (rep_rp a n)

theorem no_prem {A : Type} {C : A × A → Prop} : ∀ p : A × A, p ∈ ([] : List (A × A)) → C p := fun _ h => nomatch h

section
variable {X : Type} [DecidableEq X] {q : Quandle X} {j : Nat}

/-- What the rules over the quandle derive is the relation `KD` of the library. -/
theorem derives_kd {u v : Word X} : Derives (Rules5 q j) [] u v ↔ Qn.KD q.qd j [] (toWd u) (toWd v) := by
  constructor
  · intro h
    refine h (fun u v => Qn.KD q.qd j [] (toWd u) (toWd v)) ?_ no_prem
    exact {
      compat := fun _ _ _ _ h => .carry _ _ h
      cancel_left := fun _ _ _ _ h => .pullF h
      cancel_right := fun _ _ _ _ h => .pullB h
      euclid := fun _ _ _ h k => .meet h k
      assoc := fun _ _ _ _ _ => .nest _ _ _ _ _
      clause := fun a b w => by
        show Qn.KD q.qd j [] (.tri (.lf b) (.lf a) (toWd (front a j w))) (toWd (front a j _))
        rw [to_front, to_front]
        exact .tab a b (toWd w)
      power := fun a b w => by
        show Qn.KD q.qd j [] (toWd (front a (odd j) w)) (toWd (front b (odd j) w))
        rw [to_front, to_front]
        exact .lap a b (toWd w) }
  · intro h K r _
    have g : ∀ {a b : Qn.Wd X}, Qn.KD q.qd j [] a b → K (ofWd a) (ofWd b) := by
      intro a b h
      induction h with
      | carry a c _ ih => exact r.compat _ _ _ _ ih
      | pullF _ ih => exact r.cancel_left _ _ _ _ ih
      | pullB _ ih => exact r.cancel_right _ _ _ _ ih
      | meet _ _ ih ih' => exact r.euclid _ _ _ ih ih'
      | nest a b l d e => exact r.assoc _ _ _ _ _
      | tab a b w =>
        show K (.tri (.letter b) (.letter a) (ofWd (Qn.fr a j w))) (ofWd (Qn.fr a j _))
        rw [of_front, of_front]
        exact r.clause a b (ofWd w)
      | lap a b w =>
        rw [of_front, of_front]
        exact r.power a b (ofWd w)
      | prem hp => exact nomatch hp
    have k := g h
    rw [of_to, of_to] at k
    exact k

/-- The free product component is that of the library. -/
theorem mulGen_eq (a : X) : ∀ h : List (X × Nat), mulGen (odd j) a h = Qn.mulL q.qd j a h := by
  have n1 : ∀ i : Nat, odd (i + 1) ≠ 1 := fun i e => by
    have e' : i + 1 + (i + 1) = 0 := Nat.succ.inj e
    exact nomatch e'
  intro h
  cases h with
  | nil =>
    show (if odd j = 1 then [] else [(a, 1)]) = Qn.nw j a []
    cases j with
    | zero => exact ite_eq_left rfl
    | succ i => exact ite_eq_right (n1 i)
  | cons p h =>
    obtain ⟨b, e⟩ := p
    show (if a = b then (if e + 1 = odd j then h else (a, e + 1) :: h)
      else if odd j = 1 then (b, e) :: h else (a, 1) :: (b, e) :: h) =
      cond (decide (a = b)) (cond (Nat.beq (e + 1) (Qn.kk j)) h ((a, e + 1) :: h)) (Qn.nw j a ((b, e) :: h))
    by_cases ab : a = b
    · rw [ite_eq_left ab, decide_eq_true ab]
      show (if e + 1 = odd j then h else (a, e + 1) :: h) = cond (Nat.beq (e + 1) (odd j)) h ((a, e + 1) :: h)
      by_cases ek : e + 1 = odd j
      · rw [ite_eq_left ek, ek, Qn.nat_beq]
        rfl
      · rw [ite_eq_right ek]
        cases c : Nat.beq (e + 1) (odd j) with
        | true => exact absurd (Nat.eq_of_beq_eq_true c) ek
        | false => rfl
    · rw [ite_eq_right ab, decide_eq_false ab]
      show _ = Qn.nw j a ((b, e) :: h)
      cases j with
      | zero => exact ite_eq_left rfl
      | succ i => exact ite_eq_right (n1 i)

theorem map_mpH (a : X) : ∀ h : List (X × Nat), (h.map fun p => (q.tau a p.1, p.2)) = Qn.mpH q.qd a h
  | [] => rfl
  | (b, e) :: h => congrArg ((q.tau a b, e) :: ·) (map_mpH a h)

theorem freePart_eq : ∀ s : List X, freePart q (odd j) s = Qn.hh q.qd j s
  | [] => rfl
  | a :: s => by
    show mulGen (odd j) a ((freePart q (odd j) s).map fun p => (q.tau a p.1, p.2)) = Qn.mulL q.qd j a (Qn.mpH q.qd a (Qn.hh q.qd j s))
    rw [mulGen_eq (q := q), map_mpH, freePart_eq s]

theorem group_pe {s t : List X} : Pres (QuandleGroup q) s t ↔ Qn.PE q.qd s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      cases h with
      | sq a => exact .sq l r a
      | conj a b => exact .cj l r a b
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  · intro h
    induction h with
    | refl s => exact .refl s
    | sq l r a => exact Pres.rel (R := QuandleGroup q) l r (.sq a)
    | cj l r a b => exact Pres.rel (R := QuandleGroup q) l r (.conj a b)
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

theorem monoid_me {s t : List X} : Pres (MonoidRel q j) s t ↔ Qn.ME q.qd j s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      cases h with
      | clause a b => rw [rep_rp]; exact .tab l r a b
      | power a b => rw [rep_rp, rep_rp]; exact .lap l r a b
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  · intro h
    induction h with
    | refl s => exact .refl s
    | tab l r a b =>
      have k := Pres.rel (R := MonoidRel q j) l r (.clause a b)
      rw [rep_rp] at k
      exact k
    | lap l r a b =>
      have k := Pres.rel (R := MonoidRel q j) l r (.power a b)
      rw [rep_rp, rep_rp] at k
      exact k
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

end

section
variable {X : Type} [DecidableEq X]

/-- `quandle_invariant` over the eleven-law form. -/
theorem quandle_invariant_e {q : Quandle X} {j : Nat} {u v : Word X} :
    Derives (Rules5 q j) [] u v ↔ SameInvariant q j u.str v.str := by
  refine derives_kd.trans (Qn.psi_iff.trans ?_)
  rw [st_to, st_to]
  show Qn.hh q.qd j u.str = Qn.hh q.qd j v.str ∧ _ ∧ _ ↔ freePart q (odd j) u.str = freePart q (odd j) v.str ∧ _ ∧ _
  rw [freePart_eq, freePart_eq]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, group_pe.2 b, c⟩, fun ⟨a, b, c⟩ => ⟨a, group_pe.1 b, c⟩⟩

end

/-! ## The monoid `Q6` of the twelve laws (Metatheorems 2.6(3), 4.4, 4.6) -/

/-- The relations of `Q6 = ⟨x, y, z | b a³ = a³ τ_a(b), x⁶ = y⁶ = z⁶⟩⁺`, the monoid `M_3` of the three letters. -/
abbrev Q6 : List Letter → List Letter → Prop := MonoidRel letters 1

/-! The three letters: the words, the monoid and its group, read as those of the library. -/

theorem tau_eq (a b : Letter) : tau a b = G.tws a b := by cases a <;> cases b <;> rfl

/-- A word as a closed term of the library. -/
def lib (u : Word Letter) : Tristar3.Word := frW (toWd u)

/-- And back. -/
noncomputable def unl (u : Tristar3.Word) : Word Letter := ofWd (toW u)

/-- A pair of words, and a list of pairs. -/
def lib2 (p : Word Letter × Word Letter) : Tristar3.Word × Tristar3.Word := (lib p.1, lib p.2)
def libs : List (Word Letter × Word Letter) → List (Tristar3.Word × Tristar3.Word)
  | [] => []
  | p :: P => lib2 p :: libs P

theorem toW_frW : ∀ u : Qn.Wd G, toW (frW u) = u
  | .lf .x => rfl
  | .lf .y => rfl
  | .lf .z => rfl
  | .tri u c v => by
    show Qn.Wd.tri (toW (frW u)) (toW (frW c)) (toW (frW v)) = _
    rw [toW_frW u, toW_frW c, toW_frW v]

theorem unl_lib (u : Word Letter) : unl (lib u) = u := by
  show ofWd (toW (frW (toWd u))) = u
  rw [toW_frW, of_to]

theorem str_lib (u : Word Letter) : str (lib u) = u.str := (str_fr _).trans (st_to u)

theorem mem_libs : ∀ {P : List (Word Letter × Word Letter)} {p : Word Letter × Word Letter}, p ∈ P → lib2 p ∈ libs P
  | _ :: _, _, .head _ => .head _
  | _ :: _, _, .tail _ h => .tail _ (mem_libs h)

theorem of_mem_libs : ∀ {P : List (Word Letter × Word Letter)} {p : Tristar3.Word × Tristar3.Word}, p ∈ libs P →
    ∃ r, r ∈ P ∧ p = lib2 r
  | r :: _, _, .head _ => ⟨r, .head _, rfl⟩
  | _ :: _, _, .tail _ h => by
    obtain ⟨r, m, e⟩ := of_mem_libs h
    exact ⟨r, .tail _ m, e⟩

/-- What the eleven laws derive from premises is the least relation of the library. -/
theorem derives_least {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Eleven P u v ↔ Least11P (libs P) .C .B .A (lib u) (lib v) := by
  constructor
  · intro h K c f b e1 e2 e3 e4 e5 e6 m n p
    refine h (fun u v => K (lib u) (lib v)) ?_ (fun r hr => p _ (mem_libs hr))
    exact {
      compat := fun _ _ _ _ h => c _ _ _ _ h
      cancel_left := fun _ _ _ _ h => f _ _ _ _ h
      cancel_right := fun _ _ _ _ h => b _ _ _ _ h
      euclid := fun _ _ _ h k => m _ _ _ h k
      assoc := fun _ _ _ _ _ => n _ _ _ _ _
      clause := fun a b n => by
        cases a <;> cases b
        · exact absurd rfl n
        · exact e2
        · exact e1
        · exact e3
        · exact absurd rfl n
        · exact e4
        · exact e5
        · exact e6
        · exact absurd rfl n }
  · intro h K r p
    have k := h (fun u v => K (unl u) (unl v)) (fun _ _ _ _ h => r.compat _ _ _ _ h) (fun _ _ _ _ h => r.cancel_left _ _ _ _ h)
      (fun _ _ _ _ h => r.cancel_right _ _ _ _ h) (r.clause .x .z (fun e => nomatch e)) (r.clause .x .y (fun e => nomatch e))
      (r.clause .y .x (fun e => nomatch e)) (r.clause .y .z (fun e => nomatch e)) (r.clause .z .x (fun e => nomatch e))
      (r.clause .z .y (fun e => nomatch e)) (fun _ _ _ h k => r.euclid _ _ _ h k) (fun _ _ _ _ _ => r.assoc _ _ _ _ _)
      (fun s hs => by
        obtain ⟨t, m, e⟩ := of_mem_libs hs
        rw [e]
        show K (unl (lib t.1)) (unl (lib t.2))
        rw [unl_lib, unl_lib]
        exact p t m)
    have k' : K (unl (lib u)) (unl (lib v)) := k
    rw [unl_lib, unl_lib] at k'
    exact k'

theorem derives_least0 {u v : Word Letter} : Derives Eleven [] u v ↔ Least11 .C .B .A (lib u) (lib v) :=
  derives_least.trans ⟨fun h K c f b e1 e2 e3 e4 e5 e6 m n => h K c f b e1 e2 e3 e4 e5 e6 m n no_prem, least_mono⟩

theorem q6_qeq {s t : List Letter} : Pres Q6 s t ↔ QEq s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      cases h with
      | clause a b =>
        have k := qfw l r a b
        rw [app_assoc, app_assoc, ← tau_eq] at k
        exact k
      | power a b =>
        have k := qsq l r a b
        rw [app_assoc, app_assoc] at k
        exact k
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  · intro h
    induction h with
    | refl s => exact .refl s
    | step h =>
      obtain ⟨l, r, h⟩ := h
      rw [app_assoc, app_assoc]
      cases h with
      | cube a b =>
        rw [← tau_eq]
        exact Pres.rel (R := Q6) l r (.clause a b)
      | sq a b => exact Pres.rel (R := Q6) l r (.power a b)
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

theorem lib_letter (a : Letter) : lib (.letter a) = ltr a := by cases a <;> rfl

/-- `word_problem` over the eleven-law form. -/
theorem word_problem_e {u v : Word Letter} : Derives Eleven [] u v ↔ Pres Q6 u.str v.str := by
  refine derives_least0.trans (q6_free11.trans ?_)
  rw [str_lib, str_lib]
  exact q6_qeq.symm

/-- `letters_apart` over the eleven-law form. -/
theorem letters_apart_e {a b : Letter} (h : a ≠ b) : ¬ Derives Eleven [] (.letter a) (.letter b) := fun k => by
  have k' := derives_least0.1 k
  cases a <;> cases b
  case x.x => exact h rfl
  case x.y => exact l11_apart_TF k'
  case x.z => exact l11_apart_BT (l11_symm k')
  case y.x => exact l11_apart_TF (l11_symm k')
  case y.y => exact h rfl
  case y.z => exact l11_apart_FB k'
  case z.x => exact l11_apart_BT k'
  case z.y => exact l11_apart_FB (l11_symm k')
  case z.z => exact h rfl

/-- `Q6` is cancellative (Metatheorem 4.4(1)). -/
theorem q6_cancel (w : List Letter) {u v : List Letter} :
    (Pres Q6 (w ++ u) (w ++ v) → Pres Q6 u v) ∧ (Pres Q6 (u ++ w) (v ++ w) → Pres Q6 u v) :=
  ⟨fun h => q6_qeq.2 (qeq_cancel_left w (q6_qeq.1 h)), fun h => q6_qeq.2 (qeq_cancel_right w (q6_qeq.1 h))⟩

/-- The sequence `0, 3, 9, 27, 75, 207, ...`: at `n`, `((1 + √3)^(n+1) + (1 - √3)^(n+1)) / 2 - 1`. -/
def num : Nat → Nat
  | 0 => 0
  | 1 => 3
  | n + 2 => 2 * num (n + 1) + 2 * num n + 3

theorem num_eq : ∀ n : Nat, Tristar3.Bridge.num n = num n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show 2 * Tristar3.Bridge.num (n + 1) + 2 * Tristar3.Bridge.num n + 3 = 2 * num (n + 1) + 2 * num n + 3
    rw [num_eq (n + 1), num_eq n]

/-- `Q6` has `num (n + 1)` elements of length `n + 1` (Metatheorem 4.4(2)): a list of `num (n + 1)` strings of `n + 1`
letters, no two equal in `Q6`, to one of which every string of `n + 1` letters is equal. -/
theorem q6_number (n : Nat) : ∃ l : List (List Letter), l.length = num (n + 1) ∧ (∀ w, w ∈ l → w.length = n + 1) ∧
    l.Pairwise (fun u v => ¬ Pres Q6 u v) ∧ ∀ w : List Letter, w.length = n + 1 → ∃ v, v ∈ l ∧ Pres Q6 w v := by
  obtain ⟨l, a, b, c, d⟩ := Tristar3.Bridge.q6_number n
  refine ⟨l, a.trans (num_eq _), b, c.imp (fun h k => h (q6_qeq.1 k)), fun w e => ?_⟩
  obtain ⟨v, m, k⟩ := d w e
  exact ⟨v, m, q6_qeq.2 k⟩

/-- A string of letters as a string of letters `(a, false)` and inverses `(a, true)`. -/
def pos (s : List Letter) : List (Letter × Bool) := s.map fun a => (a, false)

/-- The relations of the group of `Q6` with the ties of a list `P` as further relations. -/
inductive GroupRel (P : List (Word Letter × Word Letter)) : List (Letter × Bool) → List (Letter × Bool) → Prop where
  | inv (a : Letter) (e : Bool) : GroupRel P [(a, e), (a, !e)] []
  | q6 {s t : List Letter} : Q6 s t → GroupRel P (pos s) (pos t)
  | prem {p : Word Letter × Word Letter} : p ∈ P → GroupRel P (pos p.1.str) (pos p.2.str)

theorem pos_ps : ∀ s : List Letter, pos s = Qn.ps s
  | [] => rfl
  | a :: s => congrArg ((a, false) :: ·) (pos_ps s)

theorem group_gp {P : List (Word Letter × Word Letter)} {s t : List (Letter × Bool)} :
    Pres (GroupRel P) s t ↔ GpEq (libs P) s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      refine .rel l r ?_
      cases h with
      | inv a e => exact .inv a e
      | q6 h =>
        rw [pos_ps, pos_ps]
        cases h with
        | clause a b =>
          show GpRel _ (Qn.ps [b, a, a, a]) (Qn.ps [a, a, a, tau a b])
          rw [tau_eq]
          exact .cube a b
        | power a b => exact .six a b
      | @prem p m =>
        have k := GpRel.prem (mem_libs m)
        rw [pos_ps, pos_ps, ← str_lib, ← str_lib]
        exact k
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      refine .rel l r ?_
      cases h with
      | inv a e => exact .inv a e
      | cube a b =>
        have k : GroupRel P (pos [b, a, a, a]) (pos [a, a, a, tau a b]) := .q6 (.clause a b)
        rw [pos_ps, pos_ps, tau_eq] at k
        exact k
      | six a b =>
        have k : GroupRel P (pos [a, a, a, a, a, a]) (pos [b, b, b, b, b, b]) := .q6 (.power a b)
        rw [pos_ps, pos_ps] at k
        exact k
      | prem m =>
        obtain ⟨r, m, e⟩ := of_mem_libs m
        have k := GroupRel.prem m
        rw [pos_ps, pos_ps, ← str_lib, ← str_lib] at k
        rw [e]
        exact k
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

/-- `premises` over the eleven-law form. -/
theorem premises_e {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Eleven P u v ↔ Pres (GroupRel P) (pos u.str) (pos v.str) := by
  refine derives_least.trans (Tristar3.Bridge.group_reading.trans ?_)
  rw [str_lib, str_lib, ← pos_ps, ← pos_ps]
  exact group_gp.symm

/-- `models` over the eleven-law form. -/
theorem models_e {K : Word Letter → Word Letter → Prop} (h : Eleven K) (u v : Word Letter) :
    K u v ↔ ∃ P : List (Word Letter × Word Letter),
      (∀ p : Word Letter × Word Letter, p ∈ P → K p.1 p.2) ∧ Pres (GroupRel P) (pos u.str) (pos v.str) := by
  constructor
  · intro k
    refine ⟨[(u, v)], fun p hp => ?_, premises_e.1 (fun K _ p => p (u, v) (.head _))⟩
    cases hp with
    | head => exact k
    | tail _ m => exact nomatch m
  · intro ⟨P, hp, k⟩
    exact premises_e.2 k K h hp

/-! ## The dual braid monoid of three strands (Metatheorem 5.15) -/

/-- The relations of the dual braid monoid of three strands, `⟨x, y, z | yx = xz = zy⟩⁺`, the monoid of Birman, Ko and Lee
on its band generators. -/
inductive DualBraid : List Letter → List Letter → Prop where
  | yx_xz : DualBraid [.y, .x] [.x, .z]
  | xz_zy : DualBraid [.x, .z] [.z, .y]

/-- The map `x ↦ xxz`, `y ↦ yyx`, `z ↦ zzy`, on strings. -/
def merge (s : List Letter) : List Letter := s.flatMap fun a => [a, a, rot a]

theorem rot_eq (a : Letter) : rot a = a.rh := by cases a <;> rfl

theorem merge_eq : ∀ s : List Letter, merge s = muL s
  | [] => rfl
  | a :: s => by
    show [a, a, rot a] ++ merge s = mu a ++ muL s
    rw [merge_eq s, rot_eq]
    rfl

theorem braid_eq {s t : List Letter} : Pres DualBraid s t ↔ MEq s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      cases h with
      | yx_xz => exact .step (.mk l r .yx .xz)
      | xz_zy => exact .step (.mk l r .xz .zy)
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  · intro h
    induction h with
    | refl s => exact .refl s
    | step h =>
      obtain ⟨l, r, h, k⟩ := h
      have a : Pres DualBraid (l ++ ([.y, .x] ++ r)) (l ++ ([.x, .z] ++ r)) := .rel l r .yx_xz
      have b : Pres DualBraid (l ++ ([.x, .z] ++ r)) (l ++ ([.z, .y] ++ r)) := .rel l r .xz_zy
      cases h <;> cases k
      · exact .refl _
      · exact a
      · exact .trans a b
      · exact .symm a
      · exact .refl _
      · exact b
      · exact .symm (.trans a b)
      · exact .symm b
      · exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

/-- **The dual braid monoid of three strands embeds in `Q6`**: the map `x ↦ xxz`, `y ↦ yyx`, `z ↦ zzy` is a well-defined
and injective homomorphism. -/
theorem merge_embeds {u v : List Letter} : Pres Q6 (merge u) (merge v) ↔ Pres DualBraid u v := by
  rw [merge_eq, merge_eq]
  exact q6_qeq.trans (Tristar3.Bridge.merge_embeds.trans braid_eq.symm)

/-! ## The group of `Q6` modulo the sixth power, and its endomorphisms (Metatheorems 4.5(1) and 5.8(3)) -/

/-- The relations of `G₀`, the group of `Q6` modulo its central sixth power. Every letter has the inverse `a⁵`, so the
strings of letters give the whole group. -/
inductive G0 : List Letter → List Letter → Prop where
  | q6 {s t : List Letter} : Q6 s t → G0 s t
  | sixth (a : Letter) : G0 (List.replicate 6 a) []

/-- The exchange `tau a`, as an element of `S₃`. -/
def swap : Letter → S3
  | .x => .tx | .y => .ty | .z => .tz

/-- A product of cubes of letters for each element of `S₃`. -/
def cubes : S3 → List Letter
  | .e => [] | .tx => [.x, .x, .x] | .ty => [.y, .y, .y] | .tz => [.z, .z, .z]
  | .tn => [.x, .x, .x, .y, .y, .y] | .tm => [.y, .y, .y, .x, .x, .x]

theorem g0_req {s t : List Letter} : Pres G0 s t ↔ REq s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      cases h with
      | q6 h =>
        cases h with
        | clause a b =>
          have k := REq.rel l r (RRel.cube a b)
          rw [← tau_eq] at k
          exact k
        | power a b => exact .trans (.rel l r (RRel.lap a)) (.symm (.rel l r (RRel.lap b)))
      | sixth a => exact .rel l r (RRel.lap a)
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'
  · intro h
    induction h with
    | refl s => exact .refl s
    | rel l r h =>
      cases h with
      | cube a b =>
        have k : Pres G0 (l ++ ([b, a, a, a] ++ r)) (l ++ ([a, a, a, tau a b] ++ r)) := .rel l r (.q6 (.clause a b))
        rw [tau_eq] at k
        exact k
      | lap a => exact .rel l r (.sixth a)
    | symm _ ih => exact .symm ih
    | trans _ _ ih ih' => exact .trans ih ih'

theorem cubes_eq (p : S3) : cubes p = bw p := by cases p <;> rfl

theorem swap_eq (a : Letter) : swap a = Tristar3.Bridge.tau a := by cases a <;> rfl

/-- The two factors: the cubes of the letters generate a copy of `S₃` in `G₀`, and `x` has order six there. They share
`cubes .tx = x³`. -/
theorem amalgam_factors : (∀ p q : S3, Pres G0 (cubes p ++ cubes q) (cubes (p.comp q))) ∧
    (∀ p q : S3, Pres G0 (cubes p) (cubes q) → p = q) ∧
    ∀ n, 0 < n → n < 6 → ¬ Pres G0 (List.replicate n .x) [] := by
  refine ⟨fun p q => ?_, fun p q h => ?_, fun n a b h => ?_⟩
  · rw [cubes_eq, cubes_eq, cubes_eq]
    exact g0_req.2 (bw_mul p q)
  · rw [cubes_eq, cubes_eq] at h
    exact bw_inj (g0_req.1 h)
  · obtain ⟨_, h1, h2, h3, h4, h5⟩ := x_six
    have k := g0_req.1 h
    match n, a, b, k with
    | 0, a, _, _ => exact Nat.lt_irrefl 0 a
    | 1, _, _, k => exact h1 k
    | 2, _, _, k => exact h2 k
    | 3, _, _, k => exact h3 k
    | 4, _, _, k => exact h4 k
    | 5, _, _, k => exact h5 k
    | _ + 6, _, b, _ => exact Nat.not_lt_of_le (Nat.le_add_left 6 _) b

/-- **`G₀` is the amalgam of `S₃` and `ℤ/6` over `ℤ/2`** (Metatheorem 4.5(1)), by its universal property: a homomorphism `f`
from `S₃` to a group and an element `c` with `c³ = f (swap x)` extend to a homomorphism from `G₀`, given by its values `X`
at the letters, in exactly one way. -/
theorem amalgam {A : Type} {g : Group A} {f : S3 → A} {c : A} (hf : ∀ p q, f (p.comp q) = g.mul (f p) (f q))
    (hc : g.pr [c, c, c] = f (swap .x)) :
    ∃ X : Letter → A, ((∀ s t, Pres G0 s t → g.pr (s.map X) = g.pr (t.map X)) ∧
        (∀ p, g.pr ((cubes p).map X) = f p) ∧ X .x = c) ∧
      ∀ X' : Letter → A, (∀ s t, Pres G0 s t → g.pr (s.map X') = g.pr (t.map X')) →
        (∀ p, g.pr ((cubes p).map X') = f p) → X' .x = c → ∀ a, X' a = X a := by
  obtain ⟨X, e, u⟩ := Tristar3.Bridge.amalgam (g := g) (f := f) (c := c) hf hc
  refine ⟨X, ⟨fun s t h => e.1 s t (g0_req.1 h), fun p => ?_, e.2.2⟩, fun X' h1 h2 h3 => u X' ⟨fun s t h => h1 s t (g0_req.2 h), fun p => ?_, h3⟩⟩
  · rw [cubes_eq]
    exact e.2.1 p
  · rw [← cubes_eq]
    exact h2 p

/-- An endomorphism of `G₀`, given by a string `f a` for each letter `a`: the relations hold at the three strings. -/
def Endo (f : Letter → List Letter) : Prop := ∀ s t, G0 s t → Pres G0 (s.flatMap f) (t.flatMap f)

theorem endo_eq {f : Letter → List Letter} : Endo f ↔ EndoG f := by
  constructor
  · intro h u v k
    refine g0_req.1 ?_
    cases k with
    | cube a b =>
      have e := h _ _ (.q6 (.clause a b))
      have e' : Pres G0 ([b, a, a, a].flatMap f) ([a, a, a, tau a b].flatMap f) := e
      rw [tau_eq] at e'
      exact e'
    | lap a => exact h _ _ (.sixth a)
  · intro h u v k
    exact g0_req.2 (endo_req h (g0_req.1 (.trans (.symm (g0_nil u)) (.trans (.rel [] [] k) (g0_nil v)))))
where
  g0_nil (u : List Letter) : Pres G0 ([] ++ (u ++ [])) u := by
    rw [Tristar3.Bridge.app_nil]
    exact .refl u

/-- A map equal to an endomorphism at each letter is one. -/
theorem endo_same {f f' : G → List G} (e : ∀ a, REq (f a) (f' a)) (h : EndoG f') : EndoG f := by
  have s : ∀ u : List G, REq (sub f u) (sub f' u) := fun u => by
    induction u with
    | nil => exact .refl _
    | cons a u ih => exact req_app (e a) ih
  exact fun u v k => .trans (s u) (.trans (h u v k) (.symm (s v)))

/-- **The endomorphisms of `G₀`** (Metatheorem 5.8(3)). They are the maps constant at an element whose sixth power is the
unit and, up to conjugation, the identity, the cube and the fifth power, `a ↦ a^m` at `m = 1, 3, 5`. -/
theorem endomorphisms {f : Letter → List Letter} :
    Endo f ↔ (∃ w, Pres G0 (w ++ (w ++ (w ++ (w ++ (w ++ w))))) [] ∧ ∀ a, Pres G0 (f a) w) ∨
      ∃ m, (m = 1 ∨ m = 3 ∨ m = 5) ∧ ∃ k k', Pres G0 (k ++ k') [] ∧
        ∀ a, Pres G0 (f a) (k ++ (List.replicate m a ++ k')) := by
  constructor
  · intro h
    rcases endo_class (endo_eq.1 h) with c | ⟨k, k', e, c⟩
    · refine .inl ⟨f .x, ?_, fun a => g0_req.2 (c a .x)⟩
      have s := h _ _ (.sixth .x)
      show Pres G0 (f .x ++ (f .x ++ (f .x ++ (f .x ++ (f .x ++ f .x))))) []
      have n := Tristar3.Bridge.app_nil (f .x)
      have s' : Pres G0 (f .x ++ (f .x ++ (f .x ++ (f .x ++ (f .x ++ (f .x ++ [])))))) [] := s
      rw [n] at s'
      exact s'
    · refine .inr ?_
      rcases c with c | c | c
      · exact ⟨1, .inl rfl, k, k', g0_req.2 e, fun a => g0_req.2 (c a)⟩
      · exact ⟨5, .inr (.inr rfl), k, k', g0_req.2 e, fun a => g0_req.2 (c a)⟩
      · exact ⟨3, .inr (.inl rfl), k, k', g0_req.2 e, fun a => g0_req.2 (c a)⟩
  · intro h
    refine endo_eq.2 ?_
    rcases h with ⟨w, e, c⟩ | ⟨m, hm, k, k', e, c⟩
    · refine endo_same (fun a => g0_req.1 (c a)) (endo_const (w := w) ?_)
      rw [Tristar3.Bridge.app_nil]
      exact g0_req.1 e
    · rcases hm with rfl | rfl | rfl
      · exact endo_same (fun a => g0_req.1 (c a)) (endo_id (g0_req.1 e))
      · exact endo_same (fun a => g0_req.1 (c a)) (endo_three (g0_req.1 e))
      · exact endo_same (fun a => g0_req.1 (c a)) (endo_five (g0_req.1 e))

/-- The kinds are apart: two of the conjugates of `a ↦ a^m`, `m = 1, 3, 5`, that agree at a letter have one `m`, and none is
constant. -/
theorem endomorphisms_apart {m n : Nat} (hm : m = 1 ∨ m = 3 ∨ m = 5) (hn : n = 1 ∨ n = 3 ∨ n = 5)
    {k k' l l' : List Letter} (h : Pres G0 (k ++ k') []) (h' : Pres G0 (l ++ l') []) :
    (∀ a, Pres G0 (k ++ (List.replicate m a ++ k')) (l ++ (List.replicate n a ++ l')) → m = n) ∧
      ¬ Pres G0 (k ++ (List.replicate m .x ++ k')) (k ++ (List.replicate m .y ++ k')) := by
  have g := g0_req.1 h
  have g' := g0_req.1 h'
  refine ⟨fun a e => ?_, fun e => ?_⟩
  · have e' := g0_req.1 e
    have p := endo_apart g g' a
    have p' := endo_apart g' g a
    rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl
    · rfl
    · exact (p.2.1 e').elim
    · exact (p.1 e').elim
    · exact (p'.2.1 e'.symm).elim
    · rfl
    · exact (p'.2.2.1 e'.symm).elim
    · exact (p'.1 e'.symm).elim
    · exact (p.2.2.1 e').elim
    · rfl
  · have e' := g0_req.1 e
    have p := endo_apart g g' .x
    rcases hm with rfl | rfl | rfl
    · exact p.2.2.2.1 e'
    · exact p.2.2.2.2.2 e'
    · exact p.2.2.2.2.1 e'

/-! ## The power maps (Metatheorem 4.3(5)) -/

section
variable {X : Type}

/-- The power map `a ↦ a^m` on strings. -/
def power (m : Nat) (s : List X) : List X := s.flatMap fun a => List.replicate m a

/-- Each letter `a` of a word replaced by the word `a^(2i+1)`. -/
def Word.power (i : Nat) : Word X → Word X
  | .letter a => front a i (.letter a)
  | .tri u c v => .tri (u.power i) (c.power i) (v.power i)

/-- The power map `a ↦ a^m` keeps the equalities of the monoid `M_k(X)`. -/
def Keeps (q : Quandle X) (j m : Nat) : Prop :=
  ∀ s t : List X, Pres (MonoidRel q j) s t → Pres (MonoidRel q j) (power m s) (power m t)

variable [DecidableEq X]

end

theorem power_sc {X : Type} (m : Nat) : ∀ s : List X, power m s = Qn.sc m s
  | [] => rfl
  | a :: s => by
    show List.replicate m a ++ power m s = Qn.rp a m ++ Qn.sc m s
    rw [rep_rp, power_sc m s]

theorem to_power {X : Type} (i : Nat) : ∀ u : Word X, toWd (u.power i) = Qn.sW i (toWd u)
  | .letter a => to_front a (.letter a) i
  | .tri u c v => by
    show Qn.Wd.tri (toWd (u.power i)) (toWd (c.power i)) (toWd (v.power i)) = Qn.Wd.tri _ _ _
    rw [to_power i u, to_power i c, to_power i v]

theorem keeps_eq {X : Type} [DecidableEq X] {q : Quandle X} {j m : Nat} : Keeps q j m ↔ Qn.Keeps q.qd j m := by
  constructor
  · intro h s t k
    have e := h s t (monoid_me.2 k)
    rw [power_sc, power_sc] at e
    exact monoid_me.1 e
  · intro h s t k
    rw [power_sc, power_sc]
    exact monoid_me.2 (h s t (monoid_me.1 k))

section
variable {X : Type} [DecidableEq X]

/-- `power_level` over the eleven-law form. -/
theorem power_level_e {q : Quandle X} {j : Nat} (i : Nat) {u v : Word X} (h : Derives (Rules5 q j) [] u v) :
    Derives (Rules5 q j) [] (u.power i) (v.power i) := by
  have k := Qn.pow_level i (derives_kd.1 h)
  rw [← to_power, ← to_power] at k
  exact derives_kd.2 k

/-- Where some involution moves a letter, the power maps that keep `M_k(X)` are the odd ones and the multiples of `2k`. -/
theorem keeps_iff {q : Quandle X} {j : Nat} {a b : X} (hab : q.tau a b ≠ b) {m : Nat} :
    Keeps q j m ↔ (∃ i, m = odd i) ∨ ∃ i, m = i * (odd j + odd j) := keeps_eq.trans (Qn.keeps_iff (q := q.qd) hab)

/-- The exponents `m` and `2k - m` are kept together. The pairs of the duality `m ↦ 2k - m`, by their members `m < k`: there
is exactly one exactly at `k = 3`. -/
theorem one_pair {q : Quandle X} {j : Nat} {a b : X} (hab : q.tau a b ≠ b) :
    (∃ m, (1 ≤ m ∧ m < odd j ∧ Keeps q j m) ∧ ∀ n, 1 ≤ n → n < odd j → Keeps q j n → n = m) ↔ odd j = 3 := by
  refine Iff.trans ?_ (Qn.one_pair (q := q.qd) (j := j) hab)
  constructor
  · intro ⟨m, ⟨a, b, c⟩, u⟩
    exact ⟨m, ⟨a, b, keeps_eq.1 c⟩, fun n l => u n l.1 l.2.1 (keeps_eq.2 l.2.2)⟩
  · intro ⟨m, l, u⟩
    exact ⟨m, ⟨l.1, l.2.1, keeps_eq.2 l.2.2⟩, fun n a b c => u n ⟨a, b, keeps_eq.1 c⟩⟩

end

/-- The permutation of a string: the product in `S₃` of the exchanges of its letters. -/
def perm (s : List Letter) : S3 := s.foldr (fun a p => (swap a).comp p) .e

theorem perm_hp : ∀ s : List Letter, perm s = hp s
  | [] => rfl
  | a :: s => by
    show (swap a).comp (perm s) = Pm.comp (Tristar3.Bridge.tau a) (hp s)
    rw [perm_hp s, swap_eq]

/-- On `Q6` the power map is one to one at `m ≡ 1, 5` modulo six. -/
theorem power_injective {m n : Nat} (h : m = n * 6 + 1 ∨ m = n * 6 + 5) {s t : List Letter} :
    Pres Q6 (power m s) (power m t) ↔ Pres Q6 s t := by
  rw [power_sc, power_sc]
  exact q6_qeq.trans ((pow_one_three h).trans q6_qeq.symm)

/-- At `m ≡ 3` modulo six it identifies exactly the strings of one length and one permutation. -/
theorem power_three {m n : Nat} (h : m = n * 6 + 3) {s t : List Letter} :
    Pres Q6 (power m s) (power m t) ↔ perm s = perm t ∧ s.length = t.length := by
  rw [power_sc, power_sc, perm_hp, perm_hp]
  exact q6_qeq.trans (pow_heap_three h)

/-! ## One more tie: residually solvable models (Metatheorem 6.7(2)) -/

/-- The six cube relations `b a³ = a³ τ_a(b)` at three elements `X x`, `X y`, `X z` of a group. -/
def CubeRelations {α : Type} (g : Group α) (X : Letter → α) : Prop :=
  ∀ a b, g.pr [X b, X a, X a, X a] = g.pr [X a, X a, X a, X (tau a b)]

theorem cube_cla {α : Type} {g : Group α} {X : Letter → α} : CubeRelations g X ↔ Cla g X := by
  constructor
  · intro h a b
    have k := h a b
    rw [tau_eq] at k
    exact k
  · intro h a b
    rw [tau_eq]
    exact h a b

/-- **A premise whose two words have different permutations forces, where the letters stay apart, a group that is not
residually solvable.** Let `u`, `v` be strings of one length whose permutations differ. A group with the cube relations at
three elements, not all equal, at which `u` and `v` have one product, is not residually solvable. -/
theorem not_residually_solvable {α : Type} {g : Group α} {X : Letter → α} (h : CubeRelations g X) {u v : List Letter}
    (hl : u.length = v.length) (hs : perm u ≠ perm v) (e : g.pr (u.map X) = g.pr (v.map X)) (ha : X .x ≠ X .y) :
    ¬ Tristar3.Bridge.RSolv g := by
  rw [perm_hp, perm_hp] at hs
  exact apart_not_solvable (cube_cla.1 h) hl hs e ha

/-- At strings of one length, this holds exactly at the pairs whose permutations differ: these are the pairs at which every
residually solvable group with the cube relations and `u = v` makes the three elements equal. -/
theorem residually_solvable_iff {u v : List Letter} (hl : u.length = v.length) :
    perm u ≠ perm v ↔ ∀ (α : Type) (g : Group α) (X : Letter → α), CubeRelations g X → Tristar3.Bridge.RSolv g →
      g.pr (u.map X) = g.pr (v.map X) → X .x = X .y ∧ X .y = X .z := by
  rw [perm_hp, perm_hp]
  exact (solvable_iff hl).trans ⟨fun h α g X c => h α g X (cube_cla.1 c), fun h α g X c => h α g X (cube_cla.2 c)⟩

/-! ## One more tie of two words of three letters (Metatheorem 6.3(4)) -/

/-- The word `[a b c]`. -/
def word3 (a b c : Letter) : Word Letter := .tri (.letter a) (.letter b) (.letter c)

/-- The twelve laws with the premise `u ~ v` tie every two letters: the premise collapses the theory. -/
def Collapse (u v : Word Letter) : Prop := ∀ a b : Letter, Derives Twelve [(u, v)] (.letter a) (.letter b)

/-- The same over the eleven-law form. -/
def CollapseE (u v : Word Letter) : Prop := ∀ a b : Letter, Derives Eleven [(u, v)] (.letter a) (.letter b)

theorem lib_word3 (a b c : Letter) : lib (word3 a b c) = w3 a b c := by
  show Tristar3.Word.tri (lib (.letter a)) (lib (.letter b)) (lib (.letter c)) = _
  rw [lib_letter, lib_letter, lib_letter]
  rfl

theorem collapse_eq {u v : Word Letter} : CollapseE u v ↔ Tristar3.Bridge.Collapse (lib u) (lib v) := by
  constructor
  · intro h a b
    have k := derives_least.1 (h a b)
    rw [lib_letter, lib_letter] at k
    exact k
  · intro h a b
    refine derives_least.2 ?_
    rw [lib_letter, lib_letter]
    exact h a b

/-- `collapse_two` over the eleven-law form. -/
theorem collapse_two_e {u v : Word Letter} :
    CollapseE u v ↔ ∃ a b : Letter, a ≠ b ∧ Derives Eleven [(u, v)] (.letter a) (.letter b) := by
  refine collapse_eq.trans (Tristar3.Bridge.collapse_two.trans ?_)
  constructor
  · intro ⟨a, b, n, h⟩
    refine ⟨a, b, n, derives_least.2 ?_⟩
    rw [lib_letter, lib_letter]
    exact h
  · intro ⟨a, b, n, h⟩
    have k := derives_least.1 h
    rw [lib_letter, lib_letter] at k
    exact ⟨a, b, n, k⟩

/-- `collapse_three` over the eleven-law form. -/
theorem collapse_three_e (a b c d e f : Letter) :
    CollapseE (word3 a b c) (word3 d e f) ↔ perm [a, b, c] ≠ perm [d, e, f] ∧
      ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d) := by
  refine collapse_eq.trans ?_
  rw [lib_word3, lib_word3, perm_hp, perm_hp]
  exact three_iff a b c d e f

/-- `collapse_count` over the eleven-law form. -/
theorem collapse_count_e :
    (∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 243 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, perm [u.1, u.2.1, u.2.2] ≠ perm [v.1, v.2.1, v.2.2] ↔ (u, v) ∈ l ∨ (v, u) ∈ l) ∧
    ∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 240 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, CollapseE (word3 u.1 u.2.1 u.2.2) (word3 v.1 v.2.1 v.2.2) ↔ (u, v) ∈ l ∨ (v, u) ∈ l := by
  obtain ⟨l, a, b, c, d⟩ := three_pairs
  obtain ⟨l', a', b', c', d'⟩ := three_count
  refine ⟨⟨l, a, b, c, fun u v => ?_⟩, l', a', b', c', fun u v => ?_⟩
  · rw [perm_hp, perm_hp]
    exact d u v
  · refine collapse_eq.trans ?_
    rw [lib_word3, lib_word3]
    exact d' u v

/-- A word with pairs of words in front: `[a b [c d [... w]]]`. -/
def behind : List (Word Letter × Word Letter) → Word Letter → Word Letter
  | [], w => w
  | p :: l, w => .tri p.1 p.2 (behind l w)

theorem lib_behind (w : Word Letter) : ∀ l : List (Word Letter × Word Letter), lib (behind l w) = fw (libs l) (lib w)
  | [] => rfl
  | p :: l => congrArg (Tristar3.Word.tri (lib p.1) (lib p.2)) (lib_behind w l)

/-- `exceptions` over the eleven-law form. -/
theorem exceptions_e {a b d : Letter} (n : a ≠ b) (m : b ≠ d) (k : a ≠ d) (l : List (Word Letter × Word Letter)) :
    ¬ CollapseE (behind l (word3 a b a)) (behind l (word3 d b d)) := fun h => by
  have k₀ := k
  have k := collapse_eq.1 h
  rw [lib_behind, lib_behind, lib_word3, lib_word3] at k
  exact exc_front n m k₀ (libs l) k

/-! ## Reading a premise backwards (Metatheorem 6.12(2), (3)) -/

/-- A word read backwards. -/
def Word.reverse : Word Letter → Word Letter
  | .letter a => .letter a
  | .tri u c v => .tri v.reverse c.reverse u.reverse

/-- The word `x x x x y`. -/
def w₁ : Word Letter := .tri (.letter .x) (.letter .x) (word3 .x .x .y)

/-- The word `y z x x z`. -/
def w₂ : Word Letter := .tri (.letter .y) (.letter .z) (word3 .x .x .z)

theorem lib_reverse : ∀ u : Word Letter, lib u.reverse = bk (lib u)
  | .letter .x => rfl
  | .letter .y => rfl
  | .letter .z => rfl
  | .tri u c v => by
    show Tristar3.Word.tri (lib v.reverse) (lib c.reverse) (lib u.reverse) = .tri (bk (lib v)) (bk (lib c)) (bk (lib u))
    rw [lib_reverse u, lib_reverse c, lib_reverse v]

/-- `reversal_fails` over the eleven-law form. -/
theorem reversal_fails_e (l : List (Word Letter × Word Letter)) :
    ¬ Derives Eleven [((behind l w₁).reverse, (behind l w₂).reverse)] (behind l w₁) (behind l w₂) ∧
      ¬ Derives Eleven [(behind l w₁, behind l w₂)] (behind l w₁).reverse (behind l w₂).reverse := by
  have m := mirror_fails (libs l)
  constructor
  · intro h
    have k : Least11P [(lib (behind l w₁).reverse, lib (behind l w₂).reverse)] .C .B .A (lib (behind l w₁)) (lib (behind l w₂)) :=
      derives_least.1 h
    rw [lib_reverse, lib_reverse, lib_behind, lib_behind] at k
    exact m.1 k
  · intro h
    have k : Least11P [(lib (behind l w₁), lib (behind l w₂))] .C .B .A (lib (behind l w₁).reverse) (lib (behind l w₂).reverse) :=
      derives_least.1 h
    rw [lib_reverse, lib_reverse, lib_behind, lib_behind] at k
    exact m.2 k

/-! ## Coxeter relations (Metatheorem 7.4(4), (6)) -/

/-- In `Q6`, the Coxeter relations of two joined nodes, the sixth power read as the unit: each string has its square a power
of `x⁶`, and `r s r = s r s` up to powers of `x⁶` that make the lengths equal. The strings have length three modulo six. -/
def Joined (r s : List Letter) : Prop :=
  Pres Q6 (r ++ r) (List.replicate (r.length + r.length) .x) ∧
    Pres Q6 (s ++ s) (List.replicate (s.length + s.length) .x) ∧
    Pres Q6 (r ++ (s ++ (r ++ List.replicate (s.length + 3) .x))) (s ++ (r ++ (s ++ List.replicate (r.length + 3) .x)))

/-- A string of an even number of letters in front of a word. -/
def row : List Letter → Word Letter → Word Letter
  | [], w => w
  | [_], w => w
  | a :: b :: s, w => .tri (.letter a) (.letter b) (row s w)

/-- The tie that makes two strings commute. -/
def commute (r s : List Letter) : Word Letter × Word Letter := (row (r ++ s) (.letter .x), row (s ++ r) (.letter .x))

/-- The outer nodes of a tree `D4` with the centre `x³`: `y³`, `x² y³ x⁴`, `x⁴ y³ x²`. -/
def arm : Letter → List Letter
  | .x => [.y, .y, .y]
  | .y => [.x, .x, .y, .y, .y, .x, .x, .x, .x]
  | .z => [.x, .x, .x, .x, .y, .y, .y, .x, .x]

theorem joined_link {r s : List Letter} (h : Link r s) : Joined r s := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨q6_qeq.2 ?_, q6_qeq.2 ?_, q6_qeq.2 ?_⟩
  · rw [rep_rp]; exact a
  · rw [rep_rp]; exact b
  · rw [rep_rp, rep_rp]; exact c

theorem lib_row (w : Word Letter) : ∀ s : List Letter, lib (row s w) = Tristar3.Bridge.row s (lib w)
  | [] => rfl
  | [_] => rfl
  | a :: b :: s => by
    show Tristar3.Word.tri (lib (.letter a)) (lib (.letter b)) (lib (row s w)) = .tri (ltr a) (ltr b) (Tristar3.Bridge.row s (lib w))
    rw [lib_letter, lib_letter, lib_row w s]

theorem lib_commute (r s : List Letter) : lib2 (commute r s) = cmm r s := by
  show (lib (row (r ++ s) (.letter .x)), lib (row (s ++ r) (.letter .x))) = _
  rw [lib_row, lib_row]
  rfl

theorem apart_of {p q r : Word Letter × Word Letter} {a b : Letter}
    (h : ¬ Least11P [lib2 p, lib2 q, lib2 r] .C .B .A (ltr a) (ltr b)) :
    ¬ Derives Eleven [p, q, r] (.letter a) (.letter b) := fun k => by
  have k' : Least11P [lib2 p, lib2 q, lib2 r] .C .B .A (lib (.letter a)) (lib (.letter b)) := derives_least.1 k
  rw [lib_letter, lib_letter] at k'
  exact h k'

/-- `coxeter_D4` over the eleven-law form. -/
theorem coxeter_D4_e : (∀ a, Joined [.x, .x, .x] (arm a)) ∧ ∀ a b : Letter, a ≠ b →
    ¬ Derives Eleven [commute (arm .x) (arm .y), commute (arm .x) (arm .z), commute (arm .y) (arm .z)]
      (.letter a) (.letter b) := by
  have e : ∀ a, arm a = Tristar3.Bridge.arm a := fun a => by cases a <;> rfl
  refine ⟨fun a => ?_, fun a b n => apart_of ?_⟩
  · rw [e]
    exact joined_link (d4_links a)
  · rw [lib_commute, lib_commute, lib_commute]
    exact d4_apart n

/-- The nodes of a tree `A4`, in order: `y³`, `x³`, `x² z³ x⁴`, `x² z² y³ z⁴ x⁴`. -/
def node : Nat → List Letter
  | 0 => [.y, .y, .y]
  | 1 => [.x, .x, .x]
  | 2 => [.x, .x, .z, .z, .z, .x, .x, .x, .x]
  | _ => [.x, .x, .z, .z, .y, .y, .y, .z, .z, .z, .z, .x, .x, .x, .x]

/-- `coxeter_A4` over the eleven-law form. -/
theorem coxeter_A4_e : (Joined (node 0) (node 1) ∧ Joined (node 1) (node 2) ∧ Joined (node 2) (node 3)) ∧
    ∀ a b : Letter, a ≠ b →
      ¬ Derives Eleven [commute (node 0) (node 2), commute (node 0) (node 3), commute (node 1) (node 3)]
        (.letter a) (.letter b) :=
  ⟨⟨joined_link a4_links.1, joined_link a4_links.2.1, joined_link a4_links.2.2⟩, fun a b n => apart_of (by
    rw [lib_commute, lib_commute, lib_commute]
    exact a4_apart n)⟩

/-! ## What the laws derive holds at any words ((M2) of Section 3)

Here the words are any type `W`, with any operation `tri` and any relation `K`; the laws are hypotheses, and `X` gives the
three words at which the clauses are read. -/

/-- The value of a word at three words `X x`, `X y`, `X z` of any type `W` with a ternary operation. -/
def Word.at {W : Type} (tri : W → W → W → W) (X : Letter → W) : Word Letter → W
  | .letter a => X a
  | .tri u c v => tri (u.at tri X) (c.at tri X) (v.at tri X)

theorem at_words : ∀ u : Word Letter, u.at Word.tri Word.letter = u
  | .letter _ => rfl
  | .tri u c v => by
    show Word.tri (u.at Word.tri Word.letter) (c.at Word.tri Word.letter) (v.at Word.tri Word.letter) = _
    rw [at_words u, at_words c, at_words v]

/-- The rules at three words give the rules for the values of the words over the letters. -/
theorem ElevenLaws.words_at {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop} (h : ElevenLaws tri X K) :
    Eleven fun u v => K (u.at tri X) (v.at tri X) where
  compat _ _ _ _ p := h.compat _ _ _ _ p
  cancel_left _ _ _ _ p := h.cancel_left _ _ _ _ p
  cancel_right _ _ _ _ p := h.cancel_right _ _ _ _ p
  euclid _ _ _ p q := h.euclid _ _ _ p q
  assoc _ _ _ _ _ := h.assoc _ _ _ _ _
  clause a b n := h.clause a b n

/-- `derives_at` over the eleven-law form. -/
theorem derives_at_e {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Eleven P u v ↔ ∀ (W : Type) (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop), ElevenLaws tri X K →
      (∀ p : Word Letter × Word Letter, p ∈ P → K (p.1.at tri X) (p.2.at tri X)) → K (u.at tri X) (v.at tri X) := by
  constructor
  · intro d W tri X K h p
    exact d (fun u v => K (u.at tri X) (v.at tri X)) (h.words_at) p
  · intro d K h p
    have k := d (Word Letter) Word.tri Word.letter K h (fun q m => by
      rw [at_words, at_words]
      exact p q m)
    rw [at_words, at_words] at k
    exact k

/-! ## The presentations (Metatheorem 2.6(1), (2), in part), over the words of the three letters -/

/-- Three clauses of a rotation of the letters: each is that of `(a, rot a)`, or each is that of `(rot a, a)`. -/
def Cyclic (p q r : Letter × Letter) : Prop :=
  (p.2 = rot p.1 ∧ q.2 = rot q.1 ∧ r.2 = rot r.1) ∨ (p.1 = rot p.2 ∧ q.1 = rot q.2 ∧ r.1 = rot r.2)

/-- The cube clause of `p`, as a pair of words. -/
def clause (p : Letter × Letter) : Word Letter × Word Letter := (lhs Word.tri Word.letter p, rhs Word.tri Word.letter p)

/-- What the core derives from premises is the least relation of the library. -/
theorem derives_five {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives (ElevenCore Word.tri) P u v ↔ Least5P (libs P) (lib u) (lib v) := by
  constructor
  · intro h K c f b m n p
    exact h (fun u v => K (lib u) (lib v)) ⟨fun _ _ _ _ h => c _ _ _ _ h, fun _ _ _ _ h => f _ _ _ _ h,
      fun _ _ _ _ h => b _ _ _ _ h, fun _ _ _ h k => m _ _ _ h k, fun _ _ _ _ _ => n _ _ _ _ _⟩
      (fun r hr => p _ (mem_libs hr))
  · intro h K r p
    have k : K (unl (lib u)) (unl (lib v)) := h (fun u v => K (unl u) (unl v)) (fun _ _ _ _ h => r.compat _ _ _ _ h)
      (fun _ _ _ _ h => r.cancel_left _ _ _ _ h) (fun _ _ _ _ h => r.cancel_right _ _ _ _ h)
      (fun _ _ _ h k => r.euclid _ _ _ h k) (fun _ _ _ _ _ => r.assoc _ _ _ _ _) (fun s hs => by
        obtain ⟨t, m, e⟩ := of_mem_libs hs
        rw [e]
        show K (unl (lib t.1)) (unl (lib t.2))
        rw [unl_lib, unl_lib]
        exact p t m)
    rw [unl_lib, unl_lib] at k
    exact k

theorem lib_clause (p : Letter × Letter) : lib2 (clause p) = clw p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> rfl

theorem lib_lhs (p : Letter × Letter) : lib (clause p).1 = (clw p).1 := congrArg Prod.fst (lib_clause p)
theorem lib_rhs (p : Letter × Letter) : lib (clause p).2 = (clw p).2 := congrArg Prod.snd (lib_clause p)

/-- `rotation_alone` over the eleven-law form. -/
theorem rotation_alone_e {a b : Letter} (n : a ≠ b) :
    (Derives (ElevenCore Word.tri) [clause (.x, .z), clause (.y, .x), clause (.z, .y)] (clause (a, b)).1 (clause (a, b)).2 →
        b = rot a) ∧
      (Derives (ElevenCore Word.tri) [clause (.x, .y), clause (.y, .z), clause (.z, .x)] (clause (a, b)).1 (clause (a, b)).2 →
        a = rot b) := by
  have g := cyclic_alone n
  rw [rot_eq, rot_eq]
  refine ⟨fun h => g.1 ?_, fun h => g.2 ?_⟩
  · have k := derives_five.1 h
    rw [lib_lhs, lib_rhs] at k
    exact k
  · have k := derives_five.1 h
    rw [lib_lhs, lib_rhs] at k
    exact k

/-- `two_clauses` over the eleven-law form. -/
theorem two_clauses_e {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) (rp : r ≠ p)
    (rq : r ≠ q) (n : ¬ Cyclic p q r) :
    ¬ Derives (ElevenCore Word.tri) [clause p, clause q] (clause r).1 (clause r).2 := fun h => by
  have k : Least5P [lib2 (clause p), lib2 (clause q)] (lib (clause r).1) (lib (clause r).2) := derives_five.1 h
  rw [lib_clause, lib_clause, lib_lhs, lib_rhs] at k
  refine clause_alone hp hq hr rp rq (fun e => n (.inl ?_)) (fun e => n (.inr ?_)) k
  · rw [rot_eq, rot_eq, rot_eq]; exact e
  · rw [rot_eq, rot_eq, rot_eq]; exact e


/-! ## The twelve laws

The theorems above are proved over the eleven-law form of the prelude. Here the two forms are shown to hold of the same
relations, the core of each derived from the other's, and each theorem of `Challenge` that names the laws follows. -/

section
variable {W : Type} {tri : W → W → W → W} {K : W → W → Prop}

/-- The eleven-law form's core from the twelve's: left and right cancellation through the two links, the meet from
symmetry and transitivity. -/
theorem Core.eleven (h : Core tri K) : ElevenCore tri K where
  compat := h.pushM
  cancel_left a b u v h1 := h.pullM (tri a a b) a u v (h.trans _ _ _ (h.nest a a b u a)
    (h.trans _ _ _ (h.pushM _ _ a a h1) (h.sym _ _ (h.nest a a b v a))))
  cancel_right a b u v h1 := h.pullM b (tri a b b) u v (h.trans _ _ _ (h.sym _ _ (h.tsen b u a b b))
    (h.trans _ _ _ (h.pushM _ _ b b h1) (h.tsen b v a b b)))
  euclid _ _ _ h1 h2 := h.trans _ _ _ h1 (h.sym _ _ h2)
  assoc := h.nest

/-- The twelve's core from the eleven-law form's (`meta/base/Twelve.lean`). -/
theorem ElevenCore.core (h : ElevenCore tri K) : Core tri K where
  pushM := h.compat
  pullM := Tristar3.Meta.pullM_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc
  sym := Tristar3.Meta.sym_of h.cancel_left h.euclid h.assoc
  nest := h.assoc
  tsen := Tristar3.Meta.tsen_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc
  trans := Tristar3.Meta.trans_of h.cancel_left h.euclid h.assoc

end

/-- **The two forms of the prelude hold of the same relations** (Definition 2.4 and the derivations after it). At any three
words of any type, a relation holds the twelve laws exactly when it holds the eleven. -/
theorem twelve_eleven {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop} :
    Laws tri X K ↔ ElevenLaws tri X K :=
  ⟨fun h => { h.toCore.eleven with clause := h.clause }, fun h => { h.toElevenCore.core with clause := h.clause }⟩

theorem derives_twelve {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Twelve P u v ↔ Derives Eleven P u v :=
  ⟨fun d K h p => d K (twelve_eleven.2 h) p, fun d K h p => d K (twelve_eleven.1 h) p⟩

theorem derives_core {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives (Core Word.tri) P u v ↔ Derives (ElevenCore Word.tri) P u v :=
  ⟨fun d K h p => d K h.core p, fun d K h p => d K h.eleven p⟩

theorem derives_rules {X : Type} {q : Quandle X} {j : Nat} {P : List (Word X × Word X)} {u v : Word X} :
    Derives (Rules q j) P u v ↔ Derives (Rules5 q j) P u v :=
  ⟨fun d K h p => d K { h.toElevenCore.core with clause := h.clause, power := h.power } p,
    fun d K h p => d K { h.toCore.eleven with clause := h.clause, power := h.power } p⟩

theorem collapse_iff {u v : Word Letter} : Collapse u v ↔ CollapseE u v :=
  ⟨fun h a b => derives_twelve.1 (h a b), fun h a b => derives_twelve.2 (h a b)⟩

section
variable {X : Type} [DecidableEq X]

/-- **One invariant decides the rules** (Metatheorem 4.3(1), (4)). Over any involutory quandle and at any odd exponent, the rules
derive a tie of two words exactly when the invariant agrees at their strings. -/
theorem quandle_invariant {q : Quandle X} {j : Nat} {u v : Word X} :
    Derives (Rules q j) [] u v ↔ SameInvariant q j u.str v.str := derives_rules.trans quandle_invariant_e

end

/-- **The classes of the prelude** (Metatheorem 4.4(1)). The twelve laws derive a tie of two words exactly when their
strings are equal in `Q6`. -/
theorem word_problem {u v : Word Letter} : Derives Twelve [] u v ↔ Pres Q6 u.str v.str := derives_twelve.trans word_problem_e

/-- The twelve laws tie no two letters, so they do not collapse (Metatheorem 2.6(3)). -/
theorem letters_apart {a b : Letter} (h : a ≠ b) : ¬ Derives Twelve [] (.letter a) (.letter b) := fun k => letters_apart_e h (derives_twelve.1 k)

/-- **Premises** (Metatheorem 4.6(2)). The twelve laws with finitely many premises derive a tie of two words exactly when
their strings are equal in the group of `Q6` with the premises as further relations. -/
theorem premises {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Twelve P u v ↔ Pres (GroupRel P) (pos u.str) (pos v.str) := derives_twelve.trans premises_e

/-- **Models on the words** (Metatheorem 4.6(1)). A relation that holds the twelve laws ties two words exactly when they are
equal in the group of `Q6` with finitely many pairs that it ties as further relations. -/
theorem models {K : Word Letter → Word Letter → Prop} (h : Twelve K) (u v : Word Letter) :
    K u v ↔ ∃ P : List (Word Letter × Word Letter),
      (∀ p : Word Letter × Word Letter, p ∈ P → K p.1 p.2) ∧ Pres (GroupRel P) (pos u.str) (pos v.str) := models_e (twelve_eleven.1 h) u v

section
variable {X : Type} [DecidableEq X]

/-- Every odd power map carries derived ties to derived ties: what the rules derive, they derive again with each letter
replaced by its `(2i+1)`-th power. -/
theorem power_level {q : Quandle X} {j : Nat} (i : Nat) {u v : Word X} (h : Derives (Rules q j) [] u v) :
    Derives (Rules q j) [] (u.power i) (v.power i) := derives_rules.2 (power_level_e i (derives_rules.1 h))

end

/-- A premise that ties two different letters ties them all. -/
theorem collapse_two {u v : Word Letter} :
    Collapse u v ↔ ∃ a b : Letter, a ≠ b ∧ Derives Twelve [(u, v)] (.letter a) (.letter b) :=
  collapse_iff.trans (collapse_two_e.trans
    ⟨fun ⟨a, b, n, d⟩ => ⟨a, b, n, derives_twelve.2 d⟩, fun ⟨a, b, n, d⟩ => ⟨a, b, n, derives_twelve.1 d⟩⟩)

/-- **The premises of three letters.** `[a b c] ~ [d e f]` collapses the theory exactly when the permutations of the
two words differ and they are not `[a b a]` and `[d b d]` at three different letters `a`, `b`, `d`. -/
theorem collapse_three (a b c d e f : Letter) :
    Collapse (word3 a b c) (word3 d e f) ↔ perm [a, b, c] ≠ perm [d, e, f] ∧
      ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d) := collapse_iff.trans (collapse_three_e a b c d e f)

/-- Their number. Of the unordered pairs of words of three letters, 243 have different permutations, and 240 collapse the theory:
the list of each. -/
theorem collapse_count :
    (∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 243 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, perm [u.1, u.2.1, u.2.2] ≠ perm [v.1, v.2.1, v.2.2] ↔ (u, v) ∈ l ∨ (v, u) ∈ l) ∧
    ∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 240 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, Collapse (word3 u.1 u.2.1 u.2.2) (word3 v.1 v.2.1 v.2.2) ↔ (u, v) ∈ l ∨ (v, u) ∈ l := by
  obtain ⟨h1, l, hl, hn, ha, hc⟩ := collapse_count_e
  exact ⟨h1, l, hl, hn, ha, fun u v => collapse_iff.trans (hc u v)⟩

/-- The three exceptions `[a b a] ~ [d b d]` collapse the theory behind no pairs of words. -/
theorem exceptions {a b d : Letter} (n : a ≠ b) (m : b ≠ d) (k : a ≠ d) (l : List (Word Letter × Word Letter)) :
    ¬ Collapse (behind l (word3 a b a)) (behind l (word3 d b d)) := fun h => exceptions_e n m k l (collapse_iff.1 h)

/-- **A premise read backwards is not derived**, at every odd length from five on: behind any pairs of words `l`, neither
the tie of `l x x x x y` and `l y z x x z` nor the tie of their reversals gives the other. -/
theorem reversal_fails (l : List (Word Letter × Word Letter)) :
    ¬ Derives Twelve [((behind l w₁).reverse, (behind l w₂).reverse)] (behind l w₁) (behind l w₂) ∧
      ¬ Derives Twelve [(behind l w₁, behind l w₂)] (behind l w₁).reverse (behind l w₂).reverse :=
  ⟨fun d => (reversal_fails_e l).1 (derives_twelve.1 d), fun d => (reversal_fails_e l).2 (derives_twelve.1 d)⟩

/-- **The tree `D4`.** The relations of its edges hold in `Q6`, and with the commuting of its outer nodes as three premises
the twelve laws tie no two letters. -/
theorem coxeter_D4 : (∀ a, Joined [.x, .x, .x] (arm a)) ∧ ∀ a b : Letter, a ≠ b →
    ¬ Derives Twelve [commute (arm .x) (arm .y), commute (arm .x) (arm .z), commute (arm .y) (arm .z)]
      (.letter a) (.letter b) := ⟨coxeter_D4_e.1, fun a b n d => coxeter_D4_e.2 a b n (derives_twelve.1 d)⟩

/-- **The tree `A4`.** The relations of its edges hold in `Q6`, and with the commuting of the nodes that are not joined as
three premises the twelve laws tie no two letters. -/
theorem coxeter_A4 : (Joined (node 0) (node 1) ∧ Joined (node 1) (node 2) ∧ Joined (node 2) (node 3)) ∧
    ∀ a b : Letter, a ≠ b →
      ¬ Derives Twelve [commute (node 0) (node 2), commute (node 0) (node 3), commute (node 1) (node 3)]
        (.letter a) (.letter b) := ⟨coxeter_A4_e.1, fun a b n d => coxeter_A4_e.2 a b n (derives_twelve.1 d)⟩

/-- **What the laws derive holds at any words.** The twelve laws derive `u ~ v` from the premises `P` exactly when the tie
holds at every three words, of any type, that hold the laws and the premises. -/
theorem derives_at {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Twelve P u v ↔ ∀ (W : Type) (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop), Laws tri X K →
      (∀ p : Word Letter × Word Letter, p ∈ P → K (p.1.at tri X) (p.2.at tri X)) → K (u.at tri X) (v.at tri X) :=
  derives_twelve.trans (derives_at_e.trans ⟨fun d W tri X K h p => d W tri X K (twelve_eleven.1 h) p,
    fun d W tri X K h p => d W tri X K (twelve_eleven.2 h) p⟩)

/-- **The premises of three letters at any words** (Metatheorem 6.3(4)). At any three words of any type that hold the twelve
laws, each of the 240 premises of `collapse_three` ties every two of the three words. -/
theorem collapse_words {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop} (h : Laws tri X K)
    {a b c d e f : Letter} (n : perm [a, b, c] ≠ perm [d, e, f])
    (m : ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d)) (k : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f)))
    (g g' : Letter) : K (X g) (X g') := by
  have col := (collapse_three a b c d e f).2 ⟨n, m⟩
  refine derives_at.1 (col g g') W tri X K h ?_
  intro p hp
  cases hp with
  | head => exact k
  | tail _ h' => nomatch h'

/-- With the core, the three clauses of a rotation of the letters give no other clause. -/
theorem rotation_alone {a b : Letter} (n : a ≠ b) :
    (Derives (Core Word.tri) [clause (.x, .z), clause (.y, .x), clause (.z, .y)] (clause (a, b)).1 (clause (a, b)).2 →
        b = rot a) ∧
      (Derives (Core Word.tri) [clause (.x, .y), clause (.y, .z), clause (.z, .x)] (clause (a, b)).1 (clause (a, b)).2 →
        a = rot b) :=
  ⟨fun h => (rotation_alone_e n).1 (derives_core.1 h), fun h => (rotation_alone_e n).2 (derives_core.1 h)⟩

/-- With the core, two clauses give no third one that is not with them in a rotation. So each of the three clauses of
a non-cyclic triple is needed (Derived rule 2.5(2)). -/
theorem two_clauses {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) (rp : r ≠ p)
    (rq : r ≠ q) (n : ¬ Cyclic p q r) :
    ¬ Derives (Core Word.tri) [clause p, clause q] (clause r).1 (clause r).2 := fun h => two_clauses_e hp hq hr rp rq n (derives_core.1 h)

/-! ## What the laws give at any three words (Definition 2.4; Derived rules 2.5, 3.2 and 3.5 to 3.7; Theorem 5.19)

Here the words are again any type `W`, with any operation `tri` and any relation `K`, and `X` gives the three words. The
theorems hold at every relation that holds the laws they take; the first two take the core alone.

A pair of words `p q` in front of a word is a prefix. Two prefixes that agree in front of one word agree in front of every
word, behind every word and between any two, so a tie of strings is rewritten one prefix at a time. -/

/-- The word `a^(2i+1)`: `a` behind `i` pairs `a a`. -/
def oddPower {W : Type} (tri : W → W → W → W) (a : W) : Nat → W
  | 0 => a
  | i + 1 => tri a a (oddPower tri a i)

/-- The prefixes `p q` and `r s` agree in front of every word. -/
def Front {W : Type} (tri : W → W → W → W) (K : W → W → Prop) (p q r s : W) : Prop := ∀ w, K (tri p q w) (tri r s w)

section
variable {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop}

theorem Core.refl (h : Core tri K) (d : W) : K d d :=
  h.pullM (tri d d d) d d d (h.trans _ _ _ (h.nest d d d d d) (h.sym _ _ (h.nest d d d d d)))

/-- The bracket moved from the first place to the last. -/
theorem Core.glue (h : Core tri K) (a b l d e : W) : K (tri (tri a b l) d e) (tri a b (tri l d e)) :=
  h.trans _ _ _ (h.nest a b l d e) (h.tsen a b l d e)

theorem Core.pushF (h : Core tri K) (a b : W) {u v : W} (k : K u v) : K (tri a b u) (tri a b v) :=
  h.eleven.cancel_right a a _ _ (h.trans _ _ _ (h.nest a b u a a) (h.trans _ _ _
    (h.pushM _ _ a a (h.pushM _ _ b a k)) (h.sym _ _ (h.nest a b v a a))))

theorem Core.pushB (h : Core tri K) (a b : W) {u v : W} (k : K u v) : K (tri u a b) (tri v a b) :=
  h.pullM b b _ _ (h.trans _ _ _ (h.tsen b u a b b) (h.trans _ _ _ (h.pushM _ _ b (tri a b b) k)
    (h.sym _ _ (h.tsen b v a b b))))

/-- Prefixes that agree in front of one word agree behind every word. -/
theorem Core.behind (h : Core tri K) {p q r s w : W} (k : K (tri p q w) (tri r s w)) (V : W) :
    K (tri V p q) (tri V r s) :=
  h.pullM V w _ _ (h.trans _ _ _ (h.tsen V V p q w) (h.trans _ _ _ (h.pushF V V k) (h.sym _ _ (h.tsen V V r s w))))

/-- Prefixes that agree in front of one word agree in front of every word. -/
theorem Core.every (h : Core tri K) {p q r s w : W} (k : K (tri p q w) (tri r s w)) : Front tri K p q r s := fun V =>
  h.pullM V V _ _ (h.trans _ _ _ (h.sym _ _ (h.nest V p q V V)) (h.trans _ _ _ (h.pushB V V (h.behind k V))
    (h.nest V r s V V)))

/-- Prefixes that agree in front of a word agree between two words. -/
theorem Core.mid (h : Core tri K) {p q r s : W} (k : Front tri K p q r s) (a y w : W) :
    K (tri a p (tri q y w)) (tri a r (tri s y w)) :=
  h.trans _ _ _ (h.sym _ _ (h.glue a p q y w)) (h.trans _ _ _ (h.pushB y w (h.behind (k w) a)) (h.glue a r s y w))

/-- One word is cancelled in front of two. -/
theorem Core.off (h : Core tri K) {a p q r s w : W} (k : K (tri a p (tri q w w)) (tri a r (tri s w w))) :
    Front tri K p q r s :=
  h.every (h.pullM a w _ _ (h.trans _ _ _ (h.tsen a p q w w) (h.trans _ _ _ k (h.sym _ _ (h.tsen a r s w w)))))

/-- A word passes its cube. -/
theorem Core.own (h : Core tri K) (a : W) : Front tri K a (tri a a a) (tri a a a) a := fun w => h.sym _ _ (h.nest a a a a w)

/-- What carries `c` to `b` carries the cube of `c` to that of `b`. -/
theorem Core.cube (h : Core tri K) {t b c : W} (k : Front tri K b t t c) :
    Front tri K (tri b b b) t t (tri c c c) := fun w =>
  h.trans _ _ _ (h.glue b b b t w) (h.trans _ _ _ (h.pushF b b (k w)) (h.trans _ _ _ (h.mid k b c w)
    (h.trans _ _ _ (k (tri c c w)) (h.sym _ _ (h.tsen t c c c w)))))

/-- **The sixth powers** ((C3) of Derived rule 3.2), at three words `A`, `B`, `C` with `B A ~ A C`, `A B ~ B C` and
`A C ~ C B`. -/
theorem Core.laps (h : Core tri K) {A B C : W} (h1 : Front tri K B A A C) (h2 : Front tri K A B B C)
    (h3 : Front tri K A C C B) : Front tri K A A B B :=
  h.every (w := tri C A A) (h.trans _ _ _ (h.mid h3 A A A) (h.trans _ _ _ (h.sym _ _ (h1 (tri B A A))) (h.mid h2 B A A)))

/-- With the sixth powers of two words equal, a carrier carries back: if `t³` carries `c` to `b` and `t⁶ ~ b⁶`, then it
carries `b` to `c`. -/
theorem Core.back (h : Core tri K) {t b c : W} (k : Front tri K b t t c)
    (l : Front tri K t t (tri b b b) (tri b b b)) : Front tri K c t t b :=
  h.off (a := t) (w := t) (h.trans _ _ _ (h.sym _ _ (k (tri t t t))) (h.trans _ _ _ (h.mid l b t t) (h.trans _ _ _
    (h.own b (tri (tri b b b) t t)) (h.trans _ _ _ (h.mid (h.own b) (tri b b b) t t) (h.sym _ _ (l (tri b t t)))))))

/-- From one clause at each of three words, not those of a rotation, the other three. -/
theorem Core.pivots (h : Core tri K) {a b c : W} (h1 : Front tri K b (tri a a a) (tri a a a) c)
    (h2 : Front tri K a (tri b b b) (tri b b b) c) (h3 : Front tri K a (tri c c c) (tri c c c) b) :
    Front tri K c (tri a a a) (tri a a a) b ∧ Front tri K c (tri b b b) (tri b b b) a ∧
      Front tri K b (tri c c c) (tri c c c) a := by
  have k1 := h.cube h1
  have k2 := h.cube h2
  have k3 := h.cube h3
  have ab := h.laps k1 k2 k3
  have ba : Front tri K (tri b b b) (tri b b b) (tri a a a) (tri a a a) := fun w => h.sym _ _ (ab w)
  have ac : Front tri K (tri c c c) (tri c c c) (tri a a a) (tri a a a) :=
    h.off (a := tri a a a) (w := a) (h.trans _ _ _ (h.sym _ _ (k1 (tri (tri c c c) a a))) (h.trans _ _ _
      (h.mid k3 (tri b b b) a a) (h.trans _ _ _ (h.sym _ _ (k2 (tri (tri b b b) a a))) (h.mid ba (tri a a a) a a))))
  exact ⟨h.back h1 ab, h.back h2 ba, h.back h3 ac⟩

/-- From the two clauses at `a` and one at `b`, one at `c`. -/
theorem Core.carry (h : Core tri K) {a b c : W} (h1 : Front tri K b (tri a a a) (tri a a a) c)
    (h2 : Front tri K c (tri a a a) (tri a a a) b) (h3 : Front tri K a (tri b b b) (tri b b b) c) :
    Front tri K a (tri c c c) (tri c c c) b :=
  h.every (w := tri (tri a a a) a a) (h.trans _ _ _ (h.mid (h.cube h2) a a a) (h.trans _ _ _
    (h.own a (tri (tri b b b) a a)) (h.trans _ _ _ (h.mid h3 (tri a a a) a a) (h.trans _ _ _
      (h.sym _ _ (h.cube h2 (tri c a a))) (h.sym _ _ (h.mid h1 (tri c c c) a a))))))

/-- From the two clauses at `a` and the other one at `b`, the other one at `c`. -/
theorem Core.carry' (h : Core tri K) {a b c : W} (h1 : Front tri K b (tri a a a) (tri a a a) c)
    (h2 : Front tri K c (tri a a a) (tri a a a) b) (h3 : Front tri K c (tri b b b) (tri b b b) a) :
    Front tri K b (tri c c c) (tri c c c) a :=
  h.every (w := tri (tri a a a) a a) (h.trans _ _ _ (h.mid (h.cube h2) b a a) (h.trans _ _ _
    (h1 (tri (tri b b b) a a)) (h.trans _ _ _ (h.mid h3 (tri a a a) a a) (h.trans _ _ _
      (h.sym _ _ (h.cube h2 (tri a a a))) (h.sym _ _ (h.mid (h.own a) (tri c c c) a a))))))

/-! The three letters. -/

theorem tau_comm (a b : Letter) : tau b a = tau a b := by cases a <;> cases b <;> rfl
theorem tau_left (a b : Letter) : tau (tau a b) a = b := by cases a <;> cases b <;> rfl
theorem tau_right (a b : Letter) : tau (tau a b) b = a := by cases a <;> cases b <;> rfl
theorem tau_twice (a b : Letter) : tau a (tau a b) = b := by cases a <;> cases b <;> rfl
theorem tau_third (a b : Letter) : tau b (tau a b) = a := by cases a <;> cases b <;> rfl

/-- The clause of `(a, b)`, in front of every word: the cube of `X a` carries `X (tau a b)` to `X b`. -/
def Clause (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop) (a b : Letter) : Prop :=
  Front tri K (X b) (tri (X a) (X a) (X a)) (tri (X a) (X a) (X a)) (X (tau a b))

/-- The clause as a closed tie at its pivot and in front of every word. -/
theorem Core.clause_iff (h : Core tri K) {p : Letter × Letter} : K (lhs tri X p) (rhs tri X p) ↔ Clause tri X K p.1 p.2 :=
  ⟨fun k => h.every (w := X p.1) (h.trans _ _ _ (h.tsen _ _ _ _ _) (h.trans _ _ _ k (h.sym _ _ (h.glue _ _ _ _ _)))),
    fun k => h.trans _ _ _ (h.sym _ _ (h.tsen _ _ _ _ _)) (h.trans _ _ _ (k (X p.1)) (h.glue _ _ _ _ _))⟩

def same : Letter → Letter → Bool
  | .x, .x => true | .y, .y => true | .z, .z => true
  | .x, .y => false | .x, .z => false | .y, .x => false | .y, .z => false | .z, .x => false | .z, .y => false

theorem same_eq {a b : Letter} (e : same a b = true) : a = b := by
  cases a <;> cases b <;> cases e <;> rfl

theorem same_refl (a : Letter) : same a a = true := by cases a <;> rfl

/-- Whether two letters are one is decided. -/
def letterEq (a b : Letter) : Decidable (a = b) :=
  match e : same a b with
  | true => .isTrue (same_eq e)
  | false => .isFalse fun k => by
    rw [k, same_refl] at e
    exact nomatch e

theorem and_true {a b : Bool} (e : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases e <;> exact ⟨rfl, rfl⟩

theorem or_true : ∀ {a b : Bool}, (a || b) = true → a = true ∨ b = true
  | true, _, _ => .inl rfl
  | false, _, e => .inr e

/-- Two pairs of letters are one. -/
def both (p q : Letter × Letter) : Bool := same p.1 q.1 && same p.2 q.2

theorem both_eq {p q : Letter × Letter} (e : both p q = true) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have k := and_true e
  have k1 : a = c := same_eq k.1
  have k2 : b = d := same_eq k.2
  rw [k1, k2]

/-- One of three pairs is `s`. -/
def among (p q r s : Letter × Letter) : Bool := both p s || (both q s || both r s)

theorem of_among {C : Letter → Letter → Prop} {p q r s : Letter × Letter} (hp : C p.1 p.2) (hq : C q.1 q.2)
    (hr : C r.1 r.2) (e : among p q r s = true) : C s.1 s.2 := by
  cases or_true e with
  | inl e => rw [← both_eq e]; exact hp
  | inr e => cases or_true e with
    | inl e => rw [← both_eq e]; exact hq
    | inr e => rw [← both_eq e]; exact hr

/-- Each pair of two different letters is one of the six that `a ≠ b` give. -/
theorem six_pairs (a b s t : Letter) : (same a b || (same s t || (among (a, b) (b, a) (tau a b, a) (s, t) ||
    among (a, tau a b) (b, tau a b) (tau a b, b) (s, t)))) = true := by
  cases a <;> cases b <;> cases s <;> cases t <;> rfl

/-- One clause at each letter, not those of a rotation, give the six. -/
theorem Core.of_pivots (h : Core tri K) {a b : Letter} (n : a ≠ b) (h1 : Clause tri X K a b) (h2 : Clause tri X K b a)
    (h3 : Clause tri X K (tau a b) a) {s t : Letter} (m : s ≠ t) : Clause tri X K s t := by
  have k2 : Front tri K _ _ _ (X (tau b a)) := h2
  have k3 : Front tri K _ _ _ (X (tau (tau a b) a)) := h3
  rw [tau_comm] at k2
  rw [tau_left] at k3
  obtain ⟨k4, k5, k6⟩ := h.pivots h1 k2 k3
  have h4 : Clause tri X K a (tau a b) := by
    show Front tri K _ _ _ (X (tau a (tau a b)))
    rw [tau_twice]; exact k4
  have h5 : Clause tri X K b (tau a b) := by
    show Front tri K _ _ _ (X (tau b (tau a b)))
    rw [tau_third]; exact k5
  have h6 : Clause tri X K (tau a b) b := by
    show Front tri K _ _ _ (X (tau (tau a b) b))
    rw [tau_right]; exact k6
  cases or_true (six_pairs a b s t) with
  | inl e => exact absurd (same_eq e) n
  | inr e => cases or_true e with
    | inl e => exact absurd (same_eq e) m
    | inr e => cases or_true e with
      | inl e =>
        exact of_among (C := Clause tri X K) (p := (a, b)) (q := (b, a)) (r := (tau a b, a)) (s := (s, t)) h1 h2 h3 e
      | inr e =>
        exact of_among (C := Clause tri X K) (p := (a, tau a b)) (q := (b, tau a b)) (r := (tau a b, b)) (s := (s, t))
          h4 h5 h6 e

/-- The two clauses at a letter and one at another give the six. -/
theorem Core.of_two (h : Core tri K) {a b : Letter} (n : a ≠ b) (h1 : Clause tri X K a b)
    (h2 : Clause tri X K a (tau a b)) (h3 : Clause tri X K b a ∨ Clause tri X K b (tau a b)) {s t : Letter} (m : s ≠ t) :
    Clause tri X K s t := by
  have k2 : Front tri K _ _ _ (X (tau a (tau a b))) := h2
  rw [tau_twice] at k2
  cases h3 with
  | inl h3 =>
    have k3 : Front tri K _ _ _ (X (tau b a)) := h3
    rw [tau_comm] at k3
    have k4 := h.carry h1 k2 k3
    refine h.of_pivots n h1 h3 ?_ m
    show Front tri K _ _ _ (X (tau (tau a b) a))
    rw [tau_left]; exact k4
  | inr h3 =>
    have k3 : Front tri K _ _ _ (X (tau b (tau a b))) := h3
    rw [tau_third] at k3
    have k4 := h.carry' h1 k2 k3
    have h4 : Clause tri X K (tau a b) b := by
      show Front tri K _ _ _ (X (tau (tau a b) b))
      rw [tau_right]; exact k4
    have h5 : Clause tri X K (tau b (tau a b)) b := by
      rw [tau_third]; exact h1
    exact h.of_pivots (fun e => n ((tau_third a b).symm.trans ((congrArg (tau b) e.symm).trans (letters.fix b)))) h3 h4 h5 m

/-- Some letter has a property. -/
def some3 (f : Letter → Bool) : Bool := f .x || (f .y || f .z)

theorem of_some3 {f : Letter → Bool} (e : some3 f = true) : ∃ a, f a = true := by
  cases or_true e with
  | inl e => exact ⟨_, e⟩
  | inr e => cases or_true e with
    | inl e => exact ⟨_, e⟩
    | inr e => exact ⟨_, e⟩

/-- Three clauses hold one at each letter, not those of a rotation, or two at a letter and one at another. -/
def holds (p q r : Letter × Letter) (a b : Letter) : Bool :=
  (among p q r (a, b) && (among p q r (b, a) && among p q r (tau a b, a))) ||
    (among p q r (a, b) && (among p q r (a, tau a b) && (among p q r (b, a) || among p q r (b, tau a b))))

/-- The pairs `p`, `q`, `r` are those of a rotation. -/
def cyclic (p q r : Letter × Letter) : Bool :=
  (same p.2 (rot p.1) && (same q.2 (rot q.1) && same r.2 (rot r.1))) ||
    (same p.1 (rot p.2) && (same q.1 (rot q.2) && same r.1 (rot r.2)))

/-- Any three different clauses that are not those of a rotation are of one of the two forms. -/
theorem forms (p q r : Letter × Letter) : (same p.1 p.2 || (same q.1 q.2 || (same r.1 r.2 || (both p q || (both p r ||
    (both q r || (cyclic p q r || some3 fun a => some3 fun b => !same a b && holds p q r a b))))))) = true := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨e, f⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem of_cyclic {p q r : Letter × Letter} (e : cyclic p q r = true) : Cyclic p q r := by
  cases or_true e with
  | inl e => exact .inl ⟨same_eq (and_true e).1, same_eq (and_true (and_true e).2).1, same_eq (and_true (and_true e).2).2⟩
  | inr e => exact .inr ⟨same_eq (and_true e).1, same_eq (and_true (and_true e).2).1, same_eq (and_true (and_true e).2).2⟩

theorem not_same {a : Letter} : (!same a a) = true → False := by
  cases a <;> exact fun e => nomatch e

/-- **The tie is a congruence** (Definition 2.4 and the derivations after it). The core gives reflexivity and compatibility
in the three places at once, with symmetry, transitivity and the second link of associativity, which are laws of it. -/
theorem congruence (h : Core tri K) : (∀ u, K u u) ∧ (∀ u v, K u v → K v u) ∧ (∀ u v w, K u v → K v w → K u w) ∧
    (∀ u u' c c' v v', K u u' → K c c' → K v v' → K (tri u c v) (tri u' c' v')) ∧
    ∀ a b c d e, K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  ⟨h.refl, h.sym, h.trans, fun _ _ _ _ _ _ ku kc kv => h.trans _ _ _ (h.pushB _ _ ku)
    (h.trans _ _ _ (h.pushM _ _ _ _ kc) (h.pushF _ _ kv)), h.tsen⟩

/-- **Eighteen presentations by nine laws** (Derived rule 2.5(2); (C5) of Derived rule 3.2). With the core, any three cube
clauses that are not those of a rotation of the letters give the other three, and so the twelve laws. Those of a rotation
give no other (`rotation_alone`), and two clauses give no third one outside a rotation (`two_clauses`). -/
theorem three_clauses (h : Core tri K) {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (n : ¬ Cyclic p q r) (kp : K (lhs tri X p) (rhs tri X p))
    (kq : K (lhs tri X q) (rhs tri X q)) (kr : K (lhs tri X r) (rhs tri X r)) : Laws tri X K := by
  have at_ : ∀ s : Letter × Letter, among p q r s = true → Clause tri X K s.1 s.2 := fun s e =>
    of_among (C := Clause tri X K) (h.clause_iff.1 kp) (h.clause_iff.1 kq) (h.clause_iff.1 kr) e
  refine { h with clause := fun s t m => h.clause_iff.2 ?_ }
  cases or_true (forms p q r) with
  | inl e => exact absurd (same_eq e) hp
  | inr e => cases or_true e with
    | inl e => exact absurd (same_eq e) hq
    | inr e => cases or_true e with
      | inl e => exact absurd (same_eq e) hr
      | inr e => cases or_true e with
        | inl e => exact absurd (both_eq e) pq
        | inr e => cases or_true e with
          | inl e => exact absurd (both_eq e) pr
          | inr e => cases or_true e with
            | inl e => exact absurd (both_eq e) qr
            | inr e => cases or_true e with
              | inl e => exact absurd (of_cyclic e) n
              | inr e =>
                obtain ⟨a, e⟩ := of_some3 e
                obtain ⟨b, e⟩ := of_some3 e
                have ab : a ≠ b := fun k => by
                  rw [k] at e
                  exact not_same (and_true e).1
                cases or_true (and_true e).2 with
                | inl e =>
                  exact h.of_pivots ab (at_ _ (and_true e).1) (at_ _ (and_true (and_true e).2).1)
                    (at_ _ (and_true (and_true e).2).2) m
                | inr e =>
                  refine h.of_two ab (at_ _ (and_true e).1) (at_ _ (and_true (and_true e).2).1) ?_ m
                  cases or_true (and_true (and_true e).2).2 with
                  | inl e => exact .inl (at_ _ e)
                  | inr e => exact .inr (at_ _ e)

/-- Each clause in front of every word, that of a letter with itself too. -/
theorem Laws.front (h : Laws tri X K) (a b : Letter) : Clause tri X K a b := by
  have c := h.clause a b
  cases a <;> cases b
  · exact h.own (X .x)
  · exact h.clause_iff.1 (c nofun)
  · exact h.clause_iff.1 (c nofun)
  · exact h.clause_iff.1 (c nofun)
  · exact h.own (X .y)
  · exact h.clause_iff.1 (c nofun)
  · exact h.clause_iff.1 (c nofun)
  · exact h.clause_iff.1 (c nofun)
  · exact h.own (X .z)

/-- The cube of `X a`. -/
abbrev cu (tri : W → W → W → W) (X : Letter → W) (a : Letter) : W := tri (X a) (X a) (X a)

/-- The clause at the cubes: `b³ a³ ~ a³ c³`, `c = tau a b`. -/
theorem Laws.turn (h : Laws tri X K) (a b : Letter) :
    Front tri K (cu tri X b) (cu tri X a) (cu tri X a) (cu tri X (tau a b)) := h.cube (h.front a b)

/-- The sixth powers. -/
theorem Laws.laps (h : Laws tri X K) (a b : Letter) : Front tri K (cu tri X a) (cu tri X a) (cu tri X b) (cu tri X b) := by
  have k2 := h.turn b a
  have k3 := h.turn (tau a b) a
  rw [tau_comm] at k2
  rw [tau_left] at k3
  exact h.toCore.laps (h.turn a b) k2 k3

/-- Three pairs `a a` are the cube of `a` twice, in front of a word. -/
theorem Core.six (h : Core tri K) (a w : W) : K (tri a a (tri a a (tri a a w))) (tri (tri a a a) (tri a a a) w) :=
  h.sym _ _ (h.trans _ _ _ (h.glue a a a (tri a a a) w) (h.pushF a a (h.tsen a a a a w)))

/-- And behind it. -/
theorem Core.six_behind (h : Core tri K) (a w : W) : K (tri (tri (tri w a a) a a) a a) (tri w (tri a a a) (tri a a a)) :=
  h.trans _ _ _ (h.nest (tri w a a) a a a a) (h.trans _ _ _ (h.tsen (tri w a a) a a a a) (h.nest w a a a (tri a a a)))

/-- **The clauses and the sixth powers at every word.** Each clause in front of every word (Derived rule 2.5) and behind every
word (Derived rule 3.5), and the sixth powers of two letters, congruent in front of every word and behind every word
(Derived rule 3.6). At `a = b` each is an identity of strings. -/
theorem every_word (h : Laws tri X K) (a b : Letter) (w : W) :
    K (tri (X b) (X a) (tri (X a) (X a) w)) (tri (X a) (X a) (tri (X a) (X (tau a b)) w)) ∧
    K (tri (tri w (X b) (X a)) (X a) (X a)) (tri (tri w (X a) (X a)) (X a) (X (tau a b))) ∧
    K (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) w))) (tri (X b) (X b) (tri (X b) (X b) (tri (X b) (X b) w))) ∧
    K (tri (tri (tri w (X a) (X a)) (X a) (X a)) (X a) (X a)) (tri (tri (tri w (X b) (X b)) (X b) (X b)) (X b) (X b)) :=
  ⟨h.trans _ _ _ (h.sym _ _ (h.tsen _ _ _ _ _)) (h.trans _ _ _ (h.front a b w) (h.glue _ _ _ _ _)),
    h.trans _ _ _ (h.nest _ _ _ _ _) (h.trans _ _ _ (h.tsen _ _ _ _ _) (h.trans _ _ _ (h.behind (h.front a b w) w)
      (h.sym _ _ (h.nest _ _ _ _ _)))),
    h.trans _ _ _ (h.six _ w) (h.trans _ _ _ (h.laps a b w) (h.sym _ _ (h.six _ w))),
    h.trans _ _ _ (h.six_behind _ w) (h.trans _ _ _ (h.behind (h.laps a b w) w) (h.sym _ _ (h.six_behind _ w)))⟩

/-- Two cubes in front of a word, letter by letter. -/
theorem Core.cubes (h : Core tri K) (a b w : W) :
    K (tri a a (tri a b (tri b b w))) (tri (tri a a a) (tri b b b) w) :=
  h.sym _ _ (h.trans _ _ _ (h.glue a a a (tri b b b) w) (h.pushF a a (h.tsen a b b b w)))

/-- Three cubes in front of two words, letter by letter. -/
theorem Core.cubes3 (h : Core tri K) (a b c v w : W) :
    K (tri a a (tri a b (tri b b (tri c c (tri c v w))))) (tri (tri a a a) (tri b b b) (tri (tri c c c) v w)) :=
  h.trans _ _ _ (h.cubes a b _) (h.pushF _ _ (h.sym _ _ (h.glue c c c v w)))

/-- **The cubes multiply as `S₃`** (Derived rule 3.2, (C1) and (C3); Metatheorem 4.5(1)), in front of every two words:
`a³ b³ a³ ~ a⁶ c³` with `c = τ_a(b)`, and `a³ b³ a³ ~ b³ a³ b³`, for two different letters the relation of two reflections
with label three (Metatheorem 7.4(1)). The square of a cube is the sixth power of `every_word`. -/
theorem cubes_S3 (h : Laws tri X K) (a b : Letter) (v w : W) :
    K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) (tri (X (tau a b)) (X (tau a b)) (tri (X (tau a b)) v w))))) ∧
      K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X b) (X b) (tri (X b) (X a) (tri (X a) (X a) (tri (X b) (X b) (tri (X b) v w))))) := by
  have k := h.mid (h.turn a b) (cu tri X a) v w
  have l := h.mid (h.turn b a) (cu tri X b) v w
  rw [tau_comm] at l
  exact ⟨h.trans _ _ _ (h.cubes3 _ _ _ v w) (h.trans _ _ _ k (h.sym _ _ (h.cubes3 _ _ _ v w))),
    h.trans _ _ _ (h.cubes3 _ _ _ v w) (h.trans _ _ _ k (h.trans _ _ _ (h.laps a b _)
      (h.trans _ _ _ (h.sym _ _ l) (h.sym _ _ (h.cubes3 _ _ _ v w)))))⟩

/-- Two merged letters are two cubes: with `r³` carrying `s` to `a`, `a a r r r s ~ a³ r³`. -/
theorem Core.merged (h : Core tri K) {a r s : W} (k : Front tri K a (tri r r r) (tri r r r) s) :
    Front tri K (tri a a r) (tri r r s) (tri a a a) (tri r r r) := fun w =>
  h.trans _ _ _ (h.glue a a r (tri r r s) w) (h.trans _ _ _ (h.pushF a a (h.trans _ _ _ (h.tsen r r r s w)
    (h.trans _ _ _ (h.sym _ _ (h.glue r r r s w)) (h.sym _ _ (k w))))) (h.sym _ _ (h.glue a a a (tri r r r) w)))

/-- **The merge** (Theorem 5.19). At the words `x x z`, `y y x`, `z z y`, written `m x`, `m y`, `m z`, the relations of the dual
braid monoid of three strands hold, `m y m x ~ m x m z ~ m z m y`, in front of every word and behind every word. -/
theorem merge_relations (h : Laws tri X K) (w : W) :
    let m := fun a : Letter => tri (X a) (X a) (X (rot a))
    (K (tri (m .y) (m .x) w) (tri (m .x) (m .z) w) ∧ K (tri (m .x) (m .z) w) (tri (m .z) (m .y) w)) ∧
      K (tri w (m .y) (m .x)) (tri w (m .x) (m .z)) ∧ K (tri w (m .x) (m .z)) (tri w (m .z) (m .y)) := by
  have yx := h.merged (h.front .x .y)
  have xz := h.merged (h.front .z .x)
  have zy := h.merged (h.front .y .z)
  have k1 : Front tri K _ _ _ _ := fun w => h.trans _ _ _ (yx w) (h.trans _ _ _ (h.turn .x .y w) (h.sym _ _ (xz w)))
  have k2 : Front tri K _ _ _ _ := fun w => h.trans _ _ _ (xz w) (h.trans _ _ _ (h.turn .z .x w) (h.sym _ _ (zy w)))
  exact ⟨⟨k1 w, k2 w⟩, h.behind (k1 w) w, h.behind (k2 w) w⟩

end

/-! The odd powers of the letters: the clause at closed words, its strings raised to the power, and the tie of the two words
read at the three words `X`. -/

theorem rep_odd (a : Letter) (i : Nat) : List.replicate (odd (i + 1)) a = a :: a :: List.replicate (odd i) a := by
  have e : odd (i + 1) = odd i + 1 + 1 := congrArg (· + 1 + 1) (Nat.succ_add i i)
  rw [e]
  rfl

theorem str_front (a : Letter) : ∀ i : Nat, (front a i (.letter a)).str = List.replicate (odd i) a
  | 0 => rfl
  | i + 1 => by
    rw [rep_odd]
    show a :: a :: (front a i (.letter a)).str = _
    rw [str_front a i]

theorem power_append (m : Nat) (t : List Letter) : ∀ s : List Letter, power m (s ++ t) = power m s ++ power m t
  | [] => rfl
  | a :: s => by
    show List.replicate m a ++ power m (s ++ t) = List.replicate m a ++ power m s ++ power m t
    rw [power_append m t s, Tristar3.Bridge.app_assoc]

theorem str_power (i : Nat) : ∀ u : Word Letter, (u.power i).str = power (odd i) u.str
  | .letter a => (str_front a i).trans (Tristar3.Bridge.app_nil _).symm
  | .tri u c v => by
    show (u.power i).str ++ ((c.power i).str ++ (v.power i).str) = power (odd i) (u.str ++ (c.str ++ v.str))
    rw [str_power i u, str_power i c, str_power i v, power_append, power_append]

section
variable {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop}

theorem front_at (a : Letter) : ∀ i : Nat, (front a i (.letter a)).at tri X = oddPower tri (X a) i
  | 0 => rfl
  | i + 1 => congrArg (tri (X a) (X a)) (front_at a i)

theorem power_at (i : Nat) : ∀ u : Word Letter, (u.power i).at tri X = u.at tri fun a => oddPower tri (X a) i
  | .letter a => front_at a i
  | .tri u c v => by
    show tri ((u.power i).at tri X) ((c.power i).at tri X) ((v.power i).at tri X) = _
    rw [power_at i u, power_at i c, power_at i v]
    rfl

/-- **Self-similarity** (Derived rule 3.7(1), Theorem 5.7, Metatheorem 4.3(5)). Three words that hold the twelve laws hold them
at their `m`-th powers, at every odd `m = 2i + 1`. -/
theorem power_levels (h : Laws tri X K) (i : Nat) : Laws tri (fun a => oddPower tri (X a) i) K :=
  { h.toCore with
    clause := fun a b n => by
      have q : Pres Q6 (clause (a, b)).1.str (clause (a, b)).2.str := word_problem.1 fun _ l _ => l.clause a b n
      have : DecidableEq Letter := letterEq
      have s := (keeps_iff (q := letters) (j := 1) (a := .x) (b := .y) nofun).2 (.inl ⟨i, rfl⟩) _ _ q
      rw [← str_power, ← str_power] at s
      have k := derives_at.1 (word_problem.2 s) W tri X K h fun _ m => nomatch m
      rw [power_at, power_at] at k
      exact k }

end

end TernaryKernel

#print axioms TernaryKernel.twelve_eleven
#print axioms TernaryKernel.quandle_invariant
#print axioms TernaryKernel.word_problem
#print axioms TernaryKernel.letters_apart
#print axioms TernaryKernel.q6_cancel
#print axioms TernaryKernel.q6_number
#print axioms TernaryKernel.premises
#print axioms TernaryKernel.models
#print axioms TernaryKernel.merge_embeds
#print axioms TernaryKernel.amalgam_factors
#print axioms TernaryKernel.amalgam
#print axioms TernaryKernel.endomorphisms
#print axioms TernaryKernel.endomorphisms_apart
#print axioms TernaryKernel.power_level
#print axioms TernaryKernel.keeps_iff
#print axioms TernaryKernel.one_pair
#print axioms TernaryKernel.power_injective
#print axioms TernaryKernel.power_three
#print axioms TernaryKernel.not_residually_solvable
#print axioms TernaryKernel.residually_solvable_iff
#print axioms TernaryKernel.collapse_two
#print axioms TernaryKernel.collapse_three
#print axioms TernaryKernel.collapse_count
#print axioms TernaryKernel.exceptions
#print axioms TernaryKernel.reversal_fails
#print axioms TernaryKernel.coxeter_D4
#print axioms TernaryKernel.coxeter_A4
#print axioms TernaryKernel.derives_at
#print axioms TernaryKernel.collapse_words
#print axioms TernaryKernel.rotation_alone
#print axioms TernaryKernel.two_clauses
#print axioms TernaryKernel.congruence
#print axioms TernaryKernel.three_clauses
#print axioms TernaryKernel.every_word
#print axioms TernaryKernel.power_levels
#print axioms TernaryKernel.cubes_S3
#print axioms TernaryKernel.merge_relations
