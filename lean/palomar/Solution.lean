module

public import SixSpine
public import Any3
public import Q6Number
public import Amalgam
public import Perms
public import LinearLevels

/-!
# The proofs of the theorems of `Challenge`

The definitions are those of `Challenge`, word for word, and each theorem is proved by a theorem of the library, read
through a translation, but for `collapse_words`, whose derivations are written here. The lemmas beside a definition
translate it: `toWd` and `ofWd` carry the words over a set of letters to the library's and back, and `lib` those over `x`,
`y`, `z`, which are the constants `A`, `C`, `B` of the library's words. The library states what the rules derive as the
least relation that holds them, and each monoid and group as an equivalence on strings. The proofs are in these files,
under the numbers of the article:

* 4.2(6), `Invariant`: every rule keeps the invariant, and beside the `2k`-th powers a string is that of its reduced word
  followed by `k`-th powers. 4.2(5), `Scales`.
* 4.3, `Q6Model`, `Q6Free`, `Least11`, `Q6Number`: a normal form of `Q6`, on which a letter acts one to one, so `Q6`
  cancels; each rule holds in `Q6`, and each relation of `Q6` is derived at any two places of a word; the normal forms
  are counted by a recurrence.
* 4.5, `Premise`. 4.4(1), `Amalgam`. 5.17, `MergeInj`: the normal form of `Q6` read on the images of the normal strings
  of the dual braid monoid.
* 5.10(3), `Endo`: an element of order two is a conjugate of the cube of a letter, and what commutes with `x³` is a power
  of `x`.
* 6.7(2), `Solvable`: the quotient of two letters lies in every member of the derived series. 6.3(4), `Three`: a chain of
  strings at each pair that collapses, and a model in `PGL(2, 7)` at the three others.
* 2.6(1, 2), 6.11(3) and 7.4(6), `Perms`: permutations of finitely many points as models.
* 2.5, 3.5, 3.6, 5.8, 5.20 and the odd powers of 4.2(5), `Any3`, `Base6`, `SixSpine`, `LinearLevels`: derivations from the
  rules, stated at the six clauses one by one; here a family over the letters is each of its members.
* 6.3(4) at any words, `Prelude.col_xx_yz` to `Prelude.col_xyz_yzx`: for each premise, the strings from one side to the
  other, one line for each step; each step uses the premise or a clause once. The checks `all2` and `all3` of `Three` find,
  for a pair of words, the derivation, the exchange of the letters or the common end that gives it.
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

/-! ## The rules -/

/-- The core: five Horn rules on a relation `K`, for one ternary operation `tri`. They name no letter. -/
structure Core {W : Type} (tri : W → W → W → W) (K : W → W → Prop) : Prop where
  /-- compatibility in the middle place -/
  compat : ∀ u v a c : W, K u v → K (tri a u c) (tri a v c)
  /-- left cancellation -/
  cancel_left : ∀ a b u v : W, K (tri a b u) (tri a b v) → K u v
  /-- right cancellation -/
  cancel_right : ∀ a b u v : W, K (tri u a b) (tri v a b) → K u v
  /-- the Euclidean rule -/
  euclid : ∀ a b c : W, K a c → K b c → K a b
  /-- ternary associativity -/
  assoc : ∀ a b c d e : W, K (tri (tri a b c) d e) (tri a (tri b c d) e)

/-- The left side of the cube clause of `p = (a, b)`, at three words `X x`, `X y`, `X z`: `b a³` in front of `a`. -/
def lhs {W : Type} (tri : W → W → W → W) (X : Letter → W) (p : Letter × Letter) : W :=
  tri (X p.2) (X p.1) (tri (X p.1) (X p.1) (X p.1))

/-- The right side of the cube clause of `p = (a, b)`: `a³ τ_a(b)` in front of `a`. -/
def rhs {W : Type} (tri : W → W → W → W) (X : Letter → W) (p : Letter × Letter) : W :=
  tri (X p.1) (X p.1) (tri (X p.1) (X (tau p.1 p.2)) (X p.1))

/-- The prelude at three words `X x`, `X y`, `X z`, eleven rules: the core and the six cube clauses `b a³ ~ a³ τ_a(b)`, one
for each letter `a` and each other letter `b`. -/
structure Prelude {W : Type} (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop) : Prop extends Core tri K where
  clause : ∀ a b : Letter, a ≠ b → K (lhs tri X (a, b)) (rhs tri X (a, b))

/-- A word over a set of letters: a closed term of the ternary operation. -/
inductive Word (X : Type) : Type where
  | letter (a : X)
  | tri (u c v : Word X)

/-- The string of letters of a word. -/
def Word.str {X : Type} : Word X → List X
  | .letter a => [a]
  | .tri u c v => u.str ++ (c.str ++ v.str)

/-- The eleven rules, for a relation on the words over the three letters. -/
abbrev Eleven : (Word Letter → Word Letter → Prop) → Prop := Prelude Word.tri Word.letter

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

/-! ## Involutory quandles, and the invariant (Metatheorem 4.2) -/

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
theorem derives_kd {u v : Word X} : Derives (Rules q j) [] u v ↔ Qn.KD q.qd j [] (toWd u) (toWd v) := by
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

/-- **One invariant decides the rules** (Metatheorem 4.2(6)). Over any involutory quandle and at any odd exponent, the rules
derive a tie of two words exactly when the invariant agrees at their strings. -/
theorem quandle_invariant {q : Quandle X} {j : Nat} {u v : Word X} :
    Derives (Rules q j) [] u v ↔ SameInvariant q j u.str v.str := by
  refine derives_kd.trans (Qn.psi_iff.trans ?_)
  rw [st_to, st_to]
  show Qn.hh q.qd j u.str = Qn.hh q.qd j v.str ∧ _ ∧ _ ↔ freePart q (odd j) u.str = freePart q (odd j) v.str ∧ _ ∧ _
  rw [freePart_eq, freePart_eq]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, group_pe.2 b, c⟩, fun ⟨a, b, c⟩ => ⟨a, group_pe.1 b, c⟩⟩

end

/-! ## The monoid `Q6` of the eleven rules (Metatheorems 2.6(3), 4.3, 4.5) -/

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

/-- What the eleven rules derive from premises is the least relation of the library. -/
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

/-- **The classes of the prelude** (Metatheorem 4.3(1)). The eleven rules derive a tie of two words exactly when their
strings are equal in `Q6`. -/
theorem word_problem {u v : Word Letter} : Derives Eleven [] u v ↔ Pres Q6 u.str v.str := by
  refine derives_least0.trans (q6_free11.trans ?_)
  rw [str_lib, str_lib]
  exact q6_qeq.symm

/-- The eleven rules tie no two letters, so they do not collapse. -/
theorem letters_apart {a b : Letter} (h : a ≠ b) : ¬ Derives Eleven [] (.letter a) (.letter b) := fun k => by
  have k' := derives_least0.1 k
  cases a <;> cases b <;> first
    | exact h rfl
    | exact l11_apart_TF k'
    | exact l11_apart_TF (l11_symm k')
    | exact l11_apart_BT k'
    | exact l11_apart_BT (l11_symm k')
    | exact l11_apart_FB k'
    | exact l11_apart_FB (l11_symm k')

/-- `Q6` is cancellative (Metatheorem 4.3(2)). -/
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

/-- `Q6` has `num (n + 1)` elements of length `n + 1` (Metatheorem 4.3(2)): a list of `num (n + 1)` strings of `n + 1`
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

/-- **Premises** (Metatheorem 4.5(2)). The eleven rules with finitely many premises derive a tie of two words exactly when
their strings are equal in the group of `Q6` with the premises as further relations. -/
theorem premises {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Eleven P u v ↔ Pres (GroupRel P) (pos u.str) (pos v.str) := by
  refine derives_least.trans (Tristar3.Bridge.group_reading.trans ?_)
  rw [str_lib, str_lib, ← pos_ps, ← pos_ps]
  exact group_gp.symm

/-- **Models on the words** (Metatheorem 4.5(1)). A relation that holds the eleven rules ties two words exactly when they are
equal in the group of `Q6` with finitely many pairs that it ties as further relations. -/
theorem models {K : Word Letter → Word Letter → Prop} (h : Eleven K) (u v : Word Letter) :
    K u v ↔ ∃ P : List (Word Letter × Word Letter),
      (∀ p : Word Letter × Word Letter, p ∈ P → K p.1 p.2) ∧ Pres (GroupRel P) (pos u.str) (pos v.str) := by
  constructor
  · intro k
    refine ⟨[(u, v)], fun p hp => ?_, premises.1 (fun K _ p => p (u, v) (.head _))⟩
    cases hp with
    | head => exact k
    | tail _ m => exact nomatch m
  · intro ⟨P, hp, k⟩
    exact premises.2 k K h hp

/-! ## The dual braid monoid of three strands (Metatheorem 5.17) -/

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

/-! ## The group of `Q6` modulo the sixth power, and its endomorphisms (Metatheorems 4.4(1) and 5.10(3)) -/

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

/-- **`G₀` is the amalgam of `S₃` and `ℤ/6` over `ℤ/2`** (Metatheorem 4.4(1)), by its universal property: a homomorphism `f`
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

/-- **The endomorphisms of `G₀`** (Metatheorem 5.10(3)). They are the maps constant at an element whose sixth power is the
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

/-! ## The power maps (Metatheorem 4.2(5)) -/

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

/-- Every odd power map carries derived ties to derived ties: what the rules derive, they derive again with each letter
replaced by its `(2i+1)`-th power. -/
theorem power_level {q : Quandle X} {j : Nat} (i : Nat) {u v : Word X} (h : Derives (Rules q j) [] u v) :
    Derives (Rules q j) [] (u.power i) (v.power i) := by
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

/-- **A premise that separates the letters forces a group that is not residually solvable.** Let `u`, `v` be strings of one
length whose permutations differ. A group with the cube relations at three elements, not all equal, at which `u` and `v` have
one product, is not residually solvable. -/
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

/-- The eleven rules with the premise `u ~ v` tie every two letters: the premise collapses the theory. -/
def Collapse (u v : Word Letter) : Prop := ∀ a b : Letter, Derives Eleven [(u, v)] (.letter a) (.letter b)

theorem lib_word3 (a b c : Letter) : lib (word3 a b c) = w3 a b c := by
  show Tristar3.Word.tri (lib (.letter a)) (lib (.letter b)) (lib (.letter c)) = _
  rw [lib_letter, lib_letter, lib_letter]
  rfl

theorem collapse_eq {u v : Word Letter} : Collapse u v ↔ Tristar3.Bridge.Collapse (lib u) (lib v) := by
  constructor
  · intro h a b
    have k := derives_least.1 (h a b)
    rw [lib_letter, lib_letter] at k
    exact k
  · intro h a b
    refine derives_least.2 ?_
    rw [lib_letter, lib_letter]
    exact h a b

/-- A premise that ties two different letters ties them all. -/
theorem collapse_two {u v : Word Letter} :
    Collapse u v ↔ ∃ a b : Letter, a ≠ b ∧ Derives Eleven [(u, v)] (.letter a) (.letter b) := by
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

/-- **The premises of three letters.** `[a b c] ~ [d e f]` collapses the theory exactly when the permutations of the
two words differ and they are not `[a b a]` and `[d b d]` at three different letters `a`, `b`, `d`. -/
theorem collapse_three (a b c d e f : Letter) :
    Collapse (word3 a b c) (word3 d e f) ↔ perm [a, b, c] ≠ perm [d, e, f] ∧
      ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d) := by
  refine collapse_eq.trans ?_
  rw [lib_word3, lib_word3, perm_hp, perm_hp]
  exact three_iff a b c d e f

/-- Their number. Of the unordered pairs of words of three letters, 243 have different permutations, and 240 collapse the theory:
the list of each. -/
theorem collapse_count :
    (∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 243 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, perm [u.1, u.2.1, u.2.2] ≠ perm [v.1, v.2.1, v.2.2] ↔ (u, v) ∈ l ∨ (v, u) ∈ l) ∧
    ∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 240 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, Collapse (word3 u.1 u.2.1 u.2.2) (word3 v.1 v.2.1 v.2.2) ↔ (u, v) ∈ l ∨ (v, u) ∈ l := by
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

/-- The three exceptions `[a b a] ~ [d b d]` collapse the theory behind no pairs of words. -/
theorem exceptions {a b d : Letter} (n : a ≠ b) (m : b ≠ d) (k : a ≠ d) (l : List (Word Letter × Word Letter)) :
    ¬ Collapse (behind l (word3 a b a)) (behind l (word3 d b d)) := fun h => by
  have k₀ := k
  have k := collapse_eq.1 h
  rw [lib_behind, lib_behind, lib_word3, lib_word3] at k
  exact exc_front n m k₀ (libs l) k

/-! ## Reading a premise backwards (Metatheorem 6.11(3, 4)) -/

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

/-- **A premise read backwards is not derived**, at every odd length from five on: behind any pairs of words `l`, neither
the tie of `l x x x x y` and `l y z x x z` nor the tie of their reversals gives the other. -/
theorem reversal_fails (l : List (Word Letter × Word Letter)) :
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

/-! ## Coxeter relations (Metatheorem 7.4(4, 6)) -/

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

/-- **The tree `D4`.** The relations of its edges hold in `Q6`, and with the commuting of its outer nodes as three premises
the eleven rules tie no two letters. -/
theorem coxeter_D4 : (∀ a, Joined [.x, .x, .x] (arm a)) ∧ ∀ a b : Letter, a ≠ b →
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

/-- **The tree `A4`.** The relations of its edges hold in `Q6`, and with the commuting of the nodes that are not joined as
three premises the eleven rules tie no two letters. -/
theorem coxeter_A4 : (Joined (node 0) (node 1) ∧ Joined (node 1) (node 2) ∧ Joined (node 2) (node 3)) ∧
    ∀ a b : Letter, a ≠ b →
      ¬ Derives Eleven [commute (node 0) (node 2), commute (node 0) (node 3), commute (node 1) (node 3)]
        (.letter a) (.letter b) :=
  ⟨⟨joined_link a4_links.1, joined_link a4_links.2.1, joined_link a4_links.2.2⟩, fun a b n => apart_of (by
    rw [lib_commute, lib_commute, lib_commute]
    exact a4_apart n)⟩

/-! ## One shape: what the rules derive at any words

Here the words are any type `W`, with any operation `tri` and any relation `K`; the rules are hypotheses, and `X` gives the
three words at which the clauses are read. Each proof applies the rules and nothing else about `W`. -/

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
theorem Prelude.words_at {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop} (h : Prelude tri X K) :
    Eleven fun u v => K (u.at tri X) (v.at tri X) where
  compat _ _ _ _ p := h.compat _ _ _ _ p
  cancel_left _ _ _ _ p := h.cancel_left _ _ _ _ p
  cancel_right _ _ _ _ p := h.cancel_right _ _ _ _ p
  euclid _ _ _ p q := h.euclid _ _ _ p q
  assoc _ _ _ _ _ := h.assoc _ _ _ _ _
  clause a b n := h.clause a b n

/-- **What the rules derive holds at any words.** The eleven rules derive `u ~ v` from the premises `P` exactly when the tie
holds at every three words, of any type, that hold the rules and the premises. The metatheorems above say which ties are
derived; the theorems below are such ties, for any three words, each with a derivation from the rules. -/
theorem derives_at {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Eleven P u v ↔ ∀ (W : Type) (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop), Prelude tri X K →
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

section
variable {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop}

/-- The core gives a congruence, in the three places, and associativity in its other form (Rule 2.5(1)). -/
theorem congruence (h : Core tri K) : (∀ u, K u u) ∧ (∀ u v, K u v → K v u) ∧ (∀ u v w, K u v → K v w → K u w) ∧
    (∀ u u' c c' v v', K u u' → K c c' → K v v' → K (tri u c v) (tri u' c' v')) ∧
    ∀ a b c d e, K (tri a (tri b c d) e) (tri a b (tri c d e)) := by
  have s : ∀ u v, K u v → K v u := fun _ _ => Base6.symm h.euclid h.assoc h.cancel_left
  have t : ∀ u v w, K u v → K v w → K u w := fun _ _ _ => Base6.trans h.euclid h.assoc h.cancel_left
  refine ⟨Base6.refl h.euclid h.assoc h.cancel_left, s, t, fun u u' c c' v v' hu hc hv => ?_,
    Base6.n23 h.compat h.cancel_left h.cancel_right h.euclid h.assoc⟩
  exact t _ _ _ (Base6.c1_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc u u' c v hu)
    (t _ _ _ (h.compat c c' u' v hc) (Base6.c3_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc v v' u' c' hv))

/-- Three clauses of a rotation of the letters: each is that of `(a, rot a)`, or each is that of `(rot a, a)`. -/
def Cyclic (p q r : Letter × Letter) : Prop :=
  (p.2 = rot p.1 ∧ q.2 = rot q.1 ∧ r.2 = rot r.1) ∨ (p.1 = rot p.2 ∧ q.1 = rot q.2 ∧ r.1 = rot r.2)

/-- The six clauses give the prelude. -/
theorem mk_prelude (h : Core tri K) (xy : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (xz : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z)))
    (yx : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (yz : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z)))
    (zx : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) (zy : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  ⟨h, fun a b n => by
    cases a <;> cases b
    · exact absurd rfl n
    · exact xy
    · exact xz
    · exact yx
    · exact absurd rfl n
    · exact yz
    · exact zx
    · exact zy
    · exact absurd rfl n⟩

theorem of_BTF_FTB_TFB (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h3 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) : Prelude tri X K :=
  mk_prelude h h2
    h1
    h3
    (Tristar3.RG.Any3.of_BTF_FTB_TFB_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h2 h3)
    (Tristar3.RG.Any3.of_BTF_FTB_TFB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h2 h3)
    (Tristar3.RG.Any3.of_BTF_FTB_TFB_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h2 h3)
theorem of_BTF_FTB_BFT (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h3 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) : Prelude tri X K :=
  mk_prelude h h2
    h1
    (Tristar3.RG.Any3.of_BFT_BTF_FTB_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    h3
    (Tristar3.RG.Any3.of_BFT_BTF_FTB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    (Tristar3.RG.Any3.of_BFT_BTF_FTB_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
theorem of_BTF_FTB_TBF (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h3 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) : Prelude tri X K :=
  mk_prelude h h2
    h1
    (Tristar3.RG.Any3.of_BTF_FTB_TBF_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h2 h3)
    (Tristar3.RG.Any3.of_BTF_FTB_TBF_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h2 h3)
    h3
    (Tristar3.RG.Any3.of_BTF_FTB_TBF_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h2 h3)
theorem of_BTF_FTB_FBT (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h h2
    h1
    (Tristar3.RG.Any3.of_BTF_FBT_FTB_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    (Tristar3.RG.Any3.of_BTF_FBT_FTB_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    (Tristar3.RG.Any3.of_BTF_FBT_FTB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h3
theorem of_BTF_TFB_BFT (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h3 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BFT_BTF_TFB_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    h1
    h2
    h3
    (Tristar3.RG.Any3.of_BFT_BTF_TFB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    (Tristar3.RG.Any3.of_BFT_BTF_TFB_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
theorem of_BTF_TFB_TBF (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h3 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BTF_TBF_TFB_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h1
    h2
    (Tristar3.RG.Any3.of_BTF_TBF_TFB_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h3
    (Tristar3.RG.Any3.of_BTF_TBF_TFB_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
theorem of_BTF_BFT_TBF (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) (h3 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BFT_BTF_TBF_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h1 h3)
    h1
    (Tristar3.RG.Any3.of_BFT_BTF_TBF_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h1 h3)
    h2
    h3
    (Tristar3.RG.Any3.of_BFT_BTF_TBF_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h1 h3)
theorem of_BTF_BFT_FBT (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BFT_BTF_FBT_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h1 h3)
    h1
    (Tristar3.RG.Any3.of_BFT_BTF_FBT_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h1 h3)
    h2
    (Tristar3.RG.Any3.of_BFT_BTF_FBT_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h1 h3)
    h3
theorem of_BTF_TBF_FBT (h : Core tri K) (h1 : K (lhs tri X (.x, .z)) (rhs tri X (.x, .z))) (h2 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BTF_FBT_TBF_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h1
    (Tristar3.RG.Any3.of_BTF_FBT_TBF_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    (Tristar3.RG.Any3.of_BTF_FBT_TBF_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h2
    h3
theorem of_FTB_TFB_BFT (h : Core tri K) (h1 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h2 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h3 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) : Prelude tri X K :=
  mk_prelude h h1
    (Tristar3.RG.Any3.of_BFT_FTB_TFB_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    h2
    h3
    (Tristar3.RG.Any3.of_BFT_FTB_TFB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    (Tristar3.RG.Any3.of_BFT_FTB_TFB_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
theorem of_FTB_TFB_TBF (h : Core tri K) (h1 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h2 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h3 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) : Prelude tri X K :=
  mk_prelude h h1
    (Tristar3.RG.Any3.of_FTB_TBF_TFB_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h2
    (Tristar3.RG.Any3.of_FTB_TBF_TFB_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h3
    (Tristar3.RG.Any3.of_FTB_TBF_TFB_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
theorem of_FTB_TFB_FBT (h : Core tri K) (h1 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h2 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h h1
    (Tristar3.RG.Any3.of_FBT_FTB_TFB_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    h2
    (Tristar3.RG.Any3.of_FBT_FTB_TFB_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    (Tristar3.RG.Any3.of_FBT_FTB_TFB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    h3
theorem of_FTB_BFT_FBT (h : Core tri K) (h1 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h2 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h h1
    (Tristar3.RG.Any3.of_BFT_FBT_FTB_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    (Tristar3.RG.Any3.of_BFT_FBT_FTB_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    h2
    (Tristar3.RG.Any3.of_BFT_FBT_FTB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    h3
theorem of_FTB_TBF_FBT (h : Core tri K) (h1 : K (lhs tri X (.x, .y)) (rhs tri X (.x, .y))) (h2 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h h1
    (Tristar3.RG.Any3.of_FBT_FTB_TBF_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    (Tristar3.RG.Any3.of_FBT_FTB_TBF_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    (Tristar3.RG.Any3.of_FBT_FTB_TBF_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h1 h2)
    h2
    h3
theorem of_TFB_BFT_TBF (h : Core tri K) (h1 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h2 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) (h3 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BFT_TBF_TFB_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    (Tristar3.RG.Any3.of_BFT_TBF_TFB_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    h1
    h2
    h3
    (Tristar3.RG.Any3.of_BFT_TBF_TFB_FBT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
theorem of_TFB_BFT_FBT (h : Core tri K) (h1 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h2 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BFT_FBT_TFB_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    (Tristar3.RG.Any3.of_BFT_FBT_TFB_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    h1
    h2
    (Tristar3.RG.Any3.of_BFT_FBT_TFB_TBF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h2 h3 h1)
    h3
theorem of_TFB_TBF_FBT (h : Core tri K) (h1 : K (lhs tri X (.y, .x)) (rhs tri X (.y, .x))) (h2 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_FBT_TBF_TFB_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h2 h1)
    (Tristar3.RG.Any3.of_FBT_TBF_TFB_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h2 h1)
    h1
    (Tristar3.RG.Any3.of_FBT_TBF_TFB_BFT h.compat h.cancel_left h.cancel_right h.euclid h.assoc h3 h2 h1)
    h2
    h3
theorem of_BFT_TBF_FBT (h : Core tri K) (h1 : K (lhs tri X (.y, .z)) (rhs tri X (.y, .z))) (h2 : K (lhs tri X (.z, .x)) (rhs tri X (.z, .x))) (h3 : K (lhs tri X (.z, .y)) (rhs tri X (.z, .y))) : Prelude tri X K :=
  mk_prelude h (Tristar3.RG.Any3.of_BFT_FBT_TBF_FTB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    (Tristar3.RG.Any3.of_BFT_FBT_TBF_BTF h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    (Tristar3.RG.Any3.of_BFT_FBT_TBF_TFB h.compat h.cancel_left h.cancel_right h.euclid h.assoc h1 h3 h2)
    h1
    h2
    h3

/-- **Eighteen presentations by eight rules** (Rule 2.5(2)). With the core, any three cube clauses that are not those of a
rotation of the letters give the other three. -/
theorem three_clauses (h : Core tri K) {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (n : ¬ Cyclic p q r) (kp : K (lhs tri X p) (rhs tri X p))
    (kq : K (lhs tri X q) (rhs tri X q)) (kr : K (lhs tri X r) (rhs tri X r)) : Prelude tri X K := by
  obtain ⟨a, a'⟩ := p
  obtain ⟨b, b'⟩ := q
  obtain ⟨c, c'⟩ := r
  cases a <;> cases a' <;> first | exact absurd rfl hp | skip
  all_goals cases b <;> cases b' <;> first | exact absurd rfl hq | exact absurd rfl pq | skip
  all_goals cases c <;> cases c' <;> first | exact absurd rfl hr | exact absurd rfl pr | exact absurd rfl qr | skip
  all_goals first
    | exact absurd (.inl ⟨rfl, rfl, rfl⟩) n
    | exact absurd (.inr ⟨rfl, rfl, rfl⟩) n
    | exact of_BTF_FTB_TFB h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_FTB_BFT h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_FTB_TBF h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_FTB_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_TFB_BFT h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_TFB_TBF h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_BFT_TBF h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_BFT_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_BTF_TBF_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_FTB_TFB_BFT h (by assumption) (by assumption) (by assumption)
    | exact of_FTB_TFB_TBF h (by assumption) (by assumption) (by assumption)
    | exact of_FTB_TFB_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_FTB_BFT_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_FTB_TBF_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_TFB_BFT_TBF h (by assumption) (by assumption) (by assumption)
    | exact of_TFB_BFT_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_TFB_TBF_FBT h (by assumption) (by assumption) (by assumption)
    | exact of_BFT_TBF_FBT h (by assumption) (by assumption) (by assumption)

/-- The clauses in front of every word and behind every word (Rule 3.5), and the sixth powers of the letters, equal in front
of every word and behind every word (Rule 3.6). -/
theorem every_word (h : Prelude tri X K) (a b : Letter) (w : W) :
    K (tri (X b) (X a) (tri (X a) (X a) w)) (tri (X a) (X a) (tri (X a) (X (tau a b)) w)) ∧
    K (tri (tri w (X b) (X a)) (X a) (X a)) (tri (tri w (X a) (X a)) (X a) (X (tau a b))) ∧
    K (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) w))) (tri (X b) (X b) (tri (X b) (X b) (tri (X b) (X b) w))) ∧
    K (tri (tri (tri w (X a) (X a)) (X a) (X a)) (X a) (X a)) (tri (tri (tri w (X b) (X b)) (X b) (X b)) (X b) (X b)) := by
  have r := Base6.refl h.euclid h.assoc h.cancel_left
  have s := @Base6.symm _ _ _ h.euclid h.assoc h.cancel_left
  have t := @Base6.trans _ _ _ h.euclid h.assoc h.cancel_left
  have e : ∀ {p q s : W}, K (tri p q (tri q q q)) (tri q q (tri q s q)) → ∀ w, K (tri p q (tri q q w)) (tri q q (tri q s w)) :=
    fun k => Base6.exch_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc k
  have f : ∀ a : Letter, K (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) w)))
      (tri (X .x) (X .x) (tri (X .x) (X .x) (tri (X .x) (X .x) w))) := fun a => by
    cases a
    · exact r _
    · exact s (@Tristar3.Spine.Kernel.tie_SF_x_y W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .z (fun e => nomatch e)) (h.clause .y .z (fun e => nomatch e)) (h.clause .z .x (fun e => nomatch e)) h.euclid h.assoc w)
    · exact s (@Tristar3.Spine.Kernel.tie_SF_x_z W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .y (fun e => nomatch e)) (h.clause .y .x (fun e => nomatch e)) (h.clause .z .y (fun e => nomatch e)) h.euclid h.assoc w)
  have b' : ∀ a : Letter, K (tri (tri (tri w (X a) (X a)) (X a) (X a)) (X a) (X a))
      (tri (tri (tri w (X .x) (X .x)) (X .x) (X .x)) (X .x) (X .x)) := fun a => by
    cases a
    · exact r _
    · exact s (@Tristar3.Spine.Kernel.tie_SB_x_y W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .y (fun e => nomatch e)) (h.clause .y .x (fun e => nomatch e)) (h.clause .z .y (fun e => nomatch e)) h.euclid h.assoc w)
    · exact s (@Tristar3.Spine.Kernel.tie_SB_x_z W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .z (fun e => nomatch e)) (h.clause .y .z (fun e => nomatch e)) (h.clause .z .x (fun e => nomatch e)) h.euclid h.assoc w)
  refine ⟨?_, ?_, t (f a) (s (f b)), t (b' a) (s (b' b))⟩
  · cases a <;> cases b
    · exact r _
    · exact e (h.clause .x .y (fun e => nomatch e)) w
    · exact e (h.clause .x .z (fun e => nomatch e)) w
    · exact e (h.clause .y .x (fun e => nomatch e)) w
    · exact r _
    · exact e (h.clause .y .z (fun e => nomatch e)) w
    · exact e (h.clause .z .x (fun e => nomatch e)) w
    · exact e (h.clause .z .y (fun e => nomatch e)) w
    · exact r _
  · cases a <;> cases b
    · exact r _
    · exact @Tristar3.Spine.Kernel.tie_B_yxxx W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .y (fun e => nomatch e)) h.euclid h.assoc w
    · exact @Tristar3.Spine.Kernel.tie_B_zxxx W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .z (fun e => nomatch e)) h.euclid h.assoc w
    · exact @Tristar3.Spine.Kernel.tie_B_xyyy W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .y .x (fun e => nomatch e)) h.euclid h.assoc w
    · exact r _
    · exact @Tristar3.Spine.Kernel.tie_B_zyyy W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .y .z (fun e => nomatch e)) h.euclid h.assoc w
    · exact @Tristar3.Spine.Kernel.tie_B_xzzz W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .z .x (fun e => nomatch e)) h.euclid h.assoc w
    · exact @Tristar3.Spine.Kernel.tie_B_yzzz W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .z .y (fun e => nomatch e)) h.euclid h.assoc w
    · exact r _

/-- The word `a^(2i+1)`: `a` behind `i` pairs `a a`. -/
def oddPower (tri : W → W → W → W) (a : W) : Nat → W
  | 0 => a
  | i + 1 => tri a a (oddPower tri a i)

/-- A theorem of the library over the eleven rules, read at the three words. -/
theorem Prelude.lines {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop} (h : Prelude tri X K)
    {Q : (W → W → Prop) → W → W → W → Prop}
    (f : ∀ (F B T : W) (K : W → W → Prop), (∀ u v a c, K u v → K (tri a u c) (tri a v c)) →
      (∀ a b u v, K (tri a b u) (tri a b v) → K u v) → (∀ a b u v, K (tri u a b) (tri v a b) → K u v) →
      K (tri B T (tri T T T)) (tri T T (tri T F T)) → K (tri F T (tri T T T)) (tri T T (tri T B T)) →
      K (tri T F (tri F F F)) (tri F F (tri F B F)) → K (tri B F (tri F F F)) (tri F F (tri F T F)) →
      K (tri T B (tri B B B)) (tri B B (tri B F B)) → K (tri F B (tri B B B)) (tri B B (tri B T B)) →
      (∀ a b c, K a c → K b c → K a b) → (∀ a b l d e, K (tri (tri a b l) d e) (tri a (tri b l d) e)) → Q K F B T) :
    Q K (X .y) (X .z) (X .x) :=
  f _ _ _ K h.compat h.cancel_left h.cancel_right (h.clause .x .z (nomatch ·)) (h.clause .x .y (nomatch ·))
    (h.clause .y .x (nomatch ·)) (h.clause .y .z (nomatch ·)) (h.clause .z .x (nomatch ·)) (h.clause .z .y (nomatch ·))
    h.euclid h.assoc

end

/-! The ties of three letters at any words. Each derivation is written out from the rules; it reads the words from left to
right as strings, the pairs of letters in front carried along. -/

section
variable {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop}

theorem Prelude.sy (h : Prelude tri X K) {u v : W} (p : K u v) : K v u := Base6.symm h.euclid h.assoc h.cancel_left p

theorem Prelude.tr (h : Prelude tri X K) {u v w : W} (p : K u v) (q : K v w) : K u w :=
  Base6.trans h.euclid h.assoc h.cancel_left p q

theorem Prelude.c1 (h : Prelude tri X K) {u v b c : W} (p : K u v) : K (tri u b c) (tri v b c) :=
  Base6.c1_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc _ _ _ _ p

theorem Prelude.c2 (h : Prelude tri X K) {u v a c : W} (p : K u v) : K (tri a u c) (tri a v c) := h.compat _ _ _ _ p

theorem Prelude.c3 (h : Prelude tri X K) {u v a b : W} (p : K u v) : K (tri a b u) (tri a b v) :=
  Base6.c3_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc _ _ _ _ p

/-- `[a [b c d] e] ~ [a b [c d e]]` -/
theorem Prelude.gl (h : Prelude tri X K) (a b c d e : W) : K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  Base6.n23 h.compat h.cancel_left h.cancel_right h.euclid h.assoc a b c d e

/-- `[[a b c] d e] ~ [a b [c d e]]` -/
theorem Prelude.gr (h : Prelude tri X K) (a b c d e : W) : K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  Base6.glue_of h.compat h.cancel_left h.cancel_right h.euclid h.assoc a b c d e

/-- a single word cancelled in front -/
theorem Prelude.k1 (h : Prelude tri X K) {q c d w : W} (p : K (tri q c w) (tri q d w)) : K c d :=
  h.cancel_right w q _ _ (h.cancel_left q q _ _ (h.tr (h.sy (h.gl q q c w q)) (h.tr (h.c2 p) (h.gl q q d w q))))

/-- the clause `b a³ ~ a³ c` in front of a word -/
theorem Prelude.cl (h : Prelude tri X K) (a b : Letter) (w : W) :
    K (tri (X b) (X a) (tri (X a) (X a) w)) (tri (X a) (X a) (tri (X a) (X (tau a b)) w)) := (every_word h a b w).1

/-- the clause behind one word and in front of two -/
theorem Prelude.co (h : Prelude tri X K) (a b : Letter) (q s w : W) :
    K (tri q (X b) (tri (X a) (X a) (tri (X a) s w))) (tri q (X a) (tri (X a) (X a) (tri (X (tau a b)) s w))) :=
  h.tr (h.c3 (h.sy (h.gl _ _ _ _ _))) <| h.tr (h.sy (h.gl _ _ _ _ _)) <| h.tr (h.c2 (h.cl a b s)) <|
    h.tr (h.gl _ _ _ _ _) (h.c3 (h.gl _ _ _ _ _))

/-- the clause behind a word -/
theorem Prelude.ce (h : Prelude tri X K) (a b : Letter) (q : W) :
    K (tri q (X b) (tri (X a) (X a) (X a))) (tri q (X a) (tri (X a) (X a) (X (tau a b)))) :=
  h.cancel_right q q _ _ <| h.tr (h.gr _ _ _ _ _) <| h.tr (h.c3 (h.gr _ _ _ _ _)) <| h.tr (h.co a b q q q) <|
    h.tr (h.c3 (h.sy (h.gr _ _ _ _ _))) (h.sy (h.gr _ _ _ _ _))

/-- a premise in front of two words -/
theorem Prelude.pf (h : Prelude tri X K) {a b c d e f : W} (p : K (tri a b c) (tri d e f)) (s w : W) :
    K (tri a b (tri c s w)) (tri d e (tri f s w)) := h.tr (h.sy (h.gr _ _ _ _ _)) (h.tr (h.c1 p) (h.gr _ _ _ _ _))

/-- a premise between two words -/
theorem Prelude.po (h : Prelude tri X K) {a b c d e f : W} (p : K (tri a b c) (tri d e f)) (q w : W) :
    K (tri q a (tri b c w)) (tri q d (tri e f w)) := h.tr (h.sy (h.gl _ _ _ _ _)) (h.tr (h.c2 p) (h.gl _ _ _ _ _))

/-- a premise of two letters behind a word -/
theorem Prelude.p2 (h : Prelude tri X K) {b c e f : W} (p : ∀ w, K (tri b c w) (tri e f w)) (q : W) :
    K (tri q b c) (tri q e f) :=
  h.k1 (q := q) (w := q) (h.tr (h.gl _ _ _ _ _) (h.tr (h.c3 (p q)) (h.sy (h.gl _ _ _ _ _))))

/-- a premise of two letters behind one word and in front of two -/
theorem Prelude.po2 (h : Prelude tri X K) {b c e f : W} (p : ∀ w, K (tri b c w) (tri e f w)) (q s w : W) :
    K (tri q b (tri c s w)) (tri q e (tri f s w)) :=
  h.tr (h.sy (h.gl _ _ _ _ _)) (h.tr (h.c2 (p s)) (h.gl _ _ _ _ _))

/-- two letters tied behind a word are tied in front of every word -/
theorem Prelude.f2 (h : Prelude tri X K) {q b c e f : W} (p : K (tri q b c) (tri q e f)) (w : W) :
    K (tri b c w) (tri e f w) :=
  h.cancel_left q q _ _ (h.tr (h.sy (h.gl _ _ _ _ _)) (h.tr (h.c2 p) (h.gl _ _ _ _ _)))

/-- two letters tied in front of a word are tied in front of every word -/
theorem Prelude.f1 (h : Prelude tri X K) {b c e f s : W} (p : K (tri b c s) (tri e f s)) (w : W) :
    K (tri b c w) (tri e f w) :=
  h.f2 (q := s) (h.k1 (q := s) (w := s) (h.tr (h.gl _ _ _ _ _) (h.tr (h.c3 p) (h.sy (h.gl _ _ _ _ _))))) w

theorem tau_tau (a b : Letter) : tau a (tau a b) = b := by cases a <;> cases b <;> rfl

/-- a cube passes a letter, and exchanges it -/
theorem Prelude.cr (h : Prelude tri X K) (e a : Letter) (w : W) :
    K (tri (X e) (X e) (tri (X e) (X a) w)) (tri (X (tau e a)) (X e) (tri (X e) (X e) w)) := by
  have k := h.sy (h.cl e (tau e a) w)
  rw [tau_tau] at k
  exact k

theorem Prelude.cro (h : Prelude tri X K) (e a : Letter) (q s w : W) :
    K (tri q (X e) (tri (X e) (X e) (tri (X a) s w))) (tri q (X (tau e a)) (tri (X e) (X e) (tri (X e) s w))) := by
  have k := h.sy (h.co e (tau e a) q s w)
  rw [tau_tau] at k
  exact k

/-- a tie of two words of three letters, the letters exchanged by a letter -/
theorem Prelude.sw (h : Prelude tri X K) (g : Letter) {a b c d e f : Letter}
    (p : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f))) :
    K (tri (X (tau g a)) (X (tau g b)) (X (tau g c))) (tri (X (tau g d)) (X (tau g e)) (X (tau g f))) := by
  have k : ∀ a b c : Letter, K (tri (X g) (X g) (tri (X g) (X a) (tri (X b) (X c) (X g))))
      (tri (tri (X (tau g a)) (X (tau g b)) (X (tau g c))) (X g) (tri (X g) (X g) (X g))) := fun a b c =>
    h.tr (h.cr g a _) <| h.tr (h.cro g b _ _ _) <| h.tr (h.c3 (h.cr g c _)) (h.sy (h.gr _ _ _ _ _))
  exact h.cancel_right _ _ _ _ (h.tr (h.sy (k a b c)) (h.tr (h.c3 (h.po p _ _)) (k d e f)))

/-- the same for two letters in front of every word -/
theorem Prelude.sw2 (h : Prelude tri X K) (g : Letter) {b c e f : Letter}
    (p : ∀ w, K (tri (X b) (X c) w) (tri (X e) (X f) w)) (w : W) :
    K (tri (X (tau g b)) (X (tau g c)) w) (tri (X (tau g e)) (X (tau g f)) w) := by
  have k : ∀ b c : Letter, K (tri (X g) (X g) (tri (X g) (X b) (tri (X c) (X g) (X g))))
      (tri (X (tau g b)) (X (tau g c)) (tri (X g) (X g) (tri (X g) (X g) (X g)))) := fun b c =>
    h.tr (h.cr g b _) (h.cro g c _ _ _)
  exact h.f1 (h.tr (h.sy (k b c)) (h.tr (h.c3 (h.po2 p _ _ _)) (k e f))) w

/-- the three letters are tied -/
def Tied (X : Letter → W) (K : W → W → Prop) : Prop := K (X .x) (X .y) ∧ K (X .y) (X .z)

/-- two letters tied tie the third -/
theorem Prelude.one (h : Prelude tri X K) {a b : Letter} (n : a ≠ b) (p : K (X a) (X b)) : Tied X K := by
  have k : K (X (tau a a)) (X (tau a b)) :=
    h.cancel_right (X a) (tri (X a) (X a) (X a)) _ _
      (h.tr (h.sy (h.cr a a _)) (h.tr (h.c3 (h.c2 p)) (h.cr a b _)))
  cases a <;> cases b
  · exact absurd rfl n
  · exact ⟨p, h.tr (h.sy p) k⟩
  · exact ⟨k, h.tr (h.sy k) p⟩
  · exact ⟨h.sy p, k⟩
  · exact absurd rfl n
  · exact ⟨h.sy k, p⟩
  · exact ⟨h.tr (h.sy p) k, h.sy k⟩
  · exact ⟨h.tr (h.sy k) p, h.sy p⟩
  · exact absurd rfl n

/-- `xx = yz`: `xxxyx = zxxxx = yyxxx = yyzyx = yxxyx` -/
theorem Prelude.col_xx_yz (h : Prelude tri X K)
    (p : ∀ w, K (tri (X .x) (X .x) w) (tri (X .y) (X .z) w)) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .x)))
      (tri (X .y) (X .x) (tri (X .x) (X .y) (X .x))) :=
    h.tr (h.sy (h.cl .x .z _)) <|
    h.tr (h.sy ((h.sw2 .x (h.sw2 .y p)) _)) <|
    h.tr (h.c3 ((h.sw2 .x p) _)) <|
    h.sy (h.po2 p _ _ _)
  h.one (a := .x) (b := .y) (nomatch ·) (h.cancel_right _ _ _ _ e)

/-- `xy = yx`: `xxxyx = zxxxx = xzxxx = xxzxx = xxxzx` -/
theorem Prelude.col_xy_yx (h : Prelude tri X K)
    (p : ∀ w, K (tri (X .x) (X .y) w) (tri (X .y) (X .x) w)) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .x)))
      (tri (X .x) (X .x) (tri (X .x) (X .z) (X .x))) :=
    h.tr (h.sy (h.cl .x .z _)) <|
    h.tr ((h.sw2 .y (h.sw2 .x p)) _) <|
    h.tr (h.po2 (h.sw2 .y (h.sw2 .x p)) _ _ _) <|
    h.c3 ((h.sw2 .y (h.sw2 .x p)) _)
  h.one (a := .y) (b := .z) (nomatch ·) (h.k1 (h.cancel_left _ _ _ _ e))

/-- a tie of two strings of two or three letters -/
inductive Pair (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop) : List Letter → List Letter → Prop
  | three {a b c d e f : Letter} (p : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f))) : Pair tri X K [a, b, c] [d, e, f]
  | two {b c e f : Letter} (p : ∀ w, K (tri (X b) (X c) w) (tri (X e) (X f) w)) : Pair tri X K [b, c] [e, f]

theorem Pair.of_three {a b c d e f : Letter} {Q : Prop} (q : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f)) → Q) :
    Pair tri X K [a, b, c] [d, e, f] → Q
  | .three p => q p

theorem Pair.of_two {b c e f : Letter} {Q : Prop} (q : (∀ w, K (tri (X b) (X c) w) (tri (X e) (X f) w)) → Q) :
    Pair tri X K [b, c] [e, f] → Q
  | .two p => q p

theorem Prelude.pair_sy (h : Prelude tri X K) {u v : List Letter} : Pair tri X K u v → Pair tri X K v u
  | .three p => .three (h.sy p)
  | .two p => .two fun w => h.sy (p w)

theorem Prelude.pair_sw (h : Prelude tri X K) (g : Letter) {u v : List Letter} (p : Pair tri X K u v) :
    Pair tri X K (Qn.tS qd3 g u) (Qn.tS qd3 g v) := by
  have t : ∀ a : Letter, qd3.tw g a = tau g a := fun a => by cases g <;> cases a <;> rfl
  cases p with
  | three p =>
    have k := h.sw g p
    rw [← t, ← t, ← t, ← t, ← t, ← t] at k
    exact .three k
  | two p =>
    have k := h.sw2 g p
    rw [← t, ← t, ← t, ← t] at k
    exact .two k

theorem Prelude.pair_twn (h : Prelude tri X K) {u v : List Letter} (p : Pair tri X K u v) :
    ∀ w : List Letter, Pair tri X K (twn w u) (twn w v)
  | [] => p
  | g :: w => h.pair_sw g (h.pair_twn p w)

/-- each pair of a list ties the letters -/
def AllTied (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop) : List (List Letter × List Letter) → Prop
  | [] => True
  | p :: l => (Pair tri X K p.1 p.2 → Tied X K) ∧ AllTied tri X K l

theorem mem_tied {u v : List Letter} : ∀ {l : List (List Letter × List Letter)}, AllTied tri X K l →
    memB u v l = true → Pair tri X K u v → Tied X K
  | [], _, k, _ => Bool.noConfusion k
  | _ :: _, c, k, p => by
    cases or_t k with
    | inl k =>
      rw [← leq_eq (and_t k).1, ← leq_eq (and_t k).2] at p
      exact c.1 p
    | inr k => exact mem_tied c.2 k p

theorem Prelude.find (h : Prelude tri X K) {u v : List Letter} {l : List (List Letter × List Letter)}
    (c : AllTied tri X K l) (k : fndB l u v = true) (p : Pair tri X K u v) : Tied X K := by
  obtain ⟨w, k⟩ := anyB_ex k
  cases or_t k with
  | inl k => exact mem_tied c k (h.pair_twn p w)
  | inr k => exact mem_tied c k (h.pair_sy (h.pair_twn p w))

/-- two letters whose permutations differ -/
theorem Prelude.two (h : Prelude tri X K) {b c e f : Letter} (n : hp [b, c] ≠ hp [e, f])
    (p : ∀ w, K (tri (X b) (X c) w) (tri (X e) (X f) w)) : Tied X K := by
  cases or_t (allG_at (allG_at (allG_at (allG_at all2 b) c) e) f) with
  | inl k => exact absurd ((pmB_iff _ _).1 k) n
  | inr k =>
  cases or_t k with
  | inl k =>
    have k := G.eq_of_same k
    subst k
    exact h.one (fun i => n (by rw [i])) (h.k1 (p (X b)))
  | inr k =>
    cases or_t k with
    | inl k =>
      have k := G.eq_of_same k
      subst k
      exact h.one (fun i => n (by rw [i])) (h.cancel_right _ _ _ _ (p (X c)))
    | inr k => exact h.find (l := reps2) ⟨Pair.of_two h.col_xx_yz, Pair.of_two h.col_xy_yx, trivial⟩ k (.two p)


/-- `xxx = yxy`: `xxxyx = zxxxx = zyxyx` -/
theorem Prelude.col_xxx_yxy (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .x)) (tri (X .y) (X .x) (X .y))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .x)))
      (tri (X .z) (X .y) (tri (X .x) (X .y) (X .x))) :=
    h.tr (h.sy (h.cl .x .z _)) <|
    h.po p _ _
  h.two (b := .x) (c := .x) (e := .z) (f := .y) (nomatch ·) (h.f1 e)

/-- `xxx = yyy`: `xxxxx = yyyxx = zyyyx = zxxxx` -/
theorem Prelude.col_xxx_yyy (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .x)) (tri (X .y) (X .y) (X .y))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .x) (X .x)))
      (tri (X .z) (X .x) (tri (X .x) (X .x) (X .x))) :=
    h.tr (h.pf p _ _) <|
    h.tr (h.sy (h.cl .y .z _)) <|
    h.po (h.sw .z p) _ _
  h.one (a := .x) (b := .z) (nomatch ·) (h.cancel_right _ _ _ _ e)

/-- `xxx = yyz`: `xxxyx = zxxxx = zzzyx = xxyyx` -/
theorem Prelude.col_xxx_yyz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .x)) (tri (X .y) (X .y) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .x)))
      (tri (X .x) (X .x) (tri (X .y) (X .y) (X .x))) :=
    h.tr (h.sy (h.cl .x .z _)) <|
    h.tr (h.po (h.sw .x p) _ _) <|
    h.pf (h.sw .y (h.sw .x p)) _ _
  h.one (a := .x) (b := .y) (nomatch ·) (h.cancel_right _ _ _ _ (h.cancel_left _ _ _ _ e))

/-- `xxx = yzz`: `xxyyx = xzzzx = zzzyx = xyyyx` -/
theorem Prelude.col_xxx_yzz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .x)) (tri (X .y) (X .z) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .y) (X .y) (X .x)))
      (tri (X .x) (X .y) (tri (X .y) (X .y) (X .x))) :=
    h.tr (h.sy (h.po (h.sw .y (h.sw .x p)) _ _)) <|
    h.tr (h.cl .z .x _) <|
    h.pf (h.sw .y (h.sw .x p)) _ _
  h.one (a := .x) (b := .y) (nomatch ·) (h.k1 e)

/-- `xxy = yxz`: `xxyzz = yxzzz = yzzzy = zzzxy = zzxxz = xzyxz = xyyzz` -/
theorem Prelude.col_xxy_yxz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .y)) (tri (X .y) (X .x) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .y) (X .z) (X .z)))
      (tri (X .x) (X .y) (tri (X .y) (X .z) (X .z))) :=
    h.tr (h.pf p _ _) <|
    h.tr (h.ce .z .x _) <|
    h.tr (h.cl .z .y _) <|
    h.tr (h.c3 (h.sy (h.sw .x p))) <|
    h.tr (h.pf (h.sw .y (h.sw .x p)) _ _) <|
    h.sy (h.po (h.sw .x (h.sw .y p)) _ _)
  h.one (a := .x) (b := .y) (nomatch ·) (h.k1 e)

/-- `xxy = yyx`: `xyyyzxx = xxyyyxx = yyxyyxx = yyxxxyx = yyzxxxx = zzyxxxx = zzxxxzx = xxzxxzx = xxzzzxx = xzzzyxx =
  xzyyzxx` -/
theorem Prelude.col_xxy_yyx (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .y)) (tri (X .y) (X .y) (X .x))) : Tied X K :=
  have e : K (tri (X .x) (X .y) (tri (X .y) (X .y) (tri (X .z) (X .x) (X .x))))
      (tri (X .x) (X .z) (tri (X .y) (X .y) (tri (X .z) (X .x) (X .x)))) :=
    h.tr (h.sy (h.co .y .x _ _ _)) <|
    h.tr (h.pf p _ _) <|
    h.tr (h.c3 (h.po (h.sw .z p) _ _)) <|
    h.tr (h.c3 (h.sy (h.cl .x .z _))) <|
    h.tr (h.pf (h.sw .x (h.sw .y p)) _ _) <|
    h.tr (h.c3 (h.cl .x .y _)) <|
    h.tr (h.pf (h.sw .y (h.sw .x p)) _ _) <|
    h.tr (h.c3 (h.po (h.sw .x p) _ _)) <|
    h.tr (h.co .z .x _ _ _) <|
    h.c3 (h.pf (h.sw .y p) _ _)
  h.one (a := .y) (b := .z) (nomatch ·) (h.k1 e)

/-- `xxy = yyz`: `xyyxzxx = xxxzzxx = xxxyyzx = zxxxyzx = zzxxxzx = xxyxxzx = xxyyyxx = xyyyzxx` -/
theorem Prelude.col_xxy_yyz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .y)) (tri (X .y) (X .y) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .y) (tri (X .y) (X .x) (tri (X .z) (X .x) (X .x))))
      (tri (X .x) (X .y) (tri (X .y) (X .y) (tri (X .z) (X .x) (X .x)))) :=
    h.tr (h.po (h.sw .z p) _ _) <|
    h.tr (h.c3 (h.sy (h.po (h.sw .x (h.sw .y p)) _ _))) <|
    h.tr (h.sy (h.cl .x .z _)) <|
    h.tr (h.sy (h.co .x .z _ _ _)) <|
    h.tr (h.pf (h.sw .y (h.sw .x p)) _ _) <|
    h.tr (h.c3 (h.sy (h.po (h.sw .z p) _ _))) <|
    h.co .y .x _ _ _
  h.one (a := .x) (b := .y) (nomatch ·) (h.k1 (h.cancel_left _ _ _ _ e))

/-- `xxy = yzx`: `xxyyx = yzxyx = yyyzx = xyyyx` -/
theorem Prelude.col_xxy_yzx (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .y)) (tri (X .y) (X .z) (X .x))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .y) (X .y) (X .x)))
      (tri (X .x) (X .y) (tri (X .y) (X .y) (X .x))) :=
    h.tr (h.pf p _ _) <|
    h.tr (h.sy (h.po (h.sw .x (h.sw .y p)) _ _)) <|
    h.sy (h.cl .y .x _)
  h.one (a := .x) (b := .y) (nomatch ·) (h.k1 e)

/-- `xxy = zxx`: `xxxyx = zxxxx = xxyxx` -/
theorem Prelude.col_xxy_zxx (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .y)) (tri (X .z) (X .x) (X .x))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .x)))
      (tri (X .x) (X .x) (tri (X .y) (X .x) (X .x))) :=
    h.tr (h.sy (h.cl .x .z _)) <|
    h.sy (h.pf p _ _)
  h.two (b := .x) (c := .y) (e := .y) (f := .x) (nomatch ·) (h.f1 (h.cancel_left _ _ _ _ e))

/-- `xxy = zyz`: `xxxyy = xzyzy = xzxxz = yyzxz = yyyyx = yzyyy = xxzyy` -/
theorem Prelude.col_xxy_zyz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .x) (X .y)) (tri (X .z) (X .y) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .y)))
      (tri (X .x) (X .x) (tri (X .z) (X .y) (X .y))) :=
    h.tr (h.po p _ _) <|
    h.tr (h.c3 (h.sy (h.sw .x p))) <|
    h.tr (h.sy (h.pf (h.sw .x (h.sw .y p)) _ _)) <|
    h.tr (h.c3 (h.sy (h.sw .z p))) <|
    h.tr (h.sy (h.ce .y .z _)) <|
    h.sy (h.pf (h.sw .x p) _ _)
  h.one (a := .x) (b := .z) (nomatch ·) (h.cancel_right _ _ _ _ (h.cancel_left _ _ _ _ e))

/-- `xyx = yxz`: `xxxxy = xzxxx = zxyxx = zyxzx = zyzxy = yzxxy` -/
theorem Prelude.col_xyx_yxz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .x)) (tri (X .y) (X .x) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .x) (X .y)))
      (tri (X .y) (X .z) (tri (X .x) (X .x) (X .y))) :=
    h.tr (h.sy (h.ce .x .z _)) <|
    h.tr (h.pf (h.sw .x p) _ _) <|
    h.tr (h.po p _ _) <|
    h.tr (h.c3 (h.sw .x p)) <|
    h.pf (h.sw .y p) _ _
  h.two (b := .x) (c := .x) (e := .y) (f := .z) (nomatch ·) (h.f1 e)

/-- `xyx = yzy`: `xxxxy = xzxxx = yxyxx = yzxzx = yzyxy = xyxxy` -/
theorem Prelude.col_xyx_yzy (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .x)) (tri (X .y) (X .z) (X .y))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .x) (X .y)))
      (tri (X .x) (X .y) (tri (X .x) (X .x) (X .y))) :=
    h.tr (h.sy (h.ce .x .z _)) <|
    h.tr (h.sy (h.pf (h.sw .z p) _ _)) <|
    h.tr (h.sy (h.po (h.sw .y (h.sw .x p)) _ _)) <|
    h.tr (h.c3 (h.sy (h.sw .z p))) <|
    h.sy (h.pf p _ _)
  h.one (a := .x) (b := .y) (nomatch ·) (h.k1 e)

/-- `xyx = yzz`: `xxyyy = xzxzy = zyyzy = zyzxx = yxxxx = xxxzx = xxzyy` -/
theorem Prelude.col_xyx_yzz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .x)) (tri (X .y) (X .z) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .y) (X .y) (X .y)))
      (tri (X .x) (X .x) (tri (X .z) (X .y) (X .y))) :=
    h.tr (h.sy (h.po (h.sw .y (h.sw .x p)) _ _)) <|
    h.tr (h.pf (h.sw .x p) _ _) <|
    h.tr (h.c3 (h.sw .x (h.sw .y p))) <|
    h.tr (h.pf (h.sw .y p) _ _) <|
    h.tr (h.cl .x .y _) <|
    h.c3 (h.sw .x p)
  h.one (a := .y) (b := .z) (nomatch ·) (h.cancel_right _ _ _ _ (h.cancel_left _ _ _ _ e))

/-- `xyx = zxy`: `xyyyy = yyyzy = yyxyz = yzyxz = xyzxz = xyyzx` -/
theorem Prelude.col_xyx_zxy (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .x)) (tri (X .z) (X .x) (X .y))) : Tied X K :=
  have e : K (tri (X .x) (X .y) (tri (X .y) (X .y) (X .y)))
      (tri (X .x) (X .y) (tri (X .y) (X .z) (X .x))) :=
    h.tr (h.cl .y .x _) <|
    h.tr (h.c3 (h.sw .x (h.sw .y p))) <|
    h.tr (h.po (h.sw .z p) _ _) <|
    h.tr (h.pf (h.sw .x (h.sw .y p)) _ _) <|
    h.c3 (h.sw .y (h.sw .x p))
  h.two (b := .y) (c := .y) (e := .z) (f := .x) (nomatch ·) (h.f2 (h.cancel_left _ _ _ _ e))

/-- `xyy = yxx`: `xyzzyxx = xzyyyxx = xyyyxxx = yxxyxxx = yxxxyyx = xxxzyyx = xxxyzzx = zxxxzzx = xzzxzzx = xzzzxxx =
  xyzzzxx` -/
theorem Prelude.col_xyy_yxx (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .y)) (tri (X .y) (X .x) (X .x))) : Tied X K :=
  have e : K (tri (X .x) (X .y) (tri (X .z) (X .z) (tri (X .y) (X .x) (X .x))))
      (tri (X .x) (X .y) (tri (X .z) (X .z) (tri (X .z) (X .x) (X .x)))) :=
    h.tr (h.po (h.sw .x (h.sw .y p)) _ _) <|
    h.tr (h.co .y .z _ _ _) <|
    h.tr (h.pf p _ _) <|
    h.tr (h.c3 (h.po (h.sw .z p) _ _)) <|
    h.tr (h.cl .x .y _) <|
    h.tr (h.c3 (h.po (h.sw .y p) _ _)) <|
    h.tr (h.sy (h.cl .x .z _)) <|
    h.tr (h.pf (h.sw .y (h.sw .x p)) _ _) <|
    h.tr (h.c3 (h.po (h.sw .x p) _ _)) <|
    h.sy (h.co .z .y _ _ _)
  h.one (a := .y) (b := .z) (nomatch ·) (h.cancel_right _ _ _ _ (h.cancel_left _ _ _ _ (h.cancel_left _ _ _ _ e)))

/-- `xyy = yzx`: `xxxyx = zxxxx = xyzxx = xxyyx` -/
theorem Prelude.col_xyy_yzx (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .y)) (tri (X .y) (X .z) (X .x))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .x)))
      (tri (X .x) (X .x) (tri (X .y) (X .y) (X .x))) :=
    h.tr (h.sy (h.cl .x .z _)) <|
    h.tr (h.pf (h.sw .y (h.sw .x p)) _ _) <|
    h.sy (h.po p _ _)
  h.one (a := .x) (b := .y) (nomatch ·) (h.cancel_right _ _ _ _ (h.cancel_left _ _ _ _ e))

/-- `xyy = yzz`: `xyxzzxx = xyyxxxx = yzzxxxx = yzxxxyx = yxxxyyx = xzzxyyx = xzzzxxx = xyzzzxx` -/
theorem Prelude.col_xyy_yzz (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .y)) (tri (X .y) (X .z) (X .z))) : Tied X K :=
  have e : K (tri (X .x) (X .y) (tri (X .x) (X .z) (tri (X .z) (X .x) (X .x))))
      (tri (X .x) (X .y) (tri (X .z) (X .z) (tri (X .z) (X .x) (X .x)))) :=
    h.tr (h.c3 (h.sy (h.pf (h.sw .z p) _ _))) <|
    h.tr (h.pf p _ _) <|
    h.tr (h.c3 (h.cl .x .z _)) <|
    h.tr (h.co .x .z _ _ _) <|
    h.tr (h.pf (h.sw .z p) _ _) <|
    h.tr (h.c3 (h.sy (h.po (h.sw .y (h.sw .x p)) _ _))) <|
    h.sy (h.co .z .y _ _ _)
  h.one (a := .x) (b := .z) (nomatch ·) (h.cancel_right _ _ _ _ (h.cancel_left _ _ _ _ e))

/-- `xyy = zyx`: `xxyyz = xzyxz = xzzxx = yzxxx = yxxxy = xxxzy = xxyzz` -/
theorem Prelude.col_xyy_zyx (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .y)) (tri (X .z) (X .y) (X .x))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .y) (X .y) (X .z)))
      (tri (X .x) (X .x) (tri (X .y) (X .z) (X .z))) :=
    h.tr (h.po p _ _) <|
    h.tr (h.c3 (h.sy (h.sw .y (h.sw .x p)))) <|
    h.tr (h.pf (h.sw .x p) _ _) <|
    h.tr (h.ce .x .z _) <|
    h.tr (h.cl .x .y _) <|
    h.c3 (h.sy (h.sw .x (h.sw .y p)))
  h.one (a := .y) (b := .z) (nomatch ·) (h.k1 (h.cancel_left _ _ _ _ e))

/-- `xyz = yzx`: `xxxyz = zxxxz = zyxxx = xzyxx = xxzyx = xxxzy` -/
theorem Prelude.col_xyz_yzx (h : Prelude tri X K)
    (p : K (tri (X .x) (X .y) (X .z)) (tri (X .y) (X .z) (X .x))) : Tied X K :=
  have e : K (tri (X .x) (X .x) (tri (X .x) (X .y) (X .z)))
      (tri (X .x) (X .x) (tri (X .x) (X .z) (X .y))) :=
    h.tr (h.sy (h.cl .x .z _)) <|
    h.tr (h.sy (h.ce .x .y _)) <|
    h.tr (h.sy (h.pf (h.sw .x p) _ _)) <|
    h.tr (h.sy (h.po (h.sw .x p) _ _)) <|
    h.c3 (h.sy (h.sw .x p))
  h.two (b := .y) (c := .z) (e := .z) (f := .y) (nomatch ·) (h.f2 (h.cancel_left _ _ _ _ e))

theorem Prelude.reps (h : Prelude tri X K) : AllTied tri X K reps3 :=
⟨Pair.of_three h.col_xxx_yxy, Pair.of_three h.col_xxx_yyy, Pair.of_three h.col_xxx_yyz, Pair.of_three
    h.col_xxx_yzz, Pair.of_three h.col_xxy_yxz, Pair.of_three h.col_xxy_yyx, Pair.of_three h.col_xxy_yyz,
    Pair.of_three h.col_xxy_yzx, Pair.of_three h.col_xxy_zxx, Pair.of_three h.col_xxy_zyz, Pair.of_three
    h.col_xyx_yxz, Pair.of_three h.col_xyx_yzy, Pair.of_three h.col_xyx_yzz, Pair.of_three h.col_xyx_zxy,
    Pair.of_three h.col_xyy_yxx, Pair.of_three h.col_xyy_yzx, Pair.of_three h.col_xyy_yzz, Pair.of_three
    h.col_xyy_zyx, Pair.of_three h.col_xyz_yzx, trivial⟩

/-- three letters whose permutations differ, but for `a b a ~ d b d` -/
theorem Prelude.three (h : Prelude tri X K) {a b c d e f : Letter} (n : hp [a, b, c] ≠ hp [d, e, f])
    (x : ¬ Exc a b c d e f) (p : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f))) : Tied X K := by
  cases or_t (allG_at (allG_at (allG_at (allG_at (allG_at (allG_at all3 a) b) c) d) e) f) with
  | inl k => exact absurd ((pmB_iff _ _).1 k) n
  | inr k =>
  cases or_t k with
  | inl k => exact absurd ((excB_iff a b c d e f).1 k) x
  | inr k =>
  cases or_t k with
  | inl k =>
    have k := G.eq_of_same k
    subst k
    exact h.two (fun i => n (congrArg (Pm.comp (Tristar3.Bridge.tau a)) i)) (h.f2 p)
  | inr k =>
    cases or_t k with
    | inl k =>
      have k := G.eq_of_same k
      subst k
      refine h.two (fun i => n ?_) (h.f1 (s := tri (X c) (X c) (X c)) (h.pf p (X c) (X c)))
      exact (hp_app [a, b] [c]).trans ((congrArg (Pm.comp · (hp [c])) i).trans (hp_app [d, e] [c]).symm)
    | inr k => exact h.find h.reps k (.three p)

end

section
variable {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop}

/-- **Self-similarity** (Theorem 5.8 at the cubes and the fifth powers, Metatheorem 4.2(5)). The eleven rules hold again at
the `m`-th powers of the three words, `m = 2i + 1`, at each odd `m` up to 21, and with them every theorem of this section.
Each clause at each `m` has a derivation of its own; `power_level` is the statement at every odd `m`. -/
theorem power_levels (h : Prelude tri X K) {i : Nat} (hi : i ≤ 10) : Prelude tri (fun a => oddPower tri (X a) i) K := by
  match i with
  | 0 => exact h
  | 1 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl3_FT _ _) _)
      (h.lines (@LinearLevels.lvl3_BT _ _) _) (h.lines (@LinearLevels.lvl3_TF _ _) _)
      (h.lines (@LinearLevels.lvl3_BF _ _) _) (h.lines (@LinearLevels.lvl3_TB _ _) _)
      (h.lines (@LinearLevels.lvl3_FB _ _) _)
  | 2 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl5_FT _ _) _)
      (h.lines (@LinearLevels.lvl5_BT _ _) _) (h.lines (@LinearLevels.lvl5_TF _ _) _)
      (h.lines (@LinearLevels.lvl5_BF _ _) _) (h.lines (@LinearLevels.lvl5_TB _ _) _)
      (h.lines (@LinearLevels.lvl5_FB _ _) _)
  | 3 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl7_FT _ _) _)
      (h.lines (@LinearLevels.lvl7_BT _ _) _) (h.lines (@LinearLevels.lvl7_TF _ _) _)
      (h.lines (@LinearLevels.lvl7_BF _ _) _) (h.lines (@LinearLevels.lvl7_TB _ _) _)
      (h.lines (@LinearLevels.lvl7_FB _ _) _)
  | 4 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl9_FT _ _) _)
      (h.lines (@LinearLevels.lvl9_BT _ _) _) (h.lines (@LinearLevels.lvl9_TF _ _) _)
      (h.lines (@LinearLevels.lvl9_BF _ _) _) (h.lines (@LinearLevels.lvl9_TB _ _) _)
      (h.lines (@LinearLevels.lvl9_FB _ _) _)
  | 5 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl11_FT _ _) _)
      (h.lines (@LinearLevels.lvl11_BT _ _) _) (h.lines (@LinearLevels.lvl11_TF _ _) _)
      (h.lines (@LinearLevels.lvl11_BF _ _) _) (h.lines (@LinearLevels.lvl11_TB _ _) _)
      (h.lines (@LinearLevels.lvl11_FB _ _) _)
  | 6 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl13_FT _ _) _)
      (h.lines (@LinearLevels.lvl13_BT _ _) _) (h.lines (@LinearLevels.lvl13_TF _ _) _)
      (h.lines (@LinearLevels.lvl13_BF _ _) _) (h.lines (@LinearLevels.lvl13_TB _ _) _)
      (h.lines (@LinearLevels.lvl13_FB _ _) _)
  | 7 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl15_FT _ _) _)
      (h.lines (@LinearLevels.lvl15_BT _ _) _) (h.lines (@LinearLevels.lvl15_TF _ _) _)
      (h.lines (@LinearLevels.lvl15_BF _ _) _) (h.lines (@LinearLevels.lvl15_TB _ _) _)
      (h.lines (@LinearLevels.lvl15_FB _ _) _)
  | 8 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl17_FT _ _) _)
      (h.lines (@LinearLevels.lvl17_BT _ _) _) (h.lines (@LinearLevels.lvl17_TF _ _) _)
      (h.lines (@LinearLevels.lvl17_BF _ _) _) (h.lines (@LinearLevels.lvl17_TB _ _) _)
      (h.lines (@LinearLevels.lvl17_FB _ _) _)
  | 9 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl19_FT _ _) _)
      (h.lines (@LinearLevels.lvl19_BT _ _) _) (h.lines (@LinearLevels.lvl19_TF _ _) _)
      (h.lines (@LinearLevels.lvl19_BF _ _) _) (h.lines (@LinearLevels.lvl19_TB _ _) _)
      (h.lines (@LinearLevels.lvl19_FB _ _) _)
  | 10 =>
    exact mk_prelude h.toCore (h.lines (@LinearLevels.lvl21_FT _ _) _)
      (h.lines (@LinearLevels.lvl21_BT _ _) _) (h.lines (@LinearLevels.lvl21_TF _ _) _)
      (h.lines (@LinearLevels.lvl21_BF _ _) _) (h.lines (@LinearLevels.lvl21_TB _ _) _)
      (h.lines (@LinearLevels.lvl21_FB _ _) _)
  | n + 11 => exact absurd (Nat.le_trans (Nat.le_add_left 11 n) hi) (Nat.not_succ_le_self 10)

/-- **The cubes multiply as `S₃`** (Metatheorem 4.4(1), Metatheorem 7.4(4)), in front of every word: `a³ b³ a³ ~ a⁶ c³` with
`c = τ_a(b)`, and `a³ b³ a³ ~ b³ a³ b³`, the Coxeter relation of type `A2`. The square of a cube is the sixth power of
`every_word`. -/
theorem cubes_S3 (h : Prelude tri X K) (a b : Letter) (v w : W) :
    K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) (tri (X (tau a b)) (X (tau a b)) (tri (X (tau a b)) v w))))) ∧
      K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X b) (X b) (tri (X b) (X a) (tri (X a) (X a) (tri (X b) (X b) (tri (X b) v w))))) := by
  have k : ∀ a b : Letter, K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
      (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) (tri (X (tau a b)) (X (tau a b)) (tri (X (tau a b)) v w))))) :=
    fun a b => h.tr (h.c3 (h.c3 (h.co a b _ _ _))) <| h.tr (h.c3 (h.c3 (h.cl a b _))) (h.c3 (h.co a b _ _ _))
  refine ⟨k a b, h.tr (k a b) (h.tr ?_ (h.sy (k b a)))⟩
  have e : tau b a = tau a b := by cases a <;> cases b <;> rfl
  rw [e]
  exact (every_word h a b _).2.2.1

/-- **The dual braid relations** (Theorem 5.20). At the words `X' = xxz`, `Y' = yyx`, `Z' = zzy` the rules derive
`Y' X' ~ X' Z' ~ Z' Y'`, in front of every word and behind every word. -/
theorem merge_relations (h : Prelude tri X K) (w : W) :
    let m := fun a : Letter => tri (X a) (X a) (X (rot a))
    (K (tri (m .y) (m .x) w) (tri (m .x) (m .z) w) ∧ K (tri (m .x) (m .z) w) (tri (m .z) (m .y) w)) ∧
      K (tri w (m .y) (m .x)) (tri w (m .x) (m .z)) ∧ K (tri w (m .x) (m .z)) (tri w (m .z) (m .y)) :=
  ⟨⟨@Tristar3.Spine.Kernel.mq_F1 W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .y (fun e => nomatch e)) (h.clause .z .x (fun e => nomatch e)) h.euclid h.assoc w,
    @Tristar3.Spine.Kernel.mq_F2 W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .y .z (fun e => nomatch e)) (h.clause .z .x (fun e => nomatch e)) h.euclid h.assoc w⟩,
    @Tristar3.Spine.Kernel.mq_B1 W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .x .y (fun e => nomatch e)) (h.clause .z .x (fun e => nomatch e)) h.euclid h.assoc w,
    @Tristar3.Spine.Kernel.mq_B2 W tri (X .y) (X .z) (X .x) K h.compat h.cancel_left h.cancel_right (h.clause .y .z (fun e => nomatch e)) (h.clause .z .x (fun e => nomatch e)) h.euclid h.assoc w⟩

/-- **The premises of three letters** (Metatheorem 6.3(4)): each of the 240 premises of `collapse_three` gives a tie of every
two of the three words, by a derivation from the rules. -/
theorem collapse_words (h : Prelude tri X K) {a b c d e f : Letter} (n : perm [a, b, c] ≠ perm [d, e, f])
    (m : ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d)) (k : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f)))
    (g g' : Letter) : K (X g) (X g') := by
  rw [perm_hp, perm_hp] at n
  have t := h.three n m k
  have r := Base6.refl h.euclid h.assoc h.cancel_left
  have x : ∀ g : Letter, K (X .x) (X g)
    | .x => r _
    | .y => t.1
    | .z => h.tr t.1 t.2
  exact h.tr (h.sy (x g)) (x g')

end

/-! The presentations are least (Metatheorem 2.6(1, 2), in part), over the words of the three letters. -/

/-- The cube clause of `p`, as a pair of words. -/
def clause (p : Letter × Letter) : Word Letter × Word Letter := (lhs Word.tri Word.letter p, rhs Word.tri Word.letter p)

/-- What the core derives from premises is the least relation of the library. -/
theorem derives_five {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives (Core Word.tri) P u v ↔ Least5P (libs P) (lib u) (lib v) := by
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

/-- With the core, the three clauses of a rotation of the letters give no other clause. -/
theorem rotation_alone {a b : Letter} (n : a ≠ b) :
    (Derives (Core Word.tri) [clause (.x, .z), clause (.y, .x), clause (.z, .y)] (clause (a, b)).1 (clause (a, b)).2 →
        b = rot a) ∧
      (Derives (Core Word.tri) [clause (.x, .y), clause (.y, .z), clause (.z, .x)] (clause (a, b)).1 (clause (a, b)).2 →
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

/-- With the core, two clauses give no third one that is not with them in a rotation. So each of the three clauses of
`three_clauses` is needed. -/
theorem two_clauses {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) (rp : r ≠ p)
    (rq : r ≠ q) (n : ¬ Cyclic p q r) :
    ¬ Derives (Core Word.tri) [clause p, clause q] (clause r).1 (clause r).2 := fun h => by
  have k : Least5P [lib2 (clause p), lib2 (clause q)] (lib (clause r).1) (lib (clause r).2) := derives_five.1 h
  rw [lib_clause, lib_clause, lib_lhs, lib_rhs] at k
  refine clause_alone hp hq hr rp rq (fun e => n (.inl ?_)) (fun e => n (.inr ?_)) k
  · rw [rot_eq, rot_eq, rot_eq]; exact e
  · rw [rot_eq, rot_eq, rot_eq]; exact e

end TernaryKernel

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
#print axioms TernaryKernel.congruence
#print axioms TernaryKernel.three_clauses
#print axioms TernaryKernel.every_word
#print axioms TernaryKernel.power_levels
#print axioms TernaryKernel.cubes_S3
#print axioms TernaryKernel.merge_relations
#print axioms TernaryKernel.collapse_words
#print axioms TernaryKernel.rotation_alone
#print axioms TernaryKernel.two_clauses
