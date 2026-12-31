module

/-!
# The metatheorems of the ternary kernel: what the twelve laws derive and where they stop

This is the first of the two Palomar entries of the metatheorems of the article "A self-similar ternary kernel: the laws
of three letters under one ternary product" (doi:10.5281/zenodo.25063756); the numbers are those of the article. **Its
proofs use induction**: on words, on strings, on derivations and on numbers, with the inductive types and the library of
Lean's core. The theorems are about the laws, proved by ordinary mathematics; the last section says what the laws give at
any three words of any type. The second entry is `palomar/Second/Challenge.lean`. The derivations, from the twelve
laws alone and with no induction, are the entries of the folder `lean/`.

The kernel has one ternary operation `[u c w]` and one relation `~` on the words, the closed terms over the letters; a
pair `u ~ v` is called a tie. The prelude is twelve laws (Definition 2.4): the core, six Horn laws that name no letter
(compatibility and cancellation in the middle place, symmetry, the two links of ternary associativity, transitivity), and
the six cube clauses `b a³ ~ a³ τ_a(b)`, each in front of its pivot, at the transpositions `x`, `y`, `z` of `S₃`. The
eleven laws, with left and right cancellation and the Euclidean rule in place of middle cancellation, symmetry,
transitivity and the second link, hold of the same relations (`twelve_eleven`), so the two forms derive the same.

An involutory quandle is a set `X` with an involution `τ_a` for each element `a`, such that `τ_a(a) = a` and
`τ_(τ_a(b)) = τ_a τ_b τ_a`; the reflections of a Coxeter group, under conjugation, are one. At an odd exponent `k`, the
core with the clauses `b a^k ~ a^k τ_a(b)` and one central power derives the equalities of the largest cancellative
quotient of the monoid

  `M_k(X) = ⟨X | b a^k = a^k τ_a(b), a^(2k) = b^(2k)⟩⁺`.

The prelude is the case of the three letters at `k = 3`, where that quotient is the monoid itself.

**One invariant.** Over any involutory quandle and at any odd `k`, the rules derive `u ~ v` exactly when the two strings
have one length and one image under a homomorphism into the free product of cyclic groups of order `k` extended by the
group of the quandle (4.3(1), (4), `quandle_invariant`). The twelve laws derive exactly the equalities of the
cancellative monoid `Q6 = M_3({x, y, z})`, whose elements of each length are counted (2.6(3), 4.4, `word_problem`,
`letters_apart`, `q6_cancel`, `q6_number`). With finitely many premises they derive exactly the equalities of a quotient
of its group (4.6, `premises`, `models`). The dual braid monoid of three strands embeds in `Q6` (5.15, `merge_embeds`).

**Endomorphisms and power maps.** The group of `Q6` modulo its central sixth power is the amalgam of `S₃` and `ℤ/6`
over `ℤ/2` (4.5(1), `amalgam_factors`, `amalgam`). Its endomorphisms are, up to conjugation, the identity, the cube, the
fifth power and the maps constant on the generators (5.8(3), `endomorphisms`, `endomorphisms_apart`). Where some `τ_a`
is not the identity, the maps `a ↦ a^m` that keep the relations of `M_k(X)` are the odd ones and the multiples of `2k`;
the odd ones below `2k`, other than `k`, form pairs `m`, `2k - m`, exactly one pair at `k = 3` alone;
on `Q6` the power map is one to one at `m ≡ 1, 5` modulo six, and at `m ≡ 3` it keeps the length and the permutation
alone (4.3(5), `power_level`, `keeps_iff`, `one_pair`, `power_injective`, `power_three`).

**One more tie.** Let `u`, `v` be strings of one length whose images in `S₃` differ. A group in which the six relations
and `u = v` hold with the generators distinct is not residually solvable (6.7(2), `not_residually_solvable`,
`residually_solvable_iff`). At length three, `u ~ v` makes the letters congruent at 240 of the 243 such pairs, and the
three others are named (6.3(4), `collapse_two`, `collapse_three`, `collapse_count`, `exceptions`); at any three words of
any type that hold the twelve laws, each of the 240 premises ties every two of them (`collapse_words`). A premise read
backwards need not follow, at every odd length from five on (6.12(2), (3), `reversal_fails`). The Coxeter relations of
the trees `D4` and `A4` can be imposed with the letters apart (7.4(4), (6), `coxeter_D4`, `coxeter_A4`). What the laws
derive holds at any three words of any type ((M2) of Section 3, `derives_at`). With the core, the three clauses of a
rotation of the letters give no other, and two clauses give no third one that is not with them in a rotation (2.6(1),
(2), `rotation_alone`, `two_clauses`).

**Any three words.** At any three words of any type, the core gives a congruence for the operation in all its places (2.4,
`congruence`), and with any three clauses that are not those of a rotation it gives the other three, eighteen presentations
by nine laws (2.5(2), `three_clauses`). The twelve laws give each clause and the equality of the sixth powers in front of
every word and behind it (2.5, 3.5, 3.6, `every_word`), the twelve laws again at the powers of the three words with one odd
exponent, whatever it is (3.7(1), 5.7, `power_levels`), the products of the cubes, which are those of `S₃` (3.2, 4.5(1),
`cubes_S3`), and the relations of the dual braid monoid at `x x z`, `y y x`, `z z y` (5.19, `merge_relations`).
-/

@[expose] public section

/-! ## The basic objects

The three letters, the group `S₃` and groups on a type. The file imports nothing, so these are written out. -/

namespace Tristar3.Bridge

/-- The three letters. -/
inductive G : Type where
  | x | y | z

set_option genInjectivity false in
/-- The six permutations of the letters: the identity, the exchange `tx` of `y` and `z`, the exchanges `ty` and `tz`, the
rotation `tn : x ↦ y ↦ z ↦ x`, and its inverse `tm`. -/
inductive Pm : Type where
  | e | tx | ty | tz | tn | tm

/-- The composite `p ∘ q` in `S₃`: `q` first, then `p`. -/
def Pm.comp : Pm → Pm → Pm
  | .e, .e => .e | .e, .tx => .tx | .e, .ty => .ty | .e, .tz => .tz | .e, .tn => .tn | .e, .tm => .tm
  | .tx, .e => .tx | .tx, .tx => .e | .tx, .ty => .tn | .tx, .tz => .tm | .tx, .tn => .ty | .tx, .tm => .tz
  | .ty, .e => .ty | .ty, .tx => .tm | .ty, .ty => .e | .ty, .tz => .tn | .ty, .tn => .tz | .ty, .tm => .tx
  | .tz, .e => .tz | .tz, .tx => .tn | .tz, .ty => .tm | .tz, .tz => .e | .tz, .tn => .tx | .tz, .tm => .ty
  | .tn, .e => .tn | .tn, .tx => .tz | .tn, .ty => .tx | .tn, .tz => .ty | .tn, .tn => .tm | .tn, .tm => .e
  | .tm, .e => .tm | .tm, .tx => .ty | .tm, .ty => .tz | .tm, .tz => .tx | .tm, .tn => .e | .tm, .tm => .tn

set_option genInjectivity false in
/-- A group on a type: its product, unit and inverse, and its laws. -/
structure Gp (α : Type) where
  mul : α → α → α
  one : α
  inv : α → α
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- The product of a list of elements of a group. -/
def Gp.pr {α : Type} (g : Gp α) (l : List α) : α := l.foldr g.mul g.one

/-- The derived series of a group: every element at `0`, and at `n + 1` the subgroup generated by the commutators of the
elements at `n`. -/
inductive Dn {α : Type} (g : Gp α) : Nat → α → Prop where
  | all (a : α) : Dn g 0 a
  | comm {n : Nat} {a b : α} : Dn g n a → Dn g n b → Dn g (n + 1) (g.pr [a, b, g.inv a, g.inv b])
  | one (n : Nat) : Dn g (n + 1) g.one
  | mul {n : Nat} {a b : α} : Dn g (n + 1) a → Dn g (n + 1) b → Dn g (n + 1) (g.mul a b)
  | inv {n : Nat} {a : α} : Dn g (n + 1) a → Dn g (n + 1) (g.inv a)

/-- Residually solvable: only the unit lies in every member of the derived series. -/
def RSolv {α : Type} (g : Gp α) : Prop := ∀ c, (∀ n, Dn g n c) → c = g.one

end Tristar3.Bridge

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

/-- **The two forms of the prelude hold of the same relations** (Definition 2.4 and the derivations after it). At any three
words of any type, a relation holds the twelve laws exactly when it holds the eleven. -/
theorem twelve_eleven {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop} :
    Laws tri X K ↔ ElevenLaws tri X K := sorry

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

/-- **One invariant decides the rules** (Metatheorem 4.3(1), (4)). Over any involutory quandle and at any odd exponent, the rules
derive a tie of two words exactly when the invariant agrees at their strings. -/
theorem quandle_invariant {q : Quandle X} {j : Nat} {u v : Word X} :
    Derives (Rules q j) [] u v ↔ SameInvariant q j u.str v.str := sorry

end

/-! ## The monoid `Q6` of the twelve laws (Metatheorems 2.6(3), 4.4, 4.6) -/

/-- The relations of `Q6 = ⟨x, y, z | b a³ = a³ τ_a(b), x⁶ = y⁶ = z⁶⟩⁺`, the monoid `M_3` of the three letters. -/
abbrev Q6 : List Letter → List Letter → Prop := MonoidRel letters 1

/-- **The classes of the prelude** (Metatheorem 4.4(1)). The twelve laws derive a tie of two words exactly when their
strings are equal in `Q6`. -/
theorem word_problem {u v : Word Letter} : Derives Twelve [] u v ↔ Pres Q6 u.str v.str := sorry

/-- The twelve laws tie no two letters, so they do not collapse (Metatheorem 2.6(3)). -/
theorem letters_apart {a b : Letter} (h : a ≠ b) : ¬ Derives Twelve [] (.letter a) (.letter b) := sorry

/-- `Q6` is cancellative (Metatheorem 4.4(1)). -/
theorem q6_cancel (w : List Letter) {u v : List Letter} :
    (Pres Q6 (w ++ u) (w ++ v) → Pres Q6 u v) ∧ (Pres Q6 (u ++ w) (v ++ w) → Pres Q6 u v) := sorry

/-- The sequence `0, 3, 9, 27, 75, 207, ...`: at `n`, `((1 + √3)^(n+1) + (1 - √3)^(n+1)) / 2 - 1`. -/
def num : Nat → Nat
  | 0 => 0
  | 1 => 3
  | n + 2 => 2 * num (n + 1) + 2 * num n + 3

/-- `Q6` has `num (n + 1)` elements of length `n + 1` (Metatheorem 4.4(2)): a list of `num (n + 1)` strings of `n + 1`
letters, no two equal in `Q6`, to one of which every string of `n + 1` letters is equal. -/
theorem q6_number (n : Nat) : ∃ l : List (List Letter), l.length = num (n + 1) ∧ (∀ w, w ∈ l → w.length = n + 1) ∧
    l.Pairwise (fun u v => ¬ Pres Q6 u v) ∧ ∀ w : List Letter, w.length = n + 1 → ∃ v, v ∈ l ∧ Pres Q6 w v := sorry

/-- A string of letters as a string of letters `(a, false)` and inverses `(a, true)`. -/
def pos (s : List Letter) : List (Letter × Bool) := s.map fun a => (a, false)

/-- The relations of the group of `Q6` with the ties of a list `P` as further relations. -/
inductive GroupRel (P : List (Word Letter × Word Letter)) : List (Letter × Bool) → List (Letter × Bool) → Prop where
  | inv (a : Letter) (e : Bool) : GroupRel P [(a, e), (a, !e)] []
  | q6 {s t : List Letter} : Q6 s t → GroupRel P (pos s) (pos t)
  | prem {p : Word Letter × Word Letter} : p ∈ P → GroupRel P (pos p.1.str) (pos p.2.str)

/-- **Premises** (Metatheorem 4.6(2)). The twelve laws with finitely many premises derive a tie of two words exactly when
their strings are equal in the group of `Q6` with the premises as further relations. -/
theorem premises {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Twelve P u v ↔ Pres (GroupRel P) (pos u.str) (pos v.str) := sorry

/-- **Models on the words** (Metatheorem 4.6(1)). A relation that holds the twelve laws ties two words exactly when they are
equal in the group of `Q6` with finitely many pairs that it ties as further relations. -/
theorem models {K : Word Letter → Word Letter → Prop} (h : Twelve K) (u v : Word Letter) :
    K u v ↔ ∃ P : List (Word Letter × Word Letter),
      (∀ p : Word Letter × Word Letter, p ∈ P → K p.1 p.2) ∧ Pres (GroupRel P) (pos u.str) (pos v.str) := sorry

/-! ## The dual braid monoid of three strands (Metatheorem 5.15) -/

/-- The relations of the dual braid monoid of three strands, `⟨x, y, z | yx = xz = zy⟩⁺`, the monoid of Birman, Ko and Lee
on its band generators. -/
inductive DualBraid : List Letter → List Letter → Prop where
  | yx_xz : DualBraid [.y, .x] [.x, .z]
  | xz_zy : DualBraid [.x, .z] [.z, .y]

/-- The map `x ↦ xxz`, `y ↦ yyx`, `z ↦ zzy`, on strings. -/
def merge (s : List Letter) : List Letter := s.flatMap fun a => [a, a, rot a]

/-- **The dual braid monoid of three strands embeds in `Q6`**: the map `x ↦ xxz`, `y ↦ yyx`, `z ↦ zzy` is a well-defined
and injective homomorphism. -/
theorem merge_embeds {u v : List Letter} : Pres Q6 (merge u) (merge v) ↔ Pres DualBraid u v := sorry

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

/-- The two factors: the cubes of the letters generate a copy of `S₃` in `G₀`, and `x` has order six there. They share
`cubes .tx = x³`. -/
theorem amalgam_factors : (∀ p q : S3, Pres G0 (cubes p ++ cubes q) (cubes (p.comp q))) ∧
    (∀ p q : S3, Pres G0 (cubes p) (cubes q) → p = q) ∧
    ∀ n, 0 < n → n < 6 → ¬ Pres G0 (List.replicate n .x) [] := sorry

/-- **`G₀` is the amalgam of `S₃` and `ℤ/6` over `ℤ/2`** (Metatheorem 4.5(1)), by its universal property: a homomorphism `f`
from `S₃` to a group and an element `c` with `c³ = f (swap x)` extend to a homomorphism from `G₀`, given by its values `X`
at the letters, in exactly one way. -/
theorem amalgam {A : Type} {g : Group A} {f : S3 → A} {c : A} (hf : ∀ p q, f (p.comp q) = g.mul (f p) (f q))
    (hc : g.pr [c, c, c] = f (swap .x)) :
    ∃ X : Letter → A, ((∀ s t, Pres G0 s t → g.pr (s.map X) = g.pr (t.map X)) ∧
        (∀ p, g.pr ((cubes p).map X) = f p) ∧ X .x = c) ∧
      ∀ X' : Letter → A, (∀ s t, Pres G0 s t → g.pr (s.map X') = g.pr (t.map X')) →
        (∀ p, g.pr ((cubes p).map X') = f p) → X' .x = c → ∀ a, X' a = X a := sorry

/-- An endomorphism of `G₀`, given by a string `f a` for each letter `a`: the relations hold at the three strings. -/
def Endo (f : Letter → List Letter) : Prop := ∀ s t, G0 s t → Pres G0 (s.flatMap f) (t.flatMap f)

/-- **The endomorphisms of `G₀`** (Metatheorem 5.8(3)). They are the maps constant at an element whose sixth power is the
unit and, up to conjugation, the identity, the cube and the fifth power, `a ↦ a^m` at `m = 1, 3, 5`. -/
theorem endomorphisms {f : Letter → List Letter} :
    Endo f ↔ (∃ w, Pres G0 (w ++ (w ++ (w ++ (w ++ (w ++ w))))) [] ∧ ∀ a, Pres G0 (f a) w) ∨
      ∃ m, (m = 1 ∨ m = 3 ∨ m = 5) ∧ ∃ k k', Pres G0 (k ++ k') [] ∧
        ∀ a, Pres G0 (f a) (k ++ (List.replicate m a ++ k')) := sorry

/-- The kinds are apart: two of the conjugates of `a ↦ a^m`, `m = 1, 3, 5`, that agree at a letter have one `m`, and none is
constant. -/
theorem endomorphisms_apart {m n : Nat} (hm : m = 1 ∨ m = 3 ∨ m = 5) (hn : n = 1 ∨ n = 3 ∨ n = 5)
    {k k' l l' : List Letter} (h : Pres G0 (k ++ k') []) (h' : Pres G0 (l ++ l') []) :
    (∀ a, Pres G0 (k ++ (List.replicate m a ++ k')) (l ++ (List.replicate n a ++ l')) → m = n) ∧
      ¬ Pres G0 (k ++ (List.replicate m .x ++ k')) (k ++ (List.replicate m .y ++ k')) := sorry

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

/-- Every odd power map carries derived ties to derived ties: what the rules derive, they derive again with each letter
replaced by its `(2i+1)`-th power. -/
theorem power_level {q : Quandle X} {j : Nat} (i : Nat) {u v : Word X} (h : Derives (Rules q j) [] u v) :
    Derives (Rules q j) [] (u.power i) (v.power i) := sorry

/-- Where some involution moves a letter, the power maps that keep `M_k(X)` are the odd ones and the multiples of `2k`. -/
theorem keeps_iff {q : Quandle X} {j : Nat} {a b : X} (hab : q.tau a b ≠ b) {m : Nat} :
    Keeps q j m ↔ (∃ i, m = odd i) ∨ ∃ i, m = i * (odd j + odd j) := sorry

/-- The exponents `m` and `2k - m` are kept together. The pairs of the duality `m ↦ 2k - m`, by their members `m < k`: there
is exactly one exactly at `k = 3`. -/
theorem one_pair {q : Quandle X} {j : Nat} {a b : X} (hab : q.tau a b ≠ b) :
    (∃ m, (1 ≤ m ∧ m < odd j ∧ Keeps q j m) ∧ ∀ n, 1 ≤ n → n < odd j → Keeps q j n → n = m) ↔ odd j = 3 := sorry

end

/-- The permutation of a string: the product in `S₃` of the exchanges of its letters. -/
def perm (s : List Letter) : S3 := s.foldr (fun a p => (swap a).comp p) .e

/-- On `Q6` the power map is one to one at `m ≡ 1, 5` modulo six. -/
theorem power_injective {m n : Nat} (h : m = n * 6 + 1 ∨ m = n * 6 + 5) {s t : List Letter} :
    Pres Q6 (power m s) (power m t) ↔ Pres Q6 s t := sorry

/-- At `m ≡ 3` modulo six it identifies exactly the strings of one length and one permutation. -/
theorem power_three {m n : Nat} (h : m = n * 6 + 3) {s t : List Letter} :
    Pres Q6 (power m s) (power m t) ↔ perm s = perm t ∧ s.length = t.length := sorry

/-! ## One more tie: residually solvable models (Metatheorem 6.7(2)) -/

/-- The six cube relations `b a³ = a³ τ_a(b)` at three elements `X x`, `X y`, `X z` of a group. -/
def CubeRelations {α : Type} (g : Group α) (X : Letter → α) : Prop :=
  ∀ a b, g.pr [X b, X a, X a, X a] = g.pr [X a, X a, X a, X (tau a b)]

/-- **A premise whose two words have different permutations forces, where the letters stay apart, a group that is not
residually solvable.** Let `u`, `v` be strings of one length whose permutations differ. A group with the cube relations at
three elements, not all equal, at which `u` and `v` have one product, is not residually solvable. -/
theorem not_residually_solvable {α : Type} {g : Group α} {X : Letter → α} (h : CubeRelations g X) {u v : List Letter}
    (hl : u.length = v.length) (hs : perm u ≠ perm v) (e : g.pr (u.map X) = g.pr (v.map X)) (ha : X .x ≠ X .y) :
    ¬ Tristar3.Bridge.RSolv g := sorry

/-- At strings of one length, this holds exactly at the pairs whose permutations differ: these are the pairs at which every
residually solvable group with the cube relations and `u = v` makes the three elements equal. -/
theorem residually_solvable_iff {u v : List Letter} (hl : u.length = v.length) :
    perm u ≠ perm v ↔ ∀ (α : Type) (g : Group α) (X : Letter → α), CubeRelations g X → Tristar3.Bridge.RSolv g →
      g.pr (u.map X) = g.pr (v.map X) → X .x = X .y ∧ X .y = X .z := sorry

/-! ## One more tie of two words of three letters (Metatheorem 6.3(4)) -/

/-- The word `[a b c]`. -/
def word3 (a b c : Letter) : Word Letter := .tri (.letter a) (.letter b) (.letter c)

/-- The twelve laws with the premise `u ~ v` tie every two letters: the premise collapses the theory. -/
def Collapse (u v : Word Letter) : Prop := ∀ a b : Letter, Derives Twelve [(u, v)] (.letter a) (.letter b)

/-- A premise that ties two different letters ties them all. -/
theorem collapse_two {u v : Word Letter} :
    Collapse u v ↔ ∃ a b : Letter, a ≠ b ∧ Derives Twelve [(u, v)] (.letter a) (.letter b) := sorry

/-- **The premises of three letters.** `[a b c] ~ [d e f]` collapses the theory exactly when the permutations of the
two words differ and they are not `[a b a]` and `[d b d]` at three different letters `a`, `b`, `d`. -/
theorem collapse_three (a b c d e f : Letter) :
    Collapse (word3 a b c) (word3 d e f) ↔ perm [a, b, c] ≠ perm [d, e, f] ∧
      ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d) := sorry

/-- Their number. Of the unordered pairs of words of three letters, 243 have different permutations, and 240 collapse the theory:
the list of each. -/
theorem collapse_count :
    (∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 243 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, perm [u.1, u.2.1, u.2.2] ≠ perm [v.1, v.2.1, v.2.2] ↔ (u, v) ∈ l ∨ (v, u) ∈ l) ∧
    ∃ l : List ((Letter × Letter × Letter) × (Letter × Letter × Letter)), l.length = 240 ∧ l.Nodup ∧
      (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
      ∀ u v, Collapse (word3 u.1 u.2.1 u.2.2) (word3 v.1 v.2.1 v.2.2) ↔ (u, v) ∈ l ∨ (v, u) ∈ l := sorry

/-- A word with pairs of words in front: `[a b [c d [... w]]]`. -/
def behind : List (Word Letter × Word Letter) → Word Letter → Word Letter
  | [], w => w
  | p :: l, w => .tri p.1 p.2 (behind l w)

/-- The three exceptions `[a b a] ~ [d b d]` collapse the theory behind no pairs of words. -/
theorem exceptions {a b d : Letter} (n : a ≠ b) (m : b ≠ d) (k : a ≠ d) (l : List (Word Letter × Word Letter)) :
    ¬ Collapse (behind l (word3 a b a)) (behind l (word3 d b d)) := sorry

/-! ## Reading a premise backwards (Metatheorem 6.12(2), (3)) -/

/-- A word read backwards. -/
def Word.reverse : Word Letter → Word Letter
  | .letter a => .letter a
  | .tri u c v => .tri v.reverse c.reverse u.reverse

/-- The word `x x x x y`. -/
def w₁ : Word Letter := .tri (.letter .x) (.letter .x) (word3 .x .x .y)

/-- The word `y z x x z`. -/
def w₂ : Word Letter := .tri (.letter .y) (.letter .z) (word3 .x .x .z)

/-- **A premise read backwards is not derived**, at every odd length from five on: behind any pairs of words `l`, neither
the tie of `l x x x x y` and `l y z x x z` nor the tie of their reversals gives the other. -/
theorem reversal_fails (l : List (Word Letter × Word Letter)) :
    ¬ Derives Twelve [((behind l w₁).reverse, (behind l w₂).reverse)] (behind l w₁) (behind l w₂) ∧
      ¬ Derives Twelve [(behind l w₁, behind l w₂)] (behind l w₁).reverse (behind l w₂).reverse := sorry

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

/-- **The tree `D4`.** The relations of its edges hold in `Q6`, and with the commuting of its outer nodes as three premises
the twelve laws tie no two letters. -/
theorem coxeter_D4 : (∀ a, Joined [.x, .x, .x] (arm a)) ∧ ∀ a b : Letter, a ≠ b →
    ¬ Derives Twelve [commute (arm .x) (arm .y), commute (arm .x) (arm .z), commute (arm .y) (arm .z)]
      (.letter a) (.letter b) := sorry

/-- The nodes of a tree `A4`, in order: `y³`, `x³`, `x² z³ x⁴`, `x² z² y³ z⁴ x⁴`. -/
def node : Nat → List Letter
  | 0 => [.y, .y, .y]
  | 1 => [.x, .x, .x]
  | 2 => [.x, .x, .z, .z, .z, .x, .x, .x, .x]
  | _ => [.x, .x, .z, .z, .y, .y, .y, .z, .z, .z, .z, .x, .x, .x, .x]

/-- **The tree `A4`.** The relations of its edges hold in `Q6`, and with the commuting of the nodes that are not joined as
three premises the twelve laws tie no two letters. -/
theorem coxeter_A4 : (Joined (node 0) (node 1) ∧ Joined (node 1) (node 2) ∧ Joined (node 2) (node 3)) ∧
    ∀ a b : Letter, a ≠ b →
      ¬ Derives Twelve [commute (node 0) (node 2), commute (node 0) (node 3), commute (node 1) (node 3)]
        (.letter a) (.letter b) := sorry

/-! ## What the laws derive holds at any words ((M2) of Section 3)

Here the words are any type `W`, with any operation `tri` and any relation `K`; the laws are hypotheses, and `X` gives the
three words at which the clauses are read. -/

/-- The value of a word at three words `X x`, `X y`, `X z` of any type `W` with a ternary operation. -/
def Word.at {W : Type} (tri : W → W → W → W) (X : Letter → W) : Word Letter → W
  | .letter a => X a
  | .tri u c v => tri (u.at tri X) (c.at tri X) (v.at tri X)

/-- **What the laws derive holds at any words.** The twelve laws derive `u ~ v` from the premises `P` exactly when the tie
holds at every three words, of any type, that hold the laws and the premises. -/
theorem derives_at {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Twelve P u v ↔ ∀ (W : Type) (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop), Laws tri X K →
      (∀ p : Word Letter × Word Letter, p ∈ P → K (p.1.at tri X) (p.2.at tri X)) → K (u.at tri X) (v.at tri X) := sorry

/-- **The premises of three letters at any words** (Metatheorem 6.3(4)). At any three words of any type that hold the twelve
laws, each of the 240 premises of `collapse_three` ties every two of the three words. -/
theorem collapse_words {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop} (h : Laws tri X K)
    {a b c d e f : Letter} (n : perm [a, b, c] ≠ perm [d, e, f])
    (m : ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d)) (k : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f)))
    (g g' : Letter) : K (X g) (X g') := sorry

/-! ## The presentations (Metatheorem 2.6(1), (2), in part), over the words of the three letters -/

/-- Three clauses of a rotation of the letters: each is that of `(a, rot a)`, or each is that of `(rot a, a)`. -/
def Cyclic (p q r : Letter × Letter) : Prop :=
  (p.2 = rot p.1 ∧ q.2 = rot q.1 ∧ r.2 = rot r.1) ∨ (p.1 = rot p.2 ∧ q.1 = rot q.2 ∧ r.1 = rot r.2)

/-- The cube clause of `p`, as a pair of words. -/
def clause (p : Letter × Letter) : Word Letter × Word Letter := (lhs Word.tri Word.letter p, rhs Word.tri Word.letter p)

/-- With the core, the three clauses of a rotation of the letters give no other clause. -/
theorem rotation_alone {a b : Letter} (n : a ≠ b) :
    (Derives (Core Word.tri) [clause (.x, .z), clause (.y, .x), clause (.z, .y)] (clause (a, b)).1 (clause (a, b)).2 →
        b = rot a) ∧
      (Derives (Core Word.tri) [clause (.x, .y), clause (.y, .z), clause (.z, .x)] (clause (a, b)).1 (clause (a, b)).2 →
        a = rot b) := sorry

/-- With the core, two clauses give no third one that is not with them in a rotation. So each of the three clauses of
a non-cyclic triple is needed (Derived rule 2.5(2)). -/
theorem two_clauses {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) (rp : r ≠ p)
    (rq : r ≠ q) (n : ¬ Cyclic p q r) :
    ¬ Derives (Core Word.tri) [clause p, clause q] (clause r).1 (clause r).2 := sorry

/-! ## What the laws give at any three words (Definition 2.4; Derived rules 2.5, 3.2 and 3.5 to 3.7; Theorem 5.19)

Here the words are again any type `W`, with any operation `tri` and any relation `K`, and `X` gives the three words. The
theorems hold at every relation that holds the laws they take; the first two take the core alone. -/

/-- The word `a^(2i+1)`: `a` behind `i` pairs `a a`. -/
def oddPower {W : Type} (tri : W → W → W → W) (a : W) : Nat → W
  | 0 => a
  | i + 1 => tri a a (oddPower tri a i)

section
variable {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop}

/-- **The tie is a congruence** (Definition 2.4 and the derivations after it). The core gives reflexivity and compatibility
in the three places at once, with symmetry, transitivity and the second link of associativity, which are laws of it. -/
theorem congruence (h : Core tri K) : (∀ u, K u u) ∧ (∀ u v, K u v → K v u) ∧ (∀ u v w, K u v → K v w → K u w) ∧
    (∀ u u' c c' v v', K u u' → K c c' → K v v' → K (tri u c v) (tri u' c' v')) ∧
    ∀ a b c d e, K (tri a (tri b c d) e) (tri a b (tri c d e)) := sorry

/-- **Eighteen presentations by nine laws** (Derived rule 2.5(2); (C5) of Derived rule 3.2). With the core, any three cube
clauses that are not those of a rotation of the letters give the other three, and so the twelve laws. Those of a rotation
give no other (`rotation_alone`), and two clauses give no third one outside a rotation (`two_clauses`). -/
theorem three_clauses (h : Core tri K) {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (n : ¬ Cyclic p q r) (kp : K (lhs tri X p) (rhs tri X p))
    (kq : K (lhs tri X q) (rhs tri X q)) (kr : K (lhs tri X r) (rhs tri X r)) : Laws tri X K := sorry

/-- **The clauses and the sixth powers at every word.** Each clause in front of every word (Derived rule 2.5) and behind every
word (Derived rule 3.5), and the sixth powers of two letters, congruent in front of every word and behind every word
(Derived rule 3.6). At `a = b` each is an identity of strings. -/
theorem every_word (h : Laws tri X K) (a b : Letter) (w : W) :
    K (tri (X b) (X a) (tri (X a) (X a) w)) (tri (X a) (X a) (tri (X a) (X (tau a b)) w)) ∧
    K (tri (tri w (X b) (X a)) (X a) (X a)) (tri (tri w (X a) (X a)) (X a) (X (tau a b))) ∧
    K (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) w))) (tri (X b) (X b) (tri (X b) (X b) (tri (X b) (X b) w))) ∧
    K (tri (tri (tri w (X a) (X a)) (X a) (X a)) (X a) (X a)) (tri (tri (tri w (X b) (X b)) (X b) (X b)) (X b) (X b)) := sorry

/-- **Self-similarity** (Derived rule 3.7(1), Theorem 5.7, Metatheorem 4.3(5)). Three words that hold the twelve laws hold them
at their `m`-th powers, at every odd `m = 2i + 1`. -/
theorem power_levels (h : Laws tri X K) (i : Nat) : Laws tri (fun a => oddPower tri (X a) i) K := sorry

/-- **The cubes multiply as `S₃`** (Derived rule 3.2, (C1) and (C3); Metatheorem 4.5(1)), in front of every two words:
`a³ b³ a³ ~ a⁶ c³` with `c = τ_a(b)`, and `a³ b³ a³ ~ b³ a³ b³`, for two different letters the relation of two reflections
with label three (Metatheorem 7.4(1)). The square of a cube is the sixth power of `every_word`. -/
theorem cubes_S3 (h : Laws tri X K) (a b : Letter) (v w : W) :
    K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) (tri (X (tau a b)) (X (tau a b)) (tri (X (tau a b)) v w))))) ∧
      K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X b) (X b) (tri (X b) (X a) (tri (X a) (X a) (tri (X b) (X b) (tri (X b) v w))))) := sorry

/-- **The merge** (Theorem 5.19). At the words `x x z`, `y y x`, `z z y`, written `m x`, `m y`, `m z`, the relations of the dual
braid monoid of three strands hold, `m y m x ~ m x m z ~ m z m y`, in front of every word and behind every word. -/
theorem merge_relations (h : Laws tri X K) (w : W) :
    let m := fun a : Letter => tri (X a) (X a) (X (rot a))
    (K (tri (m .y) (m .x) w) (tri (m .x) (m .z) w) ∧ K (tri (m .x) (m .z) w) (tri (m .z) (m .y) w)) ∧
      K (tri w (m .y) (m .x)) (tri w (m .x) (m .z)) ∧ K (tri w (m .x) (m .z)) (tri w (m .z) (m .y)) := sorry

end

end TernaryKernel
