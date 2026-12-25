module

/-!
# A Horn theory of one ternary operation, and the monoids of involutory quandles that it presents

An involutory quandle is a set `X` with an involution `τ_a` for each element `a`, such that `τ_a(a) = a` and
`τ_(τ_a(b)) = τ_a τ_b τ_a`; the reflections of a Coxeter group, under conjugation, are one. Its structure monoid
`⟨X | b a = a τ_a(b)⟩⁺` is that of the solution of the Yang–Baxter equation that `X` gives. Here the generators act by
their `k`-th powers, `k` odd:

  `M_k(X) = ⟨X | b a^k = a^k τ_a(b), a^(2k) = b^(2k)⟩⁺`.

The theory has one ternary operation `[u c w]` and one relation `~` on the words, the closed terms over `X`; a pair
`u ~ v` is called a tie. Its core is five Horn rules: compatibility, ternary associativity, left and right cancellation,
and the Euclidean rule. Its other rules are the relations of `M_k(X)`. It has no unit, no inverse, no negation and no
induction. At the transpositions `x`, `y`, `z` of `S₃` and `k = 3`, the core and the six relations `b a³ ~ a³ τ_a(b)` are
eleven rules, the prelude. The theorems say what the rules derive and where they stop. They are the main claims of the
article that are formalized; the numbers are those of the article.

**One invariant.** Over any involutory quandle and at any odd `k`, the rules derive `u ~ v` exactly when the two strings
have one length and one image under a homomorphism into the free product of cyclic groups of order `k` extended by the
group of the quandle (4.2(6), `quandle_invariant`). The eleven rules derive exactly the equalities of the cancellative
monoid `Q6 = M_3({x, y, z})`, whose elements of each length are counted (4.3, `word_problem`, `q6_cancel`, `q6_number`).
With finitely many premises they derive exactly the equalities of a quotient of its group (4.5, `premises`, `models`).
The dual braid monoid of three strands embeds in `Q6` (5.17, `merge_embeds`).

**Endomorphisms and power maps.** The group of `Q6` modulo its central sixth power is the amalgam of `S₃` and `ℤ/6`
over `ℤ/2` (4.4(1), `amalgam_factors`, `amalgam`). Its endomorphisms are, up to conjugation, the identity, the cube, the
fifth power and the maps constant on the generators (5.10(3), `endomorphisms`). Where some `τ_a` is not the identity, the
maps `a ↦ a^m` that keep the relations of `M_k(X)` are the odd ones and the multiples of `2k`; the odd ones below `2k`,
other than `k`, form the `(k - 1)/2` pairs `m`, `2k - m`, so exactly one pair at `k = 3` alone (4.2(5), `keeps_iff`,
`one_pair`).

**One more equation.** Let `u`, `v` be strings of one length whose images in `S₃` differ. A group in which the six relations
and `u = v` hold with the generators distinct is not residually solvable (6.7(2), `not_residually_solvable`). At length
three, `u ~ v` makes the generators equal at 240 of the 243 such pairs, and the three others are named (6.3(4),
`collapse_three`, `collapse_count`, `exceptions`). A premise read backwards need not follow (6.11, `reversal_fails`). The
Coxeter relations of the trees `D4` and `A4` can be imposed with the generators distinct (7.4, `coxeter_D4`,
`coxeter_A4`).

**Derivations.** The statements above say exactly what the rules derive, so they are proved about the rules, by ordinary
mathematics. What the rules derive holds at any three words of any type (`derives_at`), and the last section derives there,
from the rules alone, the parts of these statements that are ties: the prelude from eight rules (2.5(2), `three_clauses`),
the rules again at the cubes, the fifth powers and each odd power of the generators up to the 21st, the self-similarity of
the title (5.8, 4.2(5), `power_levels`), the products of the cubes, those of `S₃` (4.4(1), `cubes_S3`), the dual braid relations (5.20,
`merge_relations`), and each of the 240 identifications of the generators (6.3(4), `collapse_words`). The three
clauses of a rotation of the generators give no other, and two clauses give no third one that is not with them in a
rotation (2.6, `rotation_alone`, `two_clauses`).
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

/-- **One invariant decides the rules** (Metatheorem 4.2(6)). Over any involutory quandle and at any odd exponent, the rules
derive a tie of two words exactly when the invariant agrees at their strings. -/
theorem quandle_invariant {q : Quandle X} {j : Nat} {u v : Word X} :
    Derives (Rules q j) [] u v ↔ SameInvariant q j u.str v.str := sorry

end

/-! ## The monoid `Q6` of the eleven rules (Metatheorems 2.6(3), 4.3, 4.5) -/

/-- The relations of `Q6 = ⟨x, y, z | b a³ = a³ τ_a(b), x⁶ = y⁶ = z⁶⟩⁺`, the monoid `M_3` of the three letters. -/
abbrev Q6 : List Letter → List Letter → Prop := MonoidRel letters 1

/-- **The classes of the prelude** (Metatheorem 4.3(1)). The eleven rules derive a tie of two words exactly when their
strings are equal in `Q6`. -/
theorem word_problem {u v : Word Letter} : Derives Eleven [] u v ↔ Pres Q6 u.str v.str := sorry

/-- The eleven rules tie no two letters, so they do not collapse. -/
theorem letters_apart {a b : Letter} (h : a ≠ b) : ¬ Derives Eleven [] (.letter a) (.letter b) := sorry

/-- `Q6` is cancellative (Metatheorem 4.3(2)). -/
theorem q6_cancel (w : List Letter) {u v : List Letter} :
    (Pres Q6 (w ++ u) (w ++ v) → Pres Q6 u v) ∧ (Pres Q6 (u ++ w) (v ++ w) → Pres Q6 u v) := sorry

/-- The sequence `0, 3, 9, 27, 75, 207, ...`: at `n`, `((1 + √3)^(n+1) + (1 - √3)^(n+1)) / 2 - 1`. -/
def num : Nat → Nat
  | 0 => 0
  | 1 => 3
  | n + 2 => 2 * num (n + 1) + 2 * num n + 3

/-- `Q6` has `num (n + 1)` elements of length `n + 1` (Metatheorem 4.3(2)): a list of `num (n + 1)` strings of `n + 1`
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

/-- **Premises** (Metatheorem 4.5(2)). The eleven rules with finitely many premises derive a tie of two words exactly when
their strings are equal in the group of `Q6` with the premises as further relations. -/
theorem premises {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Eleven P u v ↔ Pres (GroupRel P) (pos u.str) (pos v.str) := sorry

/-- **Models on the words** (Metatheorem 4.5(1)). A relation that holds the eleven rules ties two words exactly when they are
equal in the group of `Q6` with finitely many pairs that it ties as further relations. -/
theorem models {K : Word Letter → Word Letter → Prop} (h : Eleven K) (u v : Word Letter) :
    K u v ↔ ∃ P : List (Word Letter × Word Letter),
      (∀ p : Word Letter × Word Letter, p ∈ P → K p.1 p.2) ∧ Pres (GroupRel P) (pos u.str) (pos v.str) := sorry

/-! ## The dual braid monoid of three strands (Metatheorem 5.17) -/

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

/-- The two factors: the cubes of the letters generate a copy of `S₃` in `G₀`, and `x` has order six there. They share
`cubes .tx = x³`. -/
theorem amalgam_factors : (∀ p q : S3, Pres G0 (cubes p ++ cubes q) (cubes (p.comp q))) ∧
    (∀ p q : S3, Pres G0 (cubes p) (cubes q) → p = q) ∧
    ∀ n, 0 < n → n < 6 → ¬ Pres G0 (List.replicate n .x) [] := sorry

/-- **`G₀` is the amalgam of `S₃` and `ℤ/6` over `ℤ/2`** (Metatheorem 4.4(1)), by its universal property: a homomorphism `f`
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

/-- **The endomorphisms of `G₀`** (Metatheorem 5.10(3)). They are the maps constant at an element whose sixth power is the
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

/-- **A premise that separates the letters forces a group that is not residually solvable.** Let `u`, `v` be strings of one
length whose permutations differ. A group with the cube relations at three elements, not all equal, at which `u` and `v` have
one product, is not residually solvable. -/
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

/-- The eleven rules with the premise `u ~ v` tie every two letters: the premise collapses the theory. -/
def Collapse (u v : Word Letter) : Prop := ∀ a b : Letter, Derives Eleven [(u, v)] (.letter a) (.letter b)

/-- A premise that ties two different letters ties them all. -/
theorem collapse_two {u v : Word Letter} :
    Collapse u v ↔ ∃ a b : Letter, a ≠ b ∧ Derives Eleven [(u, v)] (.letter a) (.letter b) := sorry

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

/-! ## Reading a premise backwards (Metatheorem 6.11(3, 4)) -/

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
    ¬ Derives Eleven [((behind l w₁).reverse, (behind l w₂).reverse)] (behind l w₁) (behind l w₂) ∧
      ¬ Derives Eleven [(behind l w₁, behind l w₂)] (behind l w₁).reverse (behind l w₂).reverse := sorry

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

/-- **The tree `D4`.** The relations of its edges hold in `Q6`, and with the commuting of its outer nodes as three premises
the eleven rules tie no two letters. -/
theorem coxeter_D4 : (∀ a, Joined [.x, .x, .x] (arm a)) ∧ ∀ a b : Letter, a ≠ b →
    ¬ Derives Eleven [commute (arm .x) (arm .y), commute (arm .x) (arm .z), commute (arm .y) (arm .z)]
      (.letter a) (.letter b) := sorry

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
        (.letter a) (.letter b) := sorry

/-! ## One shape: what the rules derive at any words

Here the words are any type `W`, with any operation `tri` and any relation `K`; the rules are hypotheses, and `X` gives the
three words at which the clauses are read. Each proof applies the rules and nothing else about `W`. -/

/-- The value of a word at three words `X x`, `X y`, `X z` of any type `W` with a ternary operation. -/
def Word.at {W : Type} (tri : W → W → W → W) (X : Letter → W) : Word Letter → W
  | .letter a => X a
  | .tri u c v => tri (u.at tri X) (c.at tri X) (v.at tri X)

/-- **What the rules derive holds at any words.** The eleven rules derive `u ~ v` from the premises `P` exactly when the tie
holds at every three words, of any type, that hold the rules and the premises. The metatheorems above say which ties are
derived; the theorems below are such ties, for any three words, each with a derivation from the rules. -/
theorem derives_at {P : List (Word Letter × Word Letter)} {u v : Word Letter} :
    Derives Eleven P u v ↔ ∀ (W : Type) (tri : W → W → W → W) (X : Letter → W) (K : W → W → Prop), Prelude tri X K →
      (∀ p : Word Letter × Word Letter, p ∈ P → K (p.1.at tri X) (p.2.at tri X)) → K (u.at tri X) (v.at tri X) := sorry

section
variable {W : Type} {tri : W → W → W → W} {X : Letter → W} {K : W → W → Prop}

/-- The core gives a congruence, in the three places, and associativity in its other form (Rule 2.5(1)). -/
theorem congruence (h : Core tri K) : (∀ u, K u u) ∧ (∀ u v, K u v → K v u) ∧ (∀ u v w, K u v → K v w → K u w) ∧
    (∀ u u' c c' v v', K u u' → K c c' → K v v' → K (tri u c v) (tri u' c' v')) ∧
    ∀ a b c d e, K (tri a (tri b c d) e) (tri a b (tri c d e)) := sorry

/-- Three clauses of a rotation of the letters: each is that of `(a, rot a)`, or each is that of `(rot a, a)`. -/
def Cyclic (p q r : Letter × Letter) : Prop :=
  (p.2 = rot p.1 ∧ q.2 = rot q.1 ∧ r.2 = rot r.1) ∨ (p.1 = rot p.2 ∧ q.1 = rot q.2 ∧ r.1 = rot r.2)

/-- **Eighteen presentations by eight rules** (Rule 2.5(2)). With the core, any three cube clauses that are not those of a
rotation of the letters give the other three. -/
theorem three_clauses (h : Core tri K) {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (n : ¬ Cyclic p q r) (kp : K (lhs tri X p) (rhs tri X p))
    (kq : K (lhs tri X q) (rhs tri X q)) (kr : K (lhs tri X r) (rhs tri X r)) : Prelude tri X K := sorry

/-- The clauses in front of every word and behind every word (Rule 3.5), and the sixth powers of the letters, equal in front
of every word and behind every word (Rule 3.6). -/
theorem every_word (h : Prelude tri X K) (a b : Letter) (w : W) :
    K (tri (X b) (X a) (tri (X a) (X a) w)) (tri (X a) (X a) (tri (X a) (X (tau a b)) w)) ∧
    K (tri (tri w (X b) (X a)) (X a) (X a)) (tri (tri w (X a) (X a)) (X a) (X (tau a b))) ∧
    K (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) w))) (tri (X b) (X b) (tri (X b) (X b) (tri (X b) (X b) w))) ∧
    K (tri (tri (tri w (X a) (X a)) (X a) (X a)) (X a) (X a)) (tri (tri (tri w (X b) (X b)) (X b) (X b)) (X b) (X b)) :=
  sorry

/-- The word `a^(2i+1)`: `a` behind `i` pairs `a a`. -/
def oddPower (tri : W → W → W → W) (a : W) : Nat → W
  | 0 => a
  | i + 1 => tri a a (oddPower tri a i)

/-- **Self-similarity** (Theorem 5.8 at the cubes and the fifth powers, Metatheorem 4.2(5)). The eleven rules hold again at
the `m`-th powers of the three words, `m = 2i + 1`, at each odd `m` up to 21, and with them every theorem of this section.
Each clause at each `m` has a derivation of its own; `power_level` is the statement at every odd `m`. -/
theorem power_levels (h : Prelude tri X K) {i : Nat} (hi : i ≤ 10) : Prelude tri (fun a => oddPower tri (X a) i) K := sorry

/-- **The cubes multiply as `S₃`** (Metatheorem 4.4(1), Metatheorem 7.4(4)), in front of every word: `a³ b³ a³ ~ a⁶ c³` with
`c = τ_a(b)`, and `a³ b³ a³ ~ b³ a³ b³`, the Coxeter relation of type `A2`. The square of a cube is the sixth power of
`every_word`. -/
theorem cubes_S3 (h : Prelude tri X K) (a b : Letter) (v w : W) :
    K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X a) (X a) (tri (X a) (X a) (tri (X a) (X a) (tri (X (tau a b)) (X (tau a b)) (tri (X (tau a b)) v w))))) ∧
      K (tri (X a) (X a) (tri (X a) (X b) (tri (X b) (X b) (tri (X a) (X a) (tri (X a) v w)))))
        (tri (X b) (X b) (tri (X b) (X a) (tri (X a) (X a) (tri (X b) (X b) (tri (X b) v w))))) := sorry

/-- **The dual braid relations** (Theorem 5.20). At the words `X' = xxz`, `Y' = yyx`, `Z' = zzy` the rules derive
`Y' X' ~ X' Z' ~ Z' Y'`, in front of every word and behind every word. -/
theorem merge_relations (h : Prelude tri X K) (w : W) :
    let m := fun a : Letter => tri (X a) (X a) (X (rot a))
    (K (tri (m .y) (m .x) w) (tri (m .x) (m .z) w) ∧ K (tri (m .x) (m .z) w) (tri (m .z) (m .y) w)) ∧
      K (tri w (m .y) (m .x)) (tri w (m .x) (m .z)) ∧ K (tri w (m .x) (m .z)) (tri w (m .z) (m .y)) := sorry

/-- **The premises of three letters** (Metatheorem 6.3(4)): each of the 240 premises of `collapse_three` gives a tie of every
two of the three words, by a derivation from the rules. -/
theorem collapse_words (h : Prelude tri X K) {a b c d e f : Letter} (n : perm [a, b, c] ≠ perm [d, e, f])
    (m : ¬ (a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d)) (k : K (tri (X a) (X b) (X c)) (tri (X d) (X e) (X f)))
    (g g' : Letter) : K (X g) (X g') := sorry

end

/-! The presentations are least (Metatheorem 2.6(1, 2), in part), over the words of the three letters. -/

/-- The cube clause of `p`, as a pair of words. -/
def clause (p : Letter × Letter) : Word Letter × Word Letter := (lhs Word.tri Word.letter p, rhs Word.tri Word.letter p)

/-- With the core, the three clauses of a rotation of the letters give no other clause. -/
theorem rotation_alone {a b : Letter} (n : a ≠ b) :
    (Derives (Core Word.tri) [clause (.x, .z), clause (.y, .x), clause (.z, .y)] (clause (a, b)).1 (clause (a, b)).2 →
        b = rot a) ∧
      (Derives (Core Word.tri) [clause (.x, .y), clause (.y, .z), clause (.z, .x)] (clause (a, b)).1 (clause (a, b)).2 →
        a = rot b) := sorry

/-- With the core, two clauses give no third one that is not with them in a rotation. So each of the three clauses of
`three_clauses` is needed. -/
theorem two_clauses {p q r : Letter × Letter} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) (rp : r ≠ p)
    (rq : r ≠ q) (n : ¬ Cyclic p q r) :
    ¬ Derives (Core Word.tri) [clause p, clause q] (clause r).1 (clause r).2 := sorry

end TernaryKernel
