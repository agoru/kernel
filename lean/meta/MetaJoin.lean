module

public import MetaAffine

/-! # Metatheorems: the join's letter form and its variable form, in group models; the letter core

**A metatheorem**. Statements about the rules proved with models, read with Lean's core library: never a step of a
derivation (the header of `MetaLines`).

The join, `[u x u] ~ [v y v]` and `[x x x] ~ [y y y]` give `u ~ v`, with its middle pair `x`, `y` a pair of word
variables, is a rule that is not a line of the prelude: here it is a statement about a model, read beside the eleven
lines. Read at one middle pair it is `JoinAt`: at two distinct letters, at one letter twice (`x = y` a letter,
the letter form), or at every pair (the rule itself, the variable form). The models of the first part are group
models: a group with a parity (`Grp`), its odd elements each with a count (`GE`, read as a word of length `2h + 1`:
every word of the signature has odd length), the act the product of three elements (`gtri`), the tie equality.

- `grp_lines`: a group model that holds the six exchanges holds the eleven lines.
- The letter form is the palindrome half (`grp_letter_iff`). At every odd element `a`, the join at `x = y = a` holds
  exactly when the square is one to one on the even elements (`PC`), so it is the same condition at every letter, and
  at one letter it gives the join at `x = y` at every word (`grp_letter_all`). The variable form is the two halves
  (`grp_var_iff`): it holds exactly when `PC` holds and the cube is one to one on the odd elements (`CC`).
- The two forms part (`wr_*`) in the model `Z3 ≀ S3` of order 162: the triples of residues mod 3 with the
  permutations of their places (`WG`), its letters `F`, `B`, `T` the unit triple at place 0, 1, 2 with the
  transposition that fixes that place. By a computation outside Lean it is the group reading of the six exchanges
  modulo `x²y² ~ y²x²` and the lap `x⁶`. It holds the eleven lines (`wr_lines`) and the letter form at each letter
  (`wr_letters`, from `wr_pc`). It fails the join at the written words `FFF` and `TBT`, whose cubes are tied and which
  are apart (`wr_cc`, `wr_apart`, `wr_not_join`, the join at the middle pair `FFF`, `TBT`). The two words part by the
  element `((1, 1, 1), e)` of the layer (the elements of unit permutation and residue sum 0 mod 3), which every
  letter's cube fixes (`wr_diff`, `wr_fixF`, `wr_fixB`, `wr_fixT`).
  By computations outside Lean, E and its other odd quotients on whose layer a letter's cube fixes a part (of orders
  1458 and 486, and those at the primes from 5 on, the chiral pair of order 882 among them) part the two forms in the
  same way; they are not written here.
- The join at two distinct letters is vacuous where the letters stay apart (`grp_core`). In a group, the exchange at the
  pivot `p`, `[q p [p p p]] ~ [p p [p r p]]`, and `[p p p] ~ [q q q]` give `q ~ r` (`Grp.collapse`); the six
  exchanges of the eleven lines are that premise for the three letters `p`, `q`, `r` in each order. So where
  the three letters are pairwise apart, each instance of the join at two distinct letters holds because its second
  premise never does: a group model of the eleven lines with its letters apart holds those six instances.
  `wr_core`: the model `Z3 ≀ S3` holds them.

- The pulls and the join at the letters, against the same at every pair (`ab_*`). The letter core (`LetterCore`: the eleven lines
  with the two pulls at the doubled letters alone, each field an instance of the line of that name) holds in the heap
  of the residues mod 3, `i - j + k` (the product of three transpositions of `S3`), with an absorbing element `z`
  (`A4`, `atri`, `ab_core`), and so does the join at each letter twice (`ab_joinF`, `ab_joinB`, `ab_joinT`). The pulls
  along the doubled `z` fail there, and so does the join at `x = y = z` (`ab_not_pullB`, `ab_not_pullF`,
  `ab_not_join`, `ab_not_lines`), while no word names `z` (`ab_named`) and the heap alone holds the eleven lines and
  the join at every pair (`hp_lines`, `hp_join`). So the letter regime of the pulls and of the
  join does not give their variable regime, and here the two part only at an element that no word names.

Why each statement is a metatheorem:
- `grp_lines`, `grp_letter_iff`, `grp_letter_all` and `grp_var_iff` are about every group model: a carrier with
  inverses and a parity, which the eleven lines do not write, and the equivalence of a statement of ties with a
  property of a group, which no Horn clause of ties states.
- `wr_not_join` denies a tie in a model; that the join does not follow from the eleven lines and its letter form
  quantifies over every derivation and denies a tie, and a denial has no form among Horn clauses of ties. `wr_lines`,
  `wr_letters`, `wr_cc` and the rest describe the one model that shows it.
- `grp_core` binds a denial, the letters apart.
- `ab_not_*` deny a tie in a model; `ab_named` denies, at every word, that the word reads as `z`, and is proved by
  recursion on words. `ab_core`, `ab_joinF`, `ab_joinB`, `ab_joinT`, `hp_lines` and `hp_join`
  describe the model.
- What has a form among the rules belongs there: at the three letters, the exchange at the pivot `p` with
  `[p p p] ~ [q q q]` giving `q ~ r` is a collapse rule over the eleven lines (`Collapse.Six.col3_FFF_BBB` and its kin,
  in `results/CollapseForms.lean`); this folder reads it in group models alone (`Grp.collapse`).
-/

@[expose] public section

namespace Tristar3.Meta

/-- the join at one middle pair: `[u x u] ~ [v y v]` and `[x x x] ~ [y y y]` give `u ~ v`, at every `u` and `v`. The
join is this at every pair; its letter form is this at `x = y` a letter -/
def JoinAt {Word : Type} (tri : Word → Word → Word → Word) (K : Word → Word → Prop) (x y : Word) : Prop :=
  ∀ u v : Word, K (tri u x u) (tri v y v) → K (tri x x x) (tri y y y) → K u v

set_option genInjectivity false in
/-- a group with a parity: a product, a unit and an inverse with their laws, and a map to `Bool` that adds -/
structure Grp (G : Type) : Type where
  mul : G → G → G
  one : G
  inv : G → G
  odd : G → Bool
  assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one
  odd_mul : ∀ a b : G, odd (mul a b) = Bool.xor (odd a) (odd b)

namespace Grp

variable {G : Type} (P : Grp G)

theorem lc {a b c : G} (h : P.mul a b = P.mul a c) : b = c := by
  rw [← P.one_mul b, ← P.one_mul c, ← P.inv_mul a, P.assoc, P.assoc, h]

theorem rc {a b c : G} (h : P.mul b a = P.mul c a) : b = c := by
  rw [← P.mul_one b, ← P.mul_one c, ← P.mul_inv a, ← P.assoc, ← P.assoc, h]

theorem odd_one : P.odd P.one = false := by
  have h := P.odd_mul P.one P.one
  rw [P.one_mul] at h
  revert h
  generalize P.odd P.one = o
  cases o <;> intro h
  · rfl
  · cases h

theorem odd_inv (a : G) : P.odd (P.inv a) = P.odd a := by
  have h := P.odd_mul (P.inv a) a
  rw [P.inv_mul, P.odd_one] at h
  revert h
  generalize P.odd (P.inv a) = x
  generalize P.odd a = y
  cases x <;> cases y <;> intro h <;> first | rfl | cases h

theorem odd3 {a b c : G} (ha : P.odd a = true) (hb : P.odd b = true) (hc : P.odd c = true) :
    P.odd (P.mul (P.mul a b) c) = true := by
  rw [P.odd_mul, P.odd_mul, ha, hb, hc]; try rfl

/-- `(i g a) (i g) = i (g g)` when `a i = 1` -/
theorem sand {i a : G} (g : G) (h : P.mul a i = P.one) :
    P.mul (P.mul (P.mul i g) a) (P.mul i g) = P.mul i (P.mul g g) := by
  rw [P.assoc (P.mul i g) a (P.mul i g), ← P.assoc a i g, h, P.one_mul, P.assoc]

/-- `a (u a u) = (a u) (a u)` -/
theorem sq_mid (a u : G) : P.mul a (P.mul (P.mul u a) u) = P.mul (P.mul a u) (P.mul a u) := by
  rw [P.assoc u a u, P.assoc a u (P.mul a u)]

/-- in a group, `q p p³ = p p (p r p)` and `p³ = q³` give `q = r` -/
theorem collapse {p q r : G}
    (ex : P.mul (P.mul q p) (P.mul (P.mul p p) p) = P.mul (P.mul p p) (P.mul (P.mul p r) p))
    (h : P.mul (P.mul p p) p = P.mul (P.mul q q) q) : q = r := by
  have e1 : P.mul (P.mul q (P.mul (P.mul p p) p)) p = P.mul (P.mul q p) (P.mul (P.mul p p) p) := by
    repeat rw [P.assoc]
  have e2 : P.mul (P.mul (P.mul (P.mul p p) p) r) p = P.mul (P.mul p p) (P.mul (P.mul p r) p) := by
    repeat rw [P.assoc]
  have s1 : P.mul (P.mul q (P.mul (P.mul p p) p)) p = P.mul (P.mul (P.mul (P.mul p p) p) r) p := by
    rw [e1, e2]; exact ex
  have s2 := P.rc s1
  rw [h] at s2
  have e3 : P.mul q (P.mul (P.mul q q) q) = P.mul (P.mul (P.mul q q) q) q := by
    repeat rw [P.assoc]
  rw [e3] at s2
  exact P.lc s2

#print axioms lc
#print axioms rc
#print axioms odd_one
#print axioms odd_inv
#print axioms odd3
#print axioms sand
#print axioms sq_mid
#print axioms collapse

end Grp

set_option genInjectivity false in
/-- an element of a group model: an odd element of the group and a count, read as a word of length `2h + 1` -/
structure GE {G : Type} (P : Grp G) : Type where
  g : G
  h : Nat
  odd : P.odd g = true

theorem GE.ext' {G : Type} {P : Grp G} {p q : GE P} (h1 : p.g = q.g) (h2 : p.h = q.h) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

/-- the act of a group model: the product of three, the counts added and one more -/
def gtri {G : Type} (P : Grp G) (a b c : GE P) : GE P :=
  ⟨P.mul (P.mul a.g b.g) c.g, a.h + b.h + c.h + 1, P.odd3 a.odd b.odd c.odd⟩

/-- a letter of a group model: an odd element of count 0 (length 1) -/
def gl {G : Type} (P : Grp G) (f : G) (hf : P.odd f = true) : GE P := ⟨f, 0, hf⟩

/-- the palindrome half: the square is one to one on the even elements -/
def PC {G : Type} (P : Grp G) : Prop :=
  ∀ g g' : G, P.odd g = false → P.odd g' = false → P.mul g g = P.mul g' g' → g = g'

/-- the cube half: the cube is one to one on the odd elements -/
def CC {G : Type} (P : Grp G) : Prop :=
  ∀ g g' : G, P.odd g = true → P.odd g' = true → P.mul (P.mul g g) g = P.mul (P.mul g' g') g' → g = g'

/-- counts: `u + a + u + 1 = v + a + v + 1` gives `u = v` -/
theorem ncnt {u a v : Nat} (h : u + a + u + 1 = v + a + v + 1) : u = v := by
  have h' := Nat.succ.inj h
  rw [Nat.add_right_comm u a u, Nat.add_right_comm v a v] at h'
  exact ndbl (nrc a h')

/-- a group model holds the eleven lines, once it holds the six exchanges -/
theorem grp_lines {G : Type} (P : Grp G) (F B T : GE P)
    (eBTF : gtri P B T (gtri P T T T) = gtri P T T (gtri P T F T))
    (eFTB : gtri P F T (gtri P T T T) = gtri P T T (gtri P T B T))
    (eTFB : gtri P T F (gtri P F F F) = gtri P F F (gtri P F B F))
    (eBFT : gtri P B F (gtri P F F F) = gtri P F F (gtri P F T F))
    (eTBF : gtri P T B (gtri P B B B) = gtri P B B (gtri P B F B))
    (eFBT : gtri P F B (gtri P B B B) = gtri P B B (gtri P B T B)) :
    Lines (gtri P) F B T (fun p q => p = q) where
  carry := fun _ _ a c h => congrArg (fun w => gtri P a w c) h
  pullF := fun a b _ _ h => GE.ext' (P.lc (congrArg GE.g h)) (nlc (a.h + b.h) (Nat.succ.inj (congrArg GE.h h)))
  pullB := fun a b _ _ h => GE.ext' (P.rc (P.rc (congrArg GE.g h)))
    (nrc a.h (nrc b.h (Nat.succ.inj (congrArg GE.h h))))
  eBTF := eBTF
  eFTB := eFTB
  eTFB := eTFB
  eBFT := eBFT
  eTBF := eTBF
  eFBT := eFBT
  meet := fun _ _ _ h1 h2 => h1.trans h2.symm
  nest := fun a b l d e => GE.ext'
    (by
      show P.mul (P.mul (P.mul (P.mul a.g b.g) l.g) d.g) e.g = P.mul (P.mul a.g (P.mul (P.mul b.g l.g) d.g)) e.g
      rw [P.assoc (P.mul a.g b.g) l.g d.g, P.assoc a.g b.g (P.mul l.g d.g), P.assoc b.g l.g d.g])
    (nest_h _ _ _ _ _)

/-- the letter form is the palindrome half: at every odd element `a`, the join at `x = y = a` holds exactly when the
square is one to one on the even elements -/
theorem grp_letter_iff {G : Type} (P : Grp G) (a : GE P) : JoinAt (gtri P) (fun p q => p = q) a a ↔ PC P := by
  constructor
  · intro hj g g' hg hg' hsq
    have oi : P.odd (P.mul (P.inv a.g) g) = true := by rw [P.odd_mul, P.odd_inv, a.odd, hg]; try rfl
    have oi' : P.odd (P.mul (P.inv a.g) g') = true := by rw [P.odd_mul, P.odd_inv, a.odd, hg']; try rfl
    have e := hj ⟨P.mul (P.inv a.g) g, 0, oi⟩ ⟨P.mul (P.inv a.g) g', 0, oi'⟩
      (GE.ext'
        (by
          show P.mul (P.mul (P.mul (P.inv a.g) g) a.g) (P.mul (P.inv a.g) g) =
            P.mul (P.mul (P.mul (P.inv a.g) g') a.g) (P.mul (P.inv a.g) g')
          rw [P.sand g (P.mul_inv a.g), P.sand g' (P.mul_inv a.g), hsq])
        rfl) rfl
    exact P.lc (congrArg GE.g e)
  · intro hpc u v h1 _
    have hg : P.mul (P.mul u.g a.g) u.g = P.mul (P.mul v.g a.g) v.g := congrArg GE.g h1
    have hs : P.mul (P.mul a.g u.g) (P.mul a.g u.g) = P.mul (P.mul a.g v.g) (P.mul a.g v.g) := by
      rw [← P.sq_mid, ← P.sq_mid, hg]
    have o1 : P.odd (P.mul a.g u.g) = false := by rw [P.odd_mul, a.odd, u.odd]; try rfl
    have o2 : P.odd (P.mul a.g v.g) = false := by rw [P.odd_mul, a.odd, v.odd]; try rfl
    exact GE.ext' (P.lc (hpc _ _ o1 o2 hs)) (ncnt (congrArg GE.h h1))

/-- in a group model the join at one element twice gives it at every element twice: the letter form gives the join at
`x = y` at every word -/
theorem grp_letter_all {G : Type} (P : Grp G) (a : GE P) (h : JoinAt (gtri P) (fun p q => p = q) a a) (x : GE P) :
    JoinAt (gtri P) (fun p q => p = q) x x :=
  (grp_letter_iff P x).mpr ((grp_letter_iff P a).mp h)

/-- the variable form is the two halves: in a group model with an odd element `a` (where the letter form is read),
the join at every pair holds exactly when the square is one to one on the even elements and the cube on the odd ones -/
theorem grp_var_iff {G : Type} (P : Grp G) (a : GE P) :
    (∀ x y : GE P, JoinAt (gtri P) (fun p q => p = q) x y) ↔ PC P ∧ CC P := by
  constructor
  · intro hj
    refine ⟨(grp_letter_iff P a).mp (hj a a), ?_⟩
    intro g g' hg hg' h3
    have e := hj ⟨g, 0, hg⟩ ⟨g', 0, hg'⟩ ⟨g, 0, hg⟩ ⟨g', 0, hg'⟩ (GE.ext' h3 rfl) (GE.ext' h3 rfl)
    exact congrArg GE.g e
  · intro hh x y u v h1 h2
    have hx : x = y := GE.ext' (hh.2 _ _ x.odd y.odd (congrArg GE.g h2)) (ntri (Nat.succ.inj (congrArg GE.h h2)))
    cases hx
    exact (grp_letter_iff P x).mpr hh.1 u v h1 h2

/-- the join at two distinct letters is vacuous where the letters stay apart: in a group model of the eleven lines,
the exchange at the pivot `p` and `[p p p] ~ [q q q]` give `q ~ r`, so with the three letters pairwise apart each of
the six instances holds -/
theorem grp_core {G : Type} (P : Grp G) (f b t : G) (hf : P.odd f = true) (hb : P.odd b = true)
    (ht : P.odd t = true) (h : Lines (gtri P) (gl P f hf) (gl P b hb) (gl P t ht) (fun p q => p = q))
    (fb : f = b → False) (ft : f = t → False) (bt : b = t → False) :
    JoinAt (gtri P) (fun p q => p = q) (gl P f hf) (gl P b hb) ∧
    JoinAt (gtri P) (fun p q => p = q) (gl P f hf) (gl P t ht) ∧
    JoinAt (gtri P) (fun p q => p = q) (gl P b hb) (gl P f hf) ∧
    JoinAt (gtri P) (fun p q => p = q) (gl P b hb) (gl P t ht) ∧
    JoinAt (gtri P) (fun p q => p = q) (gl P t ht) (gl P f hf) ∧
    JoinAt (gtri P) (fun p q => p = q) (gl P t ht) (gl P b hb) :=
  ⟨fun _ _ _ h2 => (bt (P.collapse (congrArg GE.g h.eBFT) (congrArg GE.g h2))).elim,
   fun _ _ _ h2 => (bt (P.collapse (congrArg GE.g h.eTFB) (congrArg GE.g h2)).symm).elim,
   fun _ _ _ h2 => (ft (P.collapse (congrArg GE.g h.eFBT) (congrArg GE.g h2))).elim,
   fun _ _ _ h2 => (ft (P.collapse (congrArg GE.g h.eTBF) (congrArg GE.g h2)).symm).elim,
   fun _ _ _ h2 => (fb (P.collapse (congrArg GE.g h.eFTB) (congrArg GE.g h2))).elim,
   fun _ _ _ h2 => (fb (P.collapse (congrArg GE.g h.eBTF) (congrArg GE.g h2)).symm).elim⟩

/-! ## The model `Z3 ≀ S3` -/

set_option genInjectivity false in
/-- the permutations of the three places: the unit, the two rotations, and the transposition that fixes each place -/
inductive S3 : Type where
  | e : S3
  | r : S3
  | r2 : S3
  | s0 : S3
  | s1 : S3
  | s2 : S3
deriving DecidableEq

/-- the product of two permutations, the right one first -/
def S3.mul : S3 → S3 → S3
  | .e, .e => .e
  | .e, .r => .r
  | .e, .r2 => .r2
  | .e, .s0 => .s0
  | .e, .s1 => .s1
  | .e, .s2 => .s2
  | .r, .e => .r
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r, .s0 => .s2
  | .r, .s1 => .s0
  | .r, .s2 => .s1
  | .r2, .e => .r2
  | .r2, .r => .e
  | .r2, .r2 => .r
  | .r2, .s0 => .s1
  | .r2, .s1 => .s2
  | .r2, .s2 => .s0
  | .s0, .e => .s0
  | .s0, .r => .s1
  | .s0, .r2 => .s2
  | .s0, .s0 => .e
  | .s0, .s1 => .r
  | .s0, .s2 => .r2
  | .s1, .e => .s1
  | .s1, .r => .s2
  | .s1, .r2 => .s0
  | .s1, .s0 => .r2
  | .s1, .s1 => .e
  | .s1, .s2 => .r
  | .s2, .e => .s2
  | .s2, .r => .s0
  | .s2, .r2 => .s1
  | .s2, .s0 => .r
  | .s2, .s1 => .r2
  | .s2, .s2 => .e

/-- the inverse permutation -/
def S3.inv : S3 → S3
  | .e => .e
  | .r => .r2
  | .r2 => .r
  | .s0 => .s0
  | .s1 => .s1
  | .s2 => .s2

/-- the sign: odd for a transposition -/
def S3.sign : S3 → Bool
  | .e => false
  | .r => false
  | .r2 => false
  | .s0 => true
  | .s1 => true
  | .s2 => true

/-- a permutation moves the places of a triple: the entry at place `i` goes to place `s i` -/
def S3.act : S3 → V → V
  | .e, v => v
  | .r, v => ⟨v.c, v.a, v.b⟩
  | .r2, v => ⟨v.b, v.c, v.a⟩
  | .s0, v => ⟨v.a, v.c, v.b⟩
  | .s1, v => ⟨v.c, v.b, v.a⟩
  | .s2, v => ⟨v.b, v.a, v.c⟩

theorem S3.mul_assoc (a b c : S3) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem S3.e_mul (a : S3) : S3.e.mul a = a := by cases a <;> rfl

theorem S3.mul_e (a : S3) : a.mul .e = a := by cases a <;> rfl

theorem S3.inv_mul (a : S3) : a.inv.mul a = .e := by cases a <;> rfl

theorem S3.mul_inv (a : S3) : a.mul a.inv = .e := by cases a <;> rfl

theorem S3.sign_mul (a b : S3) : (a.mul b).sign = Bool.xor a.sign b.sign := by
  cases a <;> cases b <;> rfl

theorem S3.act_add (s : S3) (v w : V) : s.act (v.add w) = (s.act v).add (s.act w) := by
  cases s <;> rfl

theorem S3.act_act (s t : S3) (v : V) : s.act (t.act v) = (s.mul t).act v := by
  cases s <;> cases t <;> rfl

theorem S3.act_neg (s : S3) (v : V) : s.act v.neg = (s.act v).neg := by
  cases s <;> rfl

theorem S3.act_o (s : S3) : s.act V.o = V.o := by
  cases s <;> rfl

theorem V.add_o (v : V) : v.add V.o = v := by
  cases v with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem V.neg_add (v : V) : v.neg.add v = V.o := by
  cases v with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem V.add_neg (v : V) : v.add v.neg = V.o := by
  cases v with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

set_option genInjectivity false in
/-- an element of `Z3 ≀ S3`: a triple of residues and a permutation of its places -/
structure WG : Type where
  v : V
  s : S3
deriving DecidableEq

theorem WG.ext' {p q : WG} (h1 : p.v = q.v) (h2 : p.s = q.s) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

/-- the product of `Z3 ≀ S3`: `(v, s) (w, t) = (v + s w, s t)` -/
def WG.mul (p q : WG) : WG := ⟨p.v.add (p.s.act q.v), p.s.mul q.s⟩

/-- the inverse of `Z3 ≀ S3` -/
def WG.inv (p : WG) : WG := ⟨(p.s.inv.act p.v).neg, p.s.inv⟩

/-- `Z3 ≀ S3` as a group, its parity the sign of the permutation -/
def wgrp : Grp WG where
  mul := WG.mul
  one := ⟨V.o, .e⟩
  inv := WG.inv
  odd := fun p => p.s.sign
  assoc := fun a b c => WG.ext'
    (by
      show (a.v.add (a.s.act b.v)).add ((a.s.mul b.s).act c.v) = a.v.add (a.s.act (b.v.add (b.s.act c.v)))
      rw [S3.act_add, S3.act_act, V.add_assoc])
    (S3.mul_assoc _ _ _)
  one_mul := fun a => WG.ext' (V.o_add _) (S3.e_mul _)
  mul_one := fun a => WG.ext'
    (by show a.v.add (a.s.act V.o) = a.v; rw [S3.act_o, V.add_o])
    (S3.mul_e _)
  inv_mul := fun a => WG.ext'
    (by show (a.s.inv.act a.v).neg.add (a.s.inv.act a.v) = V.o; exact V.neg_add _)
    (S3.inv_mul _)
  mul_inv := fun a => WG.ext'
    (by show a.v.add (a.s.act (a.s.inv.act a.v).neg) = V.o; rw [S3.act_neg, S3.act_act, S3.mul_inv]; exact V.add_neg _)
    (S3.mul_inv _)
  odd_mul := fun a b => S3.sign_mul a.s b.s

/-- the letters of `Z3 ≀ S3`: the unit triple at place 0, 1, 2 with the transposition that fixes that place -/
def wF : GE wgrp := gl wgrp ⟨⟨.c1, .c0, .c0⟩, .s0⟩ rfl
def wB : GE wgrp := gl wgrp ⟨⟨.c0, .c1, .c0⟩, .s1⟩ rfl
def wT : GE wgrp := gl wgrp ⟨⟨.c0, .c0, .c1⟩, .s2⟩ rfl

/-- `Z3 ≀ S3` holds the eleven lines -/
theorem wr_lines : Lines (gtri wgrp) wF wB wT (fun p q => p = q) :=
  grp_lines wgrp wF wB wT (GE.ext' rfl rfl) (GE.ext' rfl rfl) (GE.ext' rfl rfl) (GE.ext' rfl rfl)
    (GE.ext' rfl rfl) (GE.ext' rfl rfl)

/-- the fifth power -/
def wp5 (p : WG) : WG := WG.mul p (WG.mul p (WG.mul p (WG.mul p p)))

/-- every even element of `Z3 ≀ S3` is the fifth power of its square (the even elements have exponent 9) -/
theorem wr_root (p : WG) (h : p.s.sign = false) : wp5 (WG.mul p p) = p := by
  cases p with
  | mk v s => cases v with
    | mk a b c => cases s <;> cases a <;> cases b <;> cases c <;> first | rfl | cases h

/-- `Z3 ≀ S3` holds the palindrome half -/
theorem wr_pc : PC wgrp := fun g g' hg hg' h =>
  calc g = wp5 (WG.mul g g) := (wr_root g hg).symm
    _ = wp5 (WG.mul g' g') := congrArg wp5 h
    _ = g' := wr_root g' hg'

/-- `Z3 ≀ S3` holds the letter form of the join at each letter -/
theorem wr_letters : JoinAt (gtri wgrp) (fun p q => p = q) wF wF ∧ JoinAt (gtri wgrp) (fun p q => p = q) wB wB ∧
    JoinAt (gtri wgrp) (fun p q => p = q) wT wT :=
  ⟨(grp_letter_iff wgrp wF).mpr wr_pc, (grp_letter_iff wgrp wB).mpr wr_pc, (grp_letter_iff wgrp wT).mpr wr_pc⟩

/-- the written word `F F F` in `Z3 ≀ S3` -/
def wX : GE wgrp := gtri wgrp wF wF wF
/-- the written word `T B T` in `Z3 ≀ S3` -/
def wY : GE wgrp := gtri wgrp wT wB wT

/-- the cubes of `FFF` and `TBT` are tied -/
theorem wr_cc : gtri wgrp wX wX wX = gtri wgrp wY wY wY := GE.ext' rfl rfl

/-- `FFF` and `TBT` are apart -/
theorem wr_apart (h : wX = wY) : False := by
  have e : Z3.c0 = Z3.c1 := congrArg (fun p => p.g.v.a) h
  cases e

/-- `Z3 ≀ S3` fails the join at the middle pair of the written words `FFF` and `TBT` -/
theorem wr_not_join (hj : JoinAt (gtri wgrp) (fun p q => p = q) wX wY) : False :=
  wr_apart (hj wX wY wr_cc wr_cc)

/-- the element `((1, 1, 1), e)` of the layer -/
def wd : WG := ⟨⟨.c1, .c1, .c1⟩, .e⟩

/-- `TBT` is `((1, 1, 1), e)` times `FFF` -/
theorem wr_diff : wY.g = WG.mul wd wX.g := rfl

/-- the cube of `F` fixes `((1, 1, 1), e)` -/
theorem wr_fixF : WG.mul (gtri wgrp wF wF wF).g wd = WG.mul wd (gtri wgrp wF wF wF).g := rfl
/-- the cube of `B` fixes `((1, 1, 1), e)` -/
theorem wr_fixB : WG.mul (gtri wgrp wB wB wB).g wd = WG.mul wd (gtri wgrp wB wB wB).g := rfl
/-- the cube of `T` fixes `((1, 1, 1), e)` -/
theorem wr_fixT : WG.mul (gtri wgrp wT wT wT).g wd = WG.mul wd (gtri wgrp wT wT wT).g := rfl

/-- `Z3 ≀ S3` holds the join at each pair of distinct letters, because its letters are apart -/
theorem wr_core :
    JoinAt (gtri wgrp) (fun p q => p = q) wF wB ∧ JoinAt (gtri wgrp) (fun p q => p = q) wF wT ∧
    JoinAt (gtri wgrp) (fun p q => p = q) wB wF ∧ JoinAt (gtri wgrp) (fun p q => p = q) wB wT ∧
    JoinAt (gtri wgrp) (fun p q => p = q) wT wF ∧ JoinAt (gtri wgrp) (fun p q => p = q) wT wB :=
  grp_core wgrp _ _ _ rfl rfl rfl wr_lines
    (fun h => by have e : Z3.c1 = Z3.c0 := congrArg (fun p => p.v.a) h; cases e)
    (fun h => by have e : Z3.c1 = Z3.c0 := congrArg (fun p => p.v.a) h; cases e)
    (fun h => by have e : Z3.c1 = Z3.c0 := congrArg (fun p => p.v.b) h; cases e)


/-! ## The letter core and an absorbing element -/

/-- the letter core: the eleven lines with the two pulls at the doubled letters alone -/
structure LetterCore {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop) :
    Prop where
  carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)
  pullFF : ∀ u v : Word, K (tri F F u) (tri F F v) → K u v
  pullFB : ∀ u v : Word, K (tri B B u) (tri B B v) → K u v
  pullFT : ∀ u v : Word, K (tri T T u) (tri T T v) → K u v
  pullBF : ∀ u v : Word, K (tri u F F) (tri v F F) → K u v
  pullBB : ∀ u v : Word, K (tri u B B) (tri v B B) → K u v
  pullBT : ∀ u v : Word, K (tri u T T) (tri v T T) → K u v
  eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))
  eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))
  eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))
  eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))
  eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))
  eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))
  meet : ∀ a b c : Word, K a c → K b c → K a b
  nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)

set_option genInjectivity false in
/-- the residues mod 3 with an absorbing element `z` -/
inductive A4 : Type where
  | z : A4
  | t : Z3 → A4

/-- the heap of the residues mod 3: `i - j + k` -/
def heap (i j k : Z3) : Z3 := (i.add j.neg).add k

/-- the act of the model: the heap, and `z` wherever one of the three is `z` -/
def atri : A4 → A4 → A4 → A4
  | .z, _, _ => .z
  | .t _, .z, _ => .z
  | .t _, .t _, .z => .z
  | .t i, .t j, .t k => .t (heap i j k)

/-- the letters: the residues 0, 1, 2 (the three transpositions of `S3`, whose product of three is the heap) -/
def aF : A4 := .t .c0
def aB : A4 := .t .c1
def aT : A4 := .t .c2

theorem heap_nest (a b l d e : Z3) : heap (heap a b l) d e = heap a (heap b l d) e := by
  cases a <;> cases b <;> cases l <;> cases d <;> cases e <;> rfl

theorem heap_front {i j k k' : Z3} (h : heap i j k = heap i j k') : k = k' := by
  cases i <;> cases j <;> cases k <;> cases k' <;> first | rfl | cases h

theorem heap_back {i i' j k : Z3} (h : heap i j k = heap i' j k) : i = i' := by
  cases i <;> cases i' <;> cases j <;> cases k <;> first | rfl | cases h

theorem heap_pal {a b i : Z3} (h : heap a i a = heap b i b) : a = b := by
  cases a <;> cases b <;> cases i <;> first | rfl | cases h

theorem A4.t_inj {i j : Z3} (h : A4.t i = A4.t j) : i = j := A4.noConfusion h id

theorem a4_nest (a b l d e : A4) : atri (atri a b l) d e = atri a (atri b l d) e := by
  cases a with
  | z => rfl
  | t a => cases b with
    | z => rfl
    | t b => cases l with
      | z => cases d <;> rfl
      | t l => cases d with
        | z => rfl
        | t d => cases e with
          | z => rfl
          | t e => exact congrArg A4.t (heap_nest a b l d e)

/-- the pull in front along two residues -/
theorem a4_front (i j : Z3) {u v : A4} (h : atri (.t i) (.t j) u = atri (.t i) (.t j) v) : u = v := by
  cases u with
  | z => cases v with
    | z => rfl
    | t _ => cases h
  | t a => cases v with
    | z => cases h
    | t b => exact congrArg A4.t (heap_front (A4.t_inj h))

/-- the pull behind along two residues -/
theorem a4_back (i j : Z3) {u v : A4} (h : atri u (.t i) (.t j) = atri v (.t i) (.t j)) : u = v := by
  cases u with
  | z => cases v with
    | z => rfl
    | t _ => cases h
  | t a => cases v with
    | z => cases h
    | t b => exact congrArg A4.t (heap_back (A4.t_inj h))

/-- the join at a residue twice -/
theorem a4_join (i : Z3) : JoinAt atri (fun p q => p = q) (.t i) (.t i) := by
  intro u v h _
  cases u with
  | z => cases v with
    | z => rfl
    | t _ => cases h
  | t a => cases v with
    | z => cases h
    | t b => exact congrArg A4.t (heap_pal (A4.t_inj h))

theorem heap_cube (i : Z3) : heap i i i = i := by cases i <;> rfl

/-- the heap alone holds the eleven lines: the elements other than `z` -/
theorem hp_lines : Lines heap .c0 .c1 .c2 (fun p q => p = q) where
  carry := fun _ _ a c h => congrArg (fun w => heap a w c) h
  pullF := fun _ _ _ _ h => heap_front h
  pullB := fun _ _ _ _ h => heap_back h
  eBTF := rfl
  eFTB := rfl
  eTFB := rfl
  eBFT := rfl
  eTBF := rfl
  eFBT := rfl
  meet := fun _ _ _ h1 h2 => h1.trans h2.symm
  nest := heap_nest

/-- the heap alone also holds the join at every pair -/
theorem hp_join (x y : Z3) : JoinAt heap (fun p q => p = q) x y := fun u v h1 h2 => by
  rw [heap_cube, heap_cube] at h2
  cases h2
  exact heap_pal h1

/-- the absorbing model holds the letter core -/
theorem ab_core : LetterCore atri aF aB aT (fun p q => p = q) where
  carry := fun _ _ a c h => congrArg (fun w => atri a w c) h
  pullFF := fun _ _ h => a4_front _ _ h
  pullFB := fun _ _ h => a4_front _ _ h
  pullFT := fun _ _ h => a4_front _ _ h
  pullBF := fun _ _ h => a4_back _ _ h
  pullBB := fun _ _ h => a4_back _ _ h
  pullBT := fun _ _ h => a4_back _ _ h
  eBTF := rfl
  eFTB := rfl
  eTFB := rfl
  eBFT := rfl
  eTBF := rfl
  eFBT := rfl
  meet := fun _ _ _ h1 h2 => h1.trans h2.symm
  nest := a4_nest

/-- the absorbing model holds the join at `F` twice -/
theorem ab_joinF : JoinAt atri (fun p q => p = q) aF aF := a4_join _
/-- the absorbing model holds the join at `B` twice -/
theorem ab_joinB : JoinAt atri (fun p q => p = q) aB aB := a4_join _
/-- the absorbing model holds the join at `T` twice -/
theorem ab_joinT : JoinAt atri (fun p q => p = q) aT aT := a4_join _

/-- the pull behind along the doubled `z` fails: `[F z z] ~ [B z z]` and `F`, `B` apart -/
theorem ab_not_pullB (h : ∀ u v : A4, atri u A4.z A4.z = atri v A4.z A4.z → u = v) : False := by
  have e := h aF aB rfl
  cases e

/-- the pull in front along the doubled `z` fails -/
theorem ab_not_pullF (h : ∀ u v : A4, atri A4.z A4.z u = atri A4.z A4.z v → u = v) : False := by
  have e := h aF aB rfl
  cases e

/-- the join at `x = y = z` fails: `[F z F] ~ [B z B]` and `[z z z] ~ [z z z]`, with `F`, `B` apart -/
theorem ab_not_join (h : JoinAt atri (fun p q => p = q) A4.z A4.z) : False := by
  have e := h aF aB rfl rfl
  cases e

/-- the absorbing model is no model of the eleven lines: the pull in front fails at the doubled `z` -/
theorem ab_not_lines (h : Lines atri aF aB aT (fun p q => p = q)) : False :=
  ab_not_pullF (h.pullF A4.z A4.z)

/-- no word names `z`: a word read with its word variables at elements other than `z` is not `z` -/
theorem ab_named (ρ : Nat → A4) (hρ : ∀ n : Nat, ρ n = A4.z → False) :
    ∀ w : Tm, w.ev atri aF aB aT ρ = A4.z → False := by
  intro w
  induction w with
  | F => intro h; cases h
  | B => intro h; cases h
  | T => intro h; cases h
  | v n => exact hρ n
  | tri a b c ia ib ic =>
    show atri (a.ev atri aF aB aT ρ) (b.ev atri aF aB aT ρ) (c.ev atri aF aB aT ρ) = A4.z → False
    revert ia ib ic
    generalize a.ev atri aF aB aT ρ = x
    generalize b.ev atri aF aB aT ρ = y
    generalize c.ev atri aF aB aT ρ = q
    intro ia ib ic h
    cases x with
    | z => exact ia rfl
    | t _ => cases y with
      | z => exact ib rfl
      | t _ => cases q with
        | z => exact ic rfl
        | t _ => cases h

#print axioms GE.ext'
#print axioms ncnt
#print axioms grp_lines
#print axioms grp_letter_iff
#print axioms grp_letter_all
#print axioms grp_var_iff
#print axioms grp_core
#print axioms S3.mul_assoc
#print axioms S3.e_mul
#print axioms S3.mul_e
#print axioms S3.inv_mul
#print axioms S3.mul_inv
#print axioms S3.sign_mul
#print axioms S3.act_add
#print axioms S3.act_act
#print axioms S3.act_neg
#print axioms S3.act_o
#print axioms V.add_o
#print axioms V.neg_add
#print axioms V.add_neg
#print axioms WG.ext'
#print axioms wr_lines
#print axioms wr_root
#print axioms wr_pc
#print axioms wr_letters
#print axioms wr_cc
#print axioms wr_apart
#print axioms wr_not_join
#print axioms wr_diff
#print axioms wr_fixF
#print axioms wr_fixB
#print axioms wr_fixT
#print axioms wr_core

#print axioms heap_nest
#print axioms heap_front
#print axioms heap_back
#print axioms heap_pal
#print axioms A4.t_inj
#print axioms a4_nest
#print axioms a4_front
#print axioms a4_back
#print axioms a4_join
#print axioms heap_cube
#print axioms hp_lines
#print axioms hp_join
#print axioms ab_core
#print axioms ab_joinF
#print axioms ab_joinB
#print axioms ab_joinT
#print axioms ab_not_pullB
#print axioms ab_not_pullF
#print axioms ab_not_join
#print axioms ab_not_lines
#print axioms ab_named

end Tristar3.Meta
