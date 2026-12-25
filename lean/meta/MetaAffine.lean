module

public import MetaLines

/-! # Metatheorems: models of the eleven lines, affine over the residues mod 3, which also hold the join

**A metatheorem**. A model of the lines, read with Lean's core library: a statement about the rules, never a step of a
derivation (the header of `MetaLines`).

The model `Mod e`, for a triple `e`. The residues mod 3 are `Z3`, and `V` the triples of residues with their sum. `A` is
the map `(a, b, c) ↦ (-b, -c, -a)`, of order 6, with `A^3 = -1`. An element (`El`) is a triple `vec` with a count `h`,
read as a word of length `2h + 1`: every word of the signature has odd length. The act (`tr`) reads `p q s` as `p`'s
triple, then `q`'s moved by `A^(2h_p + 1)`, then `s`'s moved by `A^(2h_p + 2h_q + 2)`, with the counts added and one
more; the tie is equality; the letters are `F = e`, `B = -e` and `T` the triple of residue 0, each of count 0 (length
1).

`mod_lines`: every `Mod e` holds the eleven lines. The carry and the meet hold for equality; the nest is the
associativity of the reading; the two pulls cancel; the exchanges hold because the three letters' triples add up to the
triple of residue 0 and `A^3 = -1`. `mod_join`: every `Mod e` also holds the join, `u x u ~ v y v` and `x x x ~ y y y`
give `u ~ v`, a rule that is not a line of the prelude; it holds because the count is a count, not a residue (three
equal counts give one count), and at odd lengths the maps `1 + A^k + A^(2k)` (k odd) and `1 + A^(2m)` are one to one
(`Sinv_S`, `Tinv_T`: each has its inverse written out).

Three letters give the three models that the metatheorems of `MetaTower` read: `e = (1, 0, 0)`, `(1, 2, 0)` and
`(1, 1, 1)`, of orders 162, 54 and 18 once the length is read mod 6.
-/

@[expose] public section

namespace Tristar3.Meta

set_option genInjectivity false in
/-- the residues mod 3 -/
inductive Z3 : Type where
  | c0 : Z3
  | c1 : Z3
  | c2 : Z3
deriving DecidableEq


/-- the sum of two residues -/
def Z3.add : Z3 → Z3 → Z3
  | c0, b => b
  | c1, c0 => c1
  | c1, c1 => c2
  | c1, c2 => c0
  | c2, c0 => c2
  | c2, c1 => c0
  | c2, c2 => c1

/-- the residue that adds to a residue to give `c0` -/
def Z3.neg : Z3 → Z3
  | c0 => c0
  | c1 => c2
  | c2 => c1

theorem Z3.add_assoc : ∀ x y z : Z3, (x.add y).add z = x.add (y.add z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem Z3.add_comm : ∀ x y : Z3, x.add y = y.add x := by
  intro x y; cases x <;> cases y <;> rfl

theorem Z3.add_c0 : ∀ x : Z3, x.add c0 = x := by
  intro x; cases x <;> rfl

theorem Z3.neg_add : ∀ x y : Z3, (x.add y).neg = x.neg.add y.neg := by
  intro x y; cases x <;> cases y <;> rfl

theorem Z3.neg_add_self : ∀ x : Z3, x.neg.add x = c0 := by
  intro x; cases x <;> rfl

theorem Z3.add_rcancel : ∀ x y z : Z3, x.add z = y.add z → x = y := by
  intro x y z h; cases x <;> cases y <;> cases z <;> first | rfl | cases h

/-- the residue of the count at the outer act of a nest, two ways -/
theorem Z3.nest3 : ∀ i j k : Z3, ((i.add j).add k).add c1 = i.add (j.add (k.add c1)) := by
  intro i j k; cases i <;> cases j <;> cases k <;> rfl

/-- the residue of the last place of a nest, two ways -/
theorem Z3.nest4 : ∀ i j k m : Z3,
    (((i.add j).add k).add c1).add (m.add c1) = i.add ((((j.add k).add m).add c1).add c1) := by
  intro i j k m; cases i <;> cases j <;> cases k <;> cases m <;> rfl

set_option genInjectivity false in
/-- the triples of residues mod 3 -/
structure V : Type where
  a : Z3
  b : Z3
  c : Z3
deriving DecidableEq


/-- the sum of two triples -/
def V.add (v w : V) : V := ⟨v.a.add w.a, v.b.add w.b, v.c.add w.c⟩

/-- the triple that adds to a triple to give the triple of residue 0 -/
def V.neg (v : V) : V := ⟨v.a.neg, v.b.neg, v.c.neg⟩

/-- the map of order 6: `(a, b, c) ↦ (-b, -c, -a)` -/
def V.A (v : V) : V := ⟨v.b.neg, v.c.neg, v.a.neg⟩

/-- the triple of residue 0 -/
def V.o : V := ⟨.c0, .c0, .c0⟩

theorem V.ext' {v w : V} (h1 : v.a = w.a) (h2 : v.b = w.b) (h3 : v.c = w.c) : v = w := by
  cases v; cases w; cases h1; cases h2; cases h3; rfl

theorem V.add_assoc (u v w : V) : (u.add v).add w = u.add (v.add w) :=
  ext' (Z3.add_assoc _ _ _) (Z3.add_assoc _ _ _) (Z3.add_assoc _ _ _)

theorem V.add_comm (v w : V) : v.add w = w.add v :=
  ext' (Z3.add_comm _ _) (Z3.add_comm _ _) (Z3.add_comm _ _)

theorem V.add_right_comm (u v w : V) : (u.add v).add w = (u.add w).add v := by
  rw [add_assoc, add_comm v w, ← add_assoc]

theorem V.o_add (v : V) : o.add v = v := ext' rfl rfl rfl

theorem V.add_rcancel {u v : V} (w : V) (h : u.add w = v.add w) : u = v :=
  ext' (Z3.add_rcancel _ _ _ (congrArg V.a h)) (Z3.add_rcancel _ _ _ (congrArg V.b h))
    (Z3.add_rcancel _ _ _ (congrArg V.c h))

theorem V.add_lcancel {u v : V} (w : V) (h : w.add u = w.add v) : u = v := by
  rw [add_comm w u, add_comm w v] at h; exact add_rcancel w h

theorem V.A_add (v w : V) : (v.add w).A = v.A.add w.A :=
  ext' (Z3.neg_add _ _) (Z3.neg_add _ _) (Z3.neg_add _ _)

theorem V.A_o : o.A = o := rfl

/-- `A` has order 6 -/
theorem V.A6 (v : V) : v.A.A.A.A.A.A = v := by
  cases v with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

/-- `A^(2i)`, by the residue `i` of `i` mod 3 -/
def ac : Z3 → V → V
  | .c0, v => v
  | .c1, v => v.A.A
  | .c2, v => v.A.A.A.A

theorem ac_add (i : Z3) (v w : V) : ac i (v.add w) = (ac i v).add (ac i w) := by
  cases i
  · rfl
  · show (v.add w).A.A = v.A.A.add w.A.A; rw [V.A_add, V.A_add]
  · show (v.add w).A.A.A.A = v.A.A.A.A.add w.A.A.A.A; rw [V.A_add, V.A_add, V.A_add, V.A_add]

theorem ac_ac (i j : Z3) (v : V) : ac i (ac j v) = ac (i.add j) v := by
  cases i <;> cases j <;> first | rfl | exact V.A6 _

theorem A_ac_A (i j : Z3) (v : V) : (ac i (ac j v).A).A = ac (i.add (j.add .c1)) v := by
  cases i <;> cases j <;> first | rfl | exact V.A6 _

theorem ac_inj (i : Z3) {v w : V} (h : ac i v = ac i w) : v = w := by
  have e : ∀ u : V, ac i.neg (ac i u) = u := fun u => by rw [ac_ac, Z3.neg_add_self]; rfl
  rw [← e v, h, e w]

/-- the residue of a count mod 3 -/
def r : Nat → Z3
  | 0 => .c0
  | n + 1 => (r n).add .c1

theorem r_add (m : Nat) : ∀ n : Nat, r (m + n) = (r m).add (r n)
  | 0 => (Z3.add_c0 _).symm
  | n + 1 => by
    show (r (m + n)).add .c1 = (r m).add ((r n).add .c1)
    rw [r_add m n, Z3.add_assoc]

/-- counts: the cancellations, with no lemma of Lean's library that reads a proposition as a value -/
theorem nrc {a b : Nat} : ∀ c : Nat, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => nrc c (Nat.succ.inj h)

theorem nlc {a b : Nat} (c : Nat) (h : c + a = c + b) : a = b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h; exact nrc c h

/-- `(a + 1) + (b + 1) = a + b + 1 + 1` -/
theorem nss (a b : Nat) : a + 1 + (b + 1) = a + b + 1 + 1 := congrArg (· + 1) (Nat.add_right_comm a 1 b)

theorem ndbl : ∀ {a b : Nat}, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    rw [nss a a, nss b b] at h
    exact congrArg (· + 1) (ndbl (Nat.succ.inj (Nat.succ.inj h)))

theorem ntri : ∀ {a b : Nat}, a + a + a = b + b + b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    rw [nss a a, nss b b, nss (a + a + 1) a, nss (b + b + 1) b, Nat.add_right_comm (a + a) 1 a,
      Nat.add_right_comm (b + b) 1 b] at h
    exact congrArg (· + 1) (ntri (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

set_option genInjectivity false in
/-- an element of the model: a triple and a count, read as a word of length `2h + 1` -/
structure El : Type where
  vec : V
  h : Nat

theorem El.ext' {p q : El} (h1 : p.vec = q.vec) (h2 : p.h = q.h) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

/-- the act of the model -/
def tr (p q s : El) : El :=
  ⟨(p.vec.add (ac (r p.h) q.vec).A).add (ac ((r p.h).add ((r q.h).add .c1)) s.vec), p.h + q.h + s.h + 1⟩

/-- a letter of the model: a triple of length 1 -/
def lt (e : V) : El := ⟨e, 0⟩

theorem nest_vec (i j k m : Z3) (a b l d e : V) :
    (((a.add (ac i b).A).add (ac (i.add (j.add .c1)) l)).add (ac (((i.add j).add k).add .c1) d).A).add
        (ac ((((i.add j).add k).add .c1).add (m.add .c1)) e) =
      (a.add (ac i ((b.add (ac j l).A).add (ac (j.add (k.add .c1)) d))).A).add
        (ac (i.add ((((j.add k).add m).add .c1).add .c1)) e) := by
  rw [ac_add, ac_add, V.A_add, V.A_add, A_ac_A, ac_ac, Z3.nest4, Z3.nest3, ← V.add_assoc, ← V.add_assoc]

theorem nest_h (a b l d e : Nat) : a + b + l + 1 + d + e + 1 = a + (b + l + d + 1) + e + 1 := by
  rw [Nat.add_right_comm (a + b + l) 1 d, ← Nat.add_assoc a (b + l + d) 1, ← Nat.add_assoc a (b + l) d,
    ← Nat.add_assoc a b l]

theorem mod_nest (a b l d e : El) : tr (tr a b l) d e = tr a (tr b l d) e := by
  apply El.ext'
  · show (((a.vec.add (ac (r a.h) b.vec).A).add (ac ((r a.h).add ((r b.h).add .c1)) l.vec)).add
        (ac (r (a.h + b.h + l.h + 1)) d.vec).A).add (ac ((r (a.h + b.h + l.h + 1)).add ((r d.h).add .c1)) e.vec) =
      (a.vec.add (ac (r a.h) ((b.vec.add (ac (r b.h) l.vec).A).add (ac ((r b.h).add ((r l.h).add .c1)) d.vec))).A).add
        (ac ((r a.h).add ((r (b.h + l.h + d.h + 1)).add .c1)) e.vec)
    show (((a.vec.add (ac (r a.h) b.vec).A).add (ac ((r a.h).add ((r b.h).add .c1)) l.vec)).add
        (ac ((r (a.h + b.h + l.h)).add .c1) d.vec).A).add
          (ac (((r (a.h + b.h + l.h)).add .c1).add ((r d.h).add .c1)) e.vec) =
      (a.vec.add (ac (r a.h) ((b.vec.add (ac (r b.h) l.vec).A).add (ac ((r b.h).add ((r l.h).add .c1)) d.vec))).A).add
        (ac ((r a.h).add (((r (b.h + l.h + d.h)).add .c1).add .c1)) e.vec)
    rw [r_add, r_add, r_add, r_add]
    exact nest_vec _ _ _ _ _ _ _ _ _
  · exact nest_h _ _ _ _ _

theorem mod_pullF (a b u v : El) (h : tr a b u = tr a b v) : u = v := by
  have hh : a.h + b.h + u.h = a.h + b.h + v.h := Nat.succ.inj (congrArg El.h h)
  apply El.ext'
  · exact ac_inj _ (V.add_lcancel _ (congrArg El.vec h))
  · exact nlc _ hh

theorem mod_pullB (a b u v : El) (h : tr u a b = tr v a b) : u = v := by
  have hh : u.h = v.h := nrc _ (nrc _ (Nat.succ.inj (congrArg El.h h)))
  have hv : ((u.vec.add (ac (r u.h) a.vec).A).add (ac ((r u.h).add ((r a.h).add .c1)) b.vec)) =
      ((v.vec.add (ac (r v.h) a.vec).A).add (ac ((r v.h).add ((r a.h).add .c1)) b.vec)) := congrArg El.vec h
  rw [hh] at hv
  exact El.ext' (V.add_rcancel _ (V.add_rcancel _ hv)) hh

/-- the vector of a cube `x x x` of the model, from the residue of its count -/
def S (i : Z3) (v : V) : V := (v.add (ac i v).A).add (ac (i.add (i.add .c1)) v)

/-- the vector `u + A^(2j) u` -/
def Tj (j : Z3) (v : V) : V := v.add (ac j v)

/-- the inverse of `S i` -/
def Sinv : Z3 → V → V
  | .c0, v => ⟨(v.a.neg).add (v.b.neg), (v.b.neg).add (v.c.neg), (v.a.neg).add (v.c.neg)⟩
  | .c1, v => ⟨v.a, v.b, v.c⟩
  | .c2, v => ⟨(v.a.neg).add (v.c.neg), (v.a.neg).add (v.b.neg), (v.b.neg).add (v.c.neg)⟩

/-- the inverse of `Tj j` -/
def Tinv : Z3 → V → V
  | .c0, v => ⟨v.a.neg, v.b.neg, v.c.neg⟩
  | .c1, v => ⟨((v.a.neg).add (v.b.neg)).add (v.c), ((v.a).add (v.b.neg)).add (v.c.neg),
      ((v.a.neg).add (v.b)).add (v.c.neg)⟩
  | .c2, v => ⟨((v.a.neg).add (v.b)).add (v.c.neg), ((v.a.neg).add (v.b.neg)).add (v.c),
      ((v.a).add (v.b.neg)).add (v.c.neg)⟩

theorem Sinv_S (i : Z3) (v : V) : Sinv i (S i v) = v := by
  cases v with
  | mk a b c => cases i <;> cases a <;> cases b <;> cases c <;> rfl

theorem Tinv_T (j : Z3) (v : V) : Tinv j (Tj j v) = v := by
  cases v with
  | mk a b c => cases j <;> cases a <;> cases b <;> cases c <;> rfl

theorem S_inj (i : Z3) {v w : V} (h : S i v = S i w) : v = w := by
  rw [← Sinv_S i v, h, Sinv_S i w]

theorem Tj_inj (j : Z3) {v w : V} (h : Tj j v = Tj j w) : v = w := by
  rw [← Tinv_T j v, h, Tinv_T j w]

theorem mod_join (u v x y : El) (h1 : tr u x u = tr v y v) (h2 : tr x x x = tr y y y) : u = v := by
  have hx : x.h = y.h := ntri (Nat.succ.inj (congrArg El.h h2))
  have hv2 : S (r x.h) x.vec = S (r y.h) y.vec := congrArg El.vec h2
  rw [hx] at hv2
  have hxv : x.vec = y.vec := S_inj _ hv2
  have hl : u.h + x.h + u.h = v.h + y.h + v.h := Nat.succ.inj (congrArg El.h h1)
  rw [← hx, Nat.add_right_comm u.h x.h u.h, Nat.add_right_comm v.h x.h v.h] at hl
  have hu : u.h = v.h := ndbl (nrc _ hl)
  have hv1 : (u.vec.add (ac (r u.h) x.vec).A).add (ac ((r u.h).add ((r x.h).add .c1)) u.vec) =
      (v.vec.add (ac (r v.h) y.vec).A).add (ac ((r v.h).add ((r y.h).add .c1)) v.vec) := congrArg El.vec h1
  rw [← hu, ← hx, ← hxv, V.add_right_comm u.vec, V.add_right_comm v.vec] at hv1
  exact El.ext' (Tj_inj _ (V.add_rcancel _ hv1)) hu

/-- the six exchanges in `Mod e`, at every `e` -/
theorem mod_eBTF (e : V) : tr (lt e.neg) (lt V.o) (tr (lt V.o) (lt V.o) (lt V.o)) =
    tr (lt V.o) (lt V.o) (tr (lt V.o) (lt e) (lt V.o)) := by
  cases e with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem mod_eFTB (e : V) : tr (lt e) (lt V.o) (tr (lt V.o) (lt V.o) (lt V.o)) =
    tr (lt V.o) (lt V.o) (tr (lt V.o) (lt e.neg) (lt V.o)) := by
  cases e with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem mod_eTFB (e : V) : tr (lt V.o) (lt e) (tr (lt e) (lt e) (lt e)) =
    tr (lt e) (lt e) (tr (lt e) (lt e.neg) (lt e)) := by
  cases e with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem mod_eBFT (e : V) : tr (lt e.neg) (lt e) (tr (lt e) (lt e) (lt e)) =
    tr (lt e) (lt e) (tr (lt e) (lt V.o) (lt e)) := by
  cases e with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem mod_eTBF (e : V) : tr (lt V.o) (lt e.neg) (tr (lt e.neg) (lt e.neg) (lt e.neg)) =
    tr (lt e.neg) (lt e.neg) (tr (lt e.neg) (lt e) (lt e.neg)) := by
  cases e with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem mod_eFBT (e : V) : tr (lt e) (lt e.neg) (tr (lt e.neg) (lt e.neg) (lt e.neg)) =
    tr (lt e.neg) (lt e.neg) (tr (lt e.neg) (lt V.o) (lt e.neg)) := by
  cases e with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

/-- every `Mod e` holds the eleven lines -/
theorem mod_lines (e : V) : Lines tr (lt e) (lt e.neg) (lt V.o) (fun p q => p = q) where
  carry := fun _ _ a c h => congrArg (fun w => tr a w c) h
  pullF := mod_pullF
  pullB := mod_pullB
  eBTF := mod_eBTF e
  eFTB := mod_eFTB e
  eTFB := mod_eTFB e
  eBFT := mod_eBFT e
  eTBF := mod_eTBF e
  eFBT := mod_eFBT e
  meet := fun _ _ _ h1 h2 => h1.trans h2.symm
  nest := mod_nest

#print axioms Z3.add_assoc
#print axioms Z3.add_comm
#print axioms Z3.add_c0
#print axioms Z3.neg_add
#print axioms Z3.neg_add_self
#print axioms Z3.add_rcancel
#print axioms Z3.nest3
#print axioms Z3.nest4
#print axioms V.ext'
#print axioms V.add_assoc
#print axioms V.add_comm
#print axioms V.add_right_comm
#print axioms V.o_add
#print axioms V.add_rcancel
#print axioms V.add_lcancel
#print axioms V.A_add
#print axioms V.A_o
#print axioms V.A6
#print axioms ac_add
#print axioms ac_ac
#print axioms A_ac_A
#print axioms ac_inj
#print axioms r_add
#print axioms nrc
#print axioms nlc
#print axioms nss
#print axioms ndbl
#print axioms ntri
#print axioms El.ext'
#print axioms nest_vec
#print axioms nest_h
#print axioms mod_nest
#print axioms mod_pullF
#print axioms mod_pullB
#print axioms Sinv_S
#print axioms Tinv_T
#print axioms S_inj
#print axioms Tj_inj
#print axioms mod_join
#print axioms mod_eBTF
#print axioms mod_eFTB
#print axioms mod_eTFB
#print axioms mod_eBFT
#print axioms mod_eTBF
#print axioms mod_eFBT
#print axioms mod_lines

end Tristar3.Meta
