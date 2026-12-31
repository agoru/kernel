module

public import MetaInt

/-! # Metatheorems: the words as quaternions with integer coordinates, a model of the eleven lines

**A metatheorem**. A model of the lines, read with Lean's core library: a statement about the rules, never a step of a
derivation (the header of `MetaLines`).

`Qn` is the quaternion `(a + b ω) + (c + d ω) j` with `ω² = -1 - ω`, `j² = -1` and `j ω = ω² j`, on integer
coordinates: an order of the quaternion algebra over the rationals ramified at 3 and at infinity (standard, not in
Lean). Its product is associative (`Qn.mul_assoc`), an integer commutes with every quaternion (`Qn.k_comm`), and a
quaternion with its conjugate gives the norm (`Qn.conj_mul`).

The letters are `3 + v` (`lq`), where `v` (`vq`) is one of three quaternions of square `-3` that add up to 0. The
square of a letter is `6 (1 + v)`, its cube `24 v` and its sixth power `-1728`, an integer (computed). Read up to
integers, as rotations, the letters are sixths of a turn about three axes of one plane, a third of a turn apart, and
the cube of a letter is the half turn about its axis, which exchanges the two others (computed). A closed word (`Wd`)
is read by its length (`Wd.len`) and its quaternion (`Wd.q`), the product of its letters. `kq_lines`: one length and
one quaternion is a tie that holds the eleven lines. The pulls hold because the quaternion of a word has an inverse up
to an integer other than 0 (`Wd.inv`; its norm is a power of 12, computed), and the exchanges are six products.
-/

@[expose] public section

namespace Tristar3.Meta.Rank

/-! ## The quaternions with integer coordinates -/

set_option genInjectivity false in
/-- `(a + b ω) + (c + d ω) j`, with `ω^2 = -1 - ω`, `j^2 = -1` and `j ω = ω^2 j` -/
structure Qn (α : Type) : Type where
  a : α
  b : α
  c : α
  d : α

namespace Qn
/-- the product, over any type with a sum, a product and an opposite -/
def mul' {α : Type} [Add α] [Mul α] [Neg α] (x y : Qn α) : Qn α :=
  ⟨x.a * y.a + -(x.b * y.b) + (-(x.c * y.c) + (x.c * y.d + -(x.d * y.d))),
   x.a * y.b + x.b * y.a + -(x.b * y.b) + (-(x.d * y.c) + x.c * y.d),
   x.a * y.c + -(x.b * y.d) + (x.c * y.a + -(x.c * y.b) + x.d * y.b),
   x.a * y.d + x.b * y.c + -(x.b * y.d) + (x.d * y.a + -(x.c * y.b))⟩
def add' {α : Type} [Add α] (x y : Qn α) : Qn α := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def neg' {α : Type} [Neg α] (x : Qn α) : Qn α := ⟨-x.a, -x.b, -x.c, -x.d⟩
/-- the conjugate -/
def conj' {α : Type} [Add α] [Neg α] (x : Qn α) : Qn α := ⟨x.a + -x.b, -x.b, -x.c, -x.d⟩
/-- the norm -/
def norm' {α : Type} [Add α] [Mul α] [Neg α] (x : Qn α) : α :=
  x.a * x.a + -(x.a * x.b) + x.b * x.b + (x.c * x.c + -(x.c * x.d) + x.d * x.d)

instance : Mul (Qn Int) := ⟨mul'⟩
instance : Add (Qn Int) := ⟨add'⟩
instance : Neg (Qn Int) := ⟨neg'⟩
instance : Mul (Qn Ex) := ⟨mul'⟩
instance : Add (Qn Ex) := ⟨add'⟩
instance : Neg (Qn Ex) := ⟨neg'⟩
/-- an integer as a quaternion -/
def k (c : Int) : Qn Int := ⟨c, 0, 0, 0⟩
def conj (x : Qn Int) : Qn Int := conj' x
def norm (x : Qn Int) : Int := norm' x

/-- the variables `n, n + 1, n + 2, n + 3` as a quaternion of expressions -/
def q (n : Nat) : Qn Ex := ⟨.v n, .v (n + 1), .v (n + 2), .v (n + 3)⟩
/-- a variable as a quaternion -/
def kv (n : Nat) : Qn Ex := ⟨.v n, .c 0, .c 0, .c 0⟩

theorem ext' {α : Type} : ∀ {x y : Qn α}, x.a = y.a → x.b = y.b → x.c = y.c → x.d = y.d → x = y
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

/-- two quaternions of expressions, equal by their coefficients at each coordinate -/
def eqv (x y : Qn Ex) : Bool :=
  (x.a.pol.add (y.a.pol.smul (-1))).nil && ((x.b.pol.add (y.b.pol.smul (-1))).nil &&
    ((x.c.pol.add (y.c.pol.smul (-1))).nil && (x.d.pol.add (y.d.pol.smul (-1))).nil))
def at' (r : Nat → Int) (x : Qn Ex) : Qn Int := ⟨x.a.at' r, x.b.at' r, x.c.at' r, x.d.at' r⟩
theorem and_split : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true
  | true, true, _ => ⟨rfl, rfl⟩
theorem same (r : Nat → Int) (x y : Qn Ex) (h : eqv x y = true) : at' r x = at' r y :=
  ext' (Ex.same r _ _ (and_split h).1) (Ex.same r _ _ (and_split (and_split h).2).1)
    (Ex.same r _ _ (and_split (and_split (and_split h).2).2).1)
    (Ex.same r _ _ (and_split (and_split (and_split h).2).2).2)

theorem mul_assoc (x y z : Qn Int) : x * y * z = x * (y * z) :=
  same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d])
    (q 0 * q 4 * q 8) (q 0 * (q 4 * q 8)) (by decide +kernel)
theorem k_comm (c : Int) (x : Qn Int) : k c * x = x * k c :=
  same (env [c, x.a, x.b, x.c, x.d]) (kv 0 * q 1) (q 1 * kv 0) (by decide +kernel)
theorem k_mul (c e : Int) : k c * k e = k (c * e) :=
  same (env [c, e]) (kv 0 * kv 1) ⟨.mul (.v 0) (.v 1), .c 0, .c 0, .c 0⟩ (by decide +kernel)
theorem one_mul (x : Qn Int) : k 1 * x = x :=
  same (env [x.a, x.b, x.c, x.d]) (mul' ⟨.c 1, .c 0, .c 0, .c 0⟩ (q 0)) (q 0) (by decide +kernel)
theorem mul_one (x : Qn Int) : x * k 1 = x := by rw [← k_comm, one_mul]
theorem conj_mul (x : Qn Int) : conj x * x = k (norm x) :=
  same (env [x.a, x.b, x.c, x.d]) (conj' (q 0) * q 0) ⟨norm' (q 0), .c 0, .c 0, .c 0⟩ (by decide +kernel)
theorem mul_conj (x : Qn Int) : x * conj x = k (norm x) :=
  same (env [x.a, x.b, x.c, x.d]) (q 0 * conj' (q 0)) ⟨norm' (q 0), .c 0, .c 0, .c 0⟩ (by decide +kernel)
theorem mul_add (x y z : Qn Int) : x * (y + z) = x * y + x * z :=
  same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d, z.a, z.b, z.c, z.d])
    (q 0 * (q 4 + q 8)) (q 0 * q 4 + q 0 * q 8) (by decide +kernel)

/-- an integer other than 0 is cancelled -/
theorem k_cancel {c : Int} (hc : c ≠ 0) {x y : Qn Int} (h : k c * x = k c * y) : x = y := by
  have e : ∀ z : Qn Int, k c * z = ⟨c * z.a, c * z.b, c * z.c, c * z.d⟩ := fun z =>
    same (env [c, z.a, z.b, z.c, z.d]) (kv 0 * q 1) 
      ⟨.mul (.v 0) (.v 1), .mul (.v 0) (.v 2), .mul (.v 0) (.v 3), .mul (.v 0) (.v 4)⟩
      (by decide +kernel)
  rw [e, e] at h
  exact ext' (Z.mul_cancel hc (congrArg a h)) (Z.mul_cancel hc (congrArg b h)) (Z.mul_cancel hc (congrArg Qn.c h))
    (Z.mul_cancel hc (congrArg d h))
end Qn

/-! ## The words read as quaternions: a model of the eleven lines -/

set_option genInjectivity false in
/-- the three letters -/
inductive Lt : Type where
  | F : Lt
  | B : Lt
  | T : Lt

/-- the letter carried by the cube of `q`: `q` keeps itself and exchanges the two others -/
def sw : Lt → Lt → Lt
  | .F, .F => .F | .F, .B => .T | .F, .T => .B
  | .B, .F => .T | .B, .B => .B | .B, .T => .F
  | .T, .F => .B | .T, .B => .F | .T, .T => .T

set_option genInjectivity false in
/-- the closed words: a letter, or the act of three words -/
inductive Wd : Type where
  | l : Lt → Wd
  | tri : Wd → Wd → Wd → Wd

/-- the part of a letter off the integers, a square root of -3; the three add up to 0 -/
def vq : Lt → Qn Int
  | .F => ⟨0, 0, -2, -1⟩
  | .B => ⟨0, 0, 1, -1⟩
  | .T => ⟨0, 0, 1, 2⟩
/-- a letter: `3` and its square root of -3 -/
def lq : Lt → Qn Int
  | .F => ⟨3, 0, -2, -1⟩
  | .B => ⟨3, 0, 1, -1⟩
  | .T => ⟨3, 0, 1, 2⟩

def Wd.q : Wd → Qn Int
  | .l p => lq p
  | .tri a b c => a.q * b.q * c.q
def Wd.len : Wd → Nat
  | .l _ => 1
  | .tri a b c => a.len + b.len + c.len

/-- a positive integer is not 0 -/
theorem nz (n : Nat) : Int.ofNat (n + 1) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

/-- a quaternion with an inverse up to an integer other than 0 -/
def Inv (x : Qn Int) : Prop := ∃ (y : Qn Int) (c : Int), c ≠ 0 ∧ y * x = Qn.k c ∧ x * y = Qn.k c

theorem inv_of_norm {x : Qn Int} (h : Qn.norm x ≠ 0) : Inv x := ⟨Qn.conj x, _, h, Qn.conj_mul x, Qn.mul_conj x⟩

theorem mul_ne {c e : Int} (hc : c ≠ 0) (he : e ≠ 0) : c * e ≠ 0 :=
  fun h => (Z.mul_zero_cases h).elim hc he

theorem inv_mul {x y : Qn Int} : Inv x → Inv y → Inv (x * y)
  | ⟨x', c, hc, h1, h2⟩, ⟨y', e, he, h3, h4⟩ => by
      refine ⟨y' * x', c * e, mul_ne hc he, ?_, ?_⟩
      · rw [Qn.mul_assoc, ← Qn.mul_assoc x', h1, ← Qn.mul_assoc, ← Qn.k_comm, Qn.mul_assoc, h3, Qn.k_mul]
      · rw [Qn.mul_assoc, ← Qn.mul_assoc y, h4, ← Qn.mul_assoc, ← Qn.k_comm, Qn.mul_assoc, h2, Qn.k_mul, Z.mul_comm]

theorem inv_lq (p : Lt) : Inv (lq p) := inv_of_norm (by cases p <;> exact nz _)
theorem inv_vq (p : Lt) : Inv (vq p) := inv_of_norm (by cases p <;> exact nz _)

theorem lcancel {x y z : Qn Int} (hx : Inv x) (h : x * y = x * z) : y = z := by
  obtain ⟨x', c, hc, h1, _⟩ := hx
  apply Qn.k_cancel hc
  rw [← h1, Qn.mul_assoc, Qn.mul_assoc, h]
theorem rcancel {x y z : Qn Int} (hx : Inv x) (h : y * x = z * x) : y = z := by
  obtain ⟨x', c, hc, _, h2⟩ := hx
  apply Qn.k_cancel hc
  rw [Qn.k_comm, Qn.k_comm, ← h2, ← Qn.mul_assoc, ← Qn.mul_assoc, h]

theorem Wd.inv : ∀ w : Wd, Inv w.q
  | .l p => inv_lq p
  | .tri a b c => inv_mul (inv_mul a.inv b.inv) c.inv

/-- one length and one quaternion -/
def Kq (u v : Wd) : Prop := u.len = v.len ∧ u.q = v.q

theorem lcanNat {a b c : Nat} (h : a + b = a + c) : b = c := by
  rw [Nat.add_comm a, Nat.add_comm a] at h; exact addCancel h

/-- **A metatheorem.** The words read by their length and their quaternion hold the eleven lines. -/
theorem kq_lines : Lines Wd.tri (.l .F) (.l .B) (.l .T) Kq where
  carry u v a c h := by
    refine ⟨?_, ?_⟩
    · show a.len + u.len + c.len = a.len + v.len + c.len; rw [h.1]
    · show a.q * u.q * c.q = a.q * v.q * c.q; rw [h.2]
  pullF a b u v h := ⟨lcanNat h.1, lcancel (inv_mul a.inv b.inv) h.2⟩
  pullB a b u v h := ⟨addCancel (addCancel h.1), rcancel a.inv (rcancel b.inv h.2)⟩
  eBTF := ⟨rfl, rfl⟩
  eFTB := ⟨rfl, rfl⟩
  eTFB := ⟨rfl, rfl⟩
  eBFT := ⟨rfl, rfl⟩
  eTBF := ⟨rfl, rfl⟩
  eFBT := ⟨rfl, rfl⟩
  meet a b c h1 h2 := ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  nest a b l d e := by
    refine ⟨?_, ?_⟩
    · show a.len + b.len + l.len + d.len + e.len = a.len + (b.len + l.len + d.len) + e.len
      rw [Nat.add_assoc a.len b.len, Nat.add_assoc a.len]
    · show a.q * b.q * l.q * d.q * e.q = a.q * (b.q * l.q * d.q) * e.q
      rw [Qn.mul_assoc a.q b.q, Qn.mul_assoc a.q]

namespace Qn
#print axioms ext'
#print axioms and_split
#print axioms same
#print axioms mul_assoc
#print axioms k_comm
#print axioms k_mul
#print axioms one_mul
#print axioms mul_one
#print axioms conj_mul
#print axioms mul_conj
#print axioms mul_add
#print axioms k_cancel
end Qn
#print axioms nz
#print axioms inv_of_norm
#print axioms mul_ne
#print axioms inv_mul
#print axioms inv_lq
#print axioms inv_vq
#print axioms lcancel
#print axioms rcancel
#print axioms Wd.inv
#print axioms lcanNat
#print axioms kq_lines

end Tristar3.Meta.Rank
