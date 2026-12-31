module

public import MetaRank
public import MetaTower

/-! # Metatheorems: one sequence of strings of letters in which any family of one-to-one maps can be read

**A metatheorem**. A statement about every derivation over the lines and a family of ties, read with Lean's core
library, never a step of a derivation (the header of `MetaLines`). It speaks of strings of letters and of the eleven
lines, and of no assembly of them.

By `coxeter_limit` and `artin_limit` of `MetaRank` chains alone do not state the relations of a diagram with two nodes
that are not joined, with the nodes apart. Here the relations are ties beside the lines, premises, and the question is
what they give. The answer is the same for every family: what the relations give for one-to-one maps, and no more.

For every count `N` there are strings of letters `aw N 0, ..., aw N N`, all of one length: `aw N i` is a fixed string
`ro` between `i` rounds of a fixed string `wt`, a fixed string `wv` and their inverses, each inverse a string of
letters, up to laps, with `N - i` pairs of a round and its inverse to keep the length. Take any type `Y`, any one-to-one
maps `g 0, ..., g N` of it, and any family `P` of relations between strings of the places `0, ..., N` that hold for the
maps, each with as many places on both sides. Each relation is a tie of two strings in front of a word variable
(`Fam`).

- `hold`: the lines with the ties of `P`, written in the strings `aw`, tie no two strings of places, of one number of
  places, whose maps differ at a point of `Y`.
- `hold_cubes`: when each `g i` is its own inverse, the same with `cw N i` in place of `aw N i`: the letter `F` three
  times between the strings `kw N i` and `kw1 N i`, whose maps are inverse to each other in the model (`R_kw_back`).
- `hold_letters`, `hold_cubes_letters`: the three letters stay apart, whatever `P` is, each relation with as many places
  on both sides.

The model is written on sixty points. The three letters move the points as `mv` says, and each letter meets labels on
its way (`lb`), three free ones, `t`, `v`, `h`. Whatever three one-to-one maps of a type are put for the labels, the
points with the values of the labels hold the eleven lines (`pts_lines`). Four strings `wt`, `wv`, `wh`, `wg` come back
to every point (`closed`); at the point `o` they are read as `t`, `v`, `h` and `t` (`at_o`), and at every other point
the commutator `ro` of `wg` and `wh` is read as nothing or `wt` and `wv` are (`off_o`). So `ro` between a string and its
inverse depends on the string at `o` alone, and there the labels are ours to choose: `t` a shift of the integers, `h` a
shift on a half line, `v` the maps `g i` in turn (`bt`, `bh`, `bv`).

With `Y` a group and `g i` the products with its elements, `hold` says that the relations of a group, written with as
many letters on each side, tie no two strings of one number of letters that differ in the group. So a family of ties
that holds a given group beside the letters exists for every such group, and says nothing particular of that group. That
such strings exist is known, up to the step to strings of one length. The group of the six exchanges modulo the lap is
an amalgam of two finite groups, so it is virtually free and hyperbolic (standard), and in a hyperbolic group every
subgroup that is not almost cyclic contains free subgroups of every countable rank whose own relations give nothing more
in the whole group (Olshanskii, The SQ-universality of hyperbolic groups, 1995, Theorem 3; not in Lean). Here the
strings are written, and the model too.
-/

@[expose] public section

namespace Tristar3.Meta.Hold
open Rank

/-! ## A sort of one-to-one maps, beside the number of letters -/

set_option genInjectivity false in
/-- a one-to-one map of a type onto itself, with its inverse -/
structure Bj (X : Type) : Type where
  f : X → X
  g : X → X
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x

set_option genInjectivity false in
/-- a one-to-one map beside a number of letters -/
structure BE (X : Type) : Type where
  p : Bj X
  n : Nat

variable {X : Type}

/-- the identity -/
def Bj.one : Bj X := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩
/-- the inverse -/
def Bj.inv (a : Bj X) : Bj X := ⟨a.g, a.f, a.fg, a.gf⟩
/-- the composite, `a` applied first -/
def Bj.comp (a b : Bj X) : Bj X :=
  ⟨fun x => b.f (a.f x), fun x => a.g (b.g x),
    fun x => by show a.g (b.g (b.f (a.f x))) = x; rw [b.gf, a.gf],
    fun x => by show b.f (a.f (a.g (b.g x))) = x; rw [a.fg, b.fg]⟩

/-- the act: the three maps composed, the first applied first, the numbers of letters added -/
def btri (a b c : BE X) : BE X := ⟨(a.p.comp b.p).comp c.p, a.n + b.n + c.n⟩
/-- the tie: one image at every point, and one number of letters -/
def btie (a b : BE X) : Prop := (∀ x, a.p.f x = b.p.f x) ∧ a.n = b.n

theorem nest_n (a b l d e : Nat) : a + b + l + d + e = a + (b + l + d) + e := by
  rw [Nat.add_assoc a b l, Nat.add_assoc a (b + l) d]

/-- any three one-to-one maps that hold the six exchanges, beside the number of letters, hold the eleven lines -/
theorem lines_of (F B T : Bj X)
    (eBTF : ∀ x, T.f (T.f (T.f (T.f (B.f x)))) = T.f (F.f (T.f (T.f (T.f x)))))
    (eFTB : ∀ x, T.f (T.f (T.f (T.f (F.f x)))) = T.f (B.f (T.f (T.f (T.f x)))))
    (eTFB : ∀ x, F.f (F.f (F.f (F.f (T.f x)))) = F.f (B.f (F.f (F.f (F.f x)))))
    (eBFT : ∀ x, F.f (F.f (F.f (F.f (B.f x)))) = F.f (T.f (F.f (F.f (F.f x)))))
    (eTBF : ∀ x, B.f (B.f (B.f (B.f (T.f x)))) = B.f (F.f (B.f (B.f (B.f x)))))
    (eFBT : ∀ x, B.f (B.f (B.f (B.f (F.f x)))) = B.f (T.f (B.f (B.f (B.f x))))) :
    Lines (@btri X) ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ btie where
  carry := fun u v a c h =>
    ⟨fun x => by show c.p.f (u.p.f (a.p.f x)) = c.p.f (v.p.f (a.p.f x)); rw [h.1],
      by show a.n + u.n + c.n = a.n + v.n + c.n; rw [h.2]⟩
  pullF := fun a b u v h =>
    ⟨fun x => by
      have e : u.p.f (b.p.f (a.p.f (a.p.g (b.p.g x)))) = v.p.f (b.p.f (a.p.f (a.p.g (b.p.g x)))) := h.1 _
      rw [a.p.fg, b.p.fg] at e; exact e,
    nlc (a.n + b.n) h.2⟩
  pullB := fun a b u v h =>
    ⟨fun x => by
      have e : b.p.f (a.p.f (u.p.f x)) = b.p.f (a.p.f (v.p.f x)) := h.1 x
      have e1 := congrArg a.p.g (congrArg b.p.g e)
      rw [b.p.gf, b.p.gf, a.p.gf, a.p.gf] at e1; exact e1,
    by
      have e : u.n + a.n + b.n = v.n + a.n + b.n := h.2
      exact nrc a.n (nrc b.n e)⟩
  eBTF := ⟨eBTF, rfl⟩
  eFTB := ⟨eFTB, rfl⟩
  eTFB := ⟨eTFB, rfl⟩
  eBFT := ⟨eBFT, rfl⟩
  eTBF := ⟨eTBF, rfl⟩
  eFBT := ⟨eFBT, rfl⟩
  meet := fun _ _ _ h1 h2 => ⟨fun x => (h1.1 x).trans (h2.1 x).symm, h1.2.trans h2.2.symm⟩
  nest := fun a b l d e => ⟨fun _ => rfl, nest_n a.n b.n l.n d.n e.n⟩

/-! ## Strings of letters -/

/-- a string of letters as a string of words -/
def lw : List L3 → List Tm
  | [] => []
  | a :: l => a.tm :: lw l
/-- the map of a letter -/
def lt (F B T : Bj X) : L3 → Bj X
  | .F => F
  | .B => B
  | .T => T
/-- the map of a string of letters, the first applied first -/
def run (F B T : Bj X) : List L3 → X → X
  | [], x => x
  | a :: l, x => run F B T l ((lt F B T a).f x)

section
variable (F B T : Bj X)

theorem run_app : ∀ (s t : List L3) (x : X), run F B T (s ++ t) x = run F B T t (run F B T s x)
  | [], _, _ => rfl
  | _ :: s, t, _ => run_app s t _

/-- a string of an odd number of letters written in front of a word takes one more letter `T` behind it -/
def tl (T : Bj X) : List L3 → X → X
  | [], x => x
  | [_], x => T.f x
  | _ :: _ :: s, x => tl T s x
/-- the letters that a string brings when it is written in front of a word -/
def nl : List L3 → Nat
  | [] => 0
  | [_] => 2
  | _ :: _ :: s => nl s + 2

theorem ev_p (ρ : Nat → BE X) (a : L3) : (a.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p = lt F B T a := by cases a <;> rfl
theorem ev_n (ρ : Nat → BE X) (a : L3) : (a.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n = 1 := by cases a <;> rfl

/-- the map of a string written in front of a word: the string, then the word, then the letter behind it -/
theorem fr_f (ρ : Nat → BE X) (w : Tm) : ∀ (s : List L3) (x : X),
    ((fr (lw s) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.f x =
      tl T s ((w.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.f (run F B T s x))
  | [], _ => rfl
  | [a], x => by
    show T.f ((w.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.f ((a.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.f x)) = _
    rw [ev_p]; rfl
  | a :: b :: s, x => by
    show ((fr (lw s) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.f ((b.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.f
      ((a.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.f x)) = _
    rw [ev_p, ev_p, fr_f ρ w s]; rfl
theorem fr_n (ρ : Nat → BE X) (w : Tm) : ∀ s : List L3,
    ((fr (lw s) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n = (w.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n + nl s
  | [] => rfl
  | [a] => by
    show (a.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n + (w.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n + 1 = _
    rw [ev_n, Nat.add_comm 1]; rfl
  | a :: b :: s => by
    show (a.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n + (b.tm.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n +
      ((fr (lw s) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).n = _
    rw [ev_n, ev_n, fr_n ρ w s, Nat.add_comm (1 + 1)]; rfl

theorem tl_len : ∀ (s t : List L3), s.length = t.length → tl T s = tl T t
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: _ :: s, _ :: _ :: t, h => tl_len s t (Nat.succ.inj (Nat.succ.inj h))
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | [_], _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | _ :: _ :: _, [_], h => Nat.noConfusion (Nat.succ.inj h)
theorem nl_len : ∀ (s t : List L3), s.length = t.length → nl s = nl t
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: _ :: s, _ :: _ :: t, h => congrArg (· + 2) (nl_len s t (Nat.succ.inj (Nat.succ.inj h)))
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | [_], _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)
  | _ :: _ :: _, [_], h => Nat.noConfusion (Nat.succ.inj h)
theorem tl_inj : ∀ (s : List L3) {x y : X}, tl T s x = tl T s y → x = y
  | [], _, _, h => h
  | [_], x, y, h => by have e := congrArg T.g h; exact (T.gf x).symm.trans (e.trans (T.gf y))
  | _ :: _ :: s, _, _, h => tl_inj s h

/-- two strings of one length and one map give tied words in front of every word -/
theorem fr_tie (ρ : Nat → BE X) (w : Tm) (s t : List L3) (l : s.length = t.length)
    (h : ∀ x, run F B T s x = run F B T t x) :
    btie ((fr (lw s) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ) ((fr (lw t) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ) :=
  ⟨fun x => by rw [fr_f, fr_f, h x, tl_len T s t l], by rw [fr_n, fr_n, nl_len s t l]⟩
/-- tied words of two strings of one length give one map -/
theorem fr_cancel (ρ : Nat → BE X) (w : Tm) (s t : List L3) (l : s.length = t.length)
    (h : btie ((fr (lw s) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ) ((fr (lw t) w).ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ)) (x : X) :
    run F B T s x = run F B T t x := by
  have e := h.1 x
  rw [fr_f, fr_f, tl_len T s t l] at e
  have e2 := congrArg (w.ev btri ⟨F, 1⟩ ⟨B, 1⟩ ⟨T, 1⟩ ρ).p.g (tl_inj T t e)
  rw [Bj.gf, Bj.gf] at e2; exact e2
end

/-! ## Labels: a string read with labels on its way -/

set_option genInjectivity false in
/-- the labels: three one-to-one maps and their inverses -/
inductive Lb : Type where
  | t : Lb
  | t1 : Lb
  | v : Lb
  | v1 : Lb
  | h : Lb
  | h1 : Lb
deriving DecidableEq

def Lb.inv : Lb → Lb
  | .t => .t1 | .t1 => .t | .v => .v1 | .v1 => .v | .h => .h1 | .h1 => .h
/-- a label read at three one-to-one maps -/
def Lb.f {Z : Type} (t v h : Bj Z) : Lb → Z → Z
  | .t => t.f | .t1 => t.g | .v => v.f | .v1 => v.g | .h => h.f | .h1 => h.g
/-- a string of labels in the order of time -/
def tm' {Z : Type} (t v h : Bj Z) : List Lb → Z → Z
  | [], z => z
  | a :: l, z => tm' t v h l (a.f t v h z)
/-- a string of labels, the last first -/
def ap {Z : Type} (t v h : Bj Z) : List Lb → Z → Z
  | [], z => z
  | a :: l, z => a.f t v h (ap t v h l z)
/-- one more label, cancelled with the one before it when the two are inverse -/
def push (a : Lb) : List Lb → List Lb
  | [] => [a]
  | b :: l => if b = a.inv then l else a :: b :: l
def pushs : List Lb → List Lb → List Lb
  | [], l => l
  | a :: s, l => pushs s (push a l)

section
variable {Z : Type} (t v h : Bj Z)
theorem Lb.f_inv (a : Lb) (z : Z) : a.f t v h (a.inv.f t v h z) = z := by
  cases a
  · exact t.fg z
  · exact t.gf z
  · exact v.fg z
  · exact v.gf z
  · exact h.fg z
  · exact h.gf z
theorem ap_push (a : Lb) (l : List Lb) (z : Z) : ap t v h (push a l) z = a.f t v h (ap t v h l z) := by
  cases l with
  | nil => rfl
  | cons b l =>
    show ap t v h (if b = a.inv then l else a :: b :: l) z = _
    split
    · next e => subst e; exact (Lb.f_inv t v h a _).symm
    · rfl
theorem ap_pushs : ∀ (s l : List Lb) (z : Z), ap t v h (pushs s l) z = tm' t v h s (ap t v h l z)
  | [], _, _ => rfl
  | a :: s, l, z => by
    show ap t v h (pushs s (push a l)) z = tm' t v h s (a.f t v h (ap t v h l z))
    rw [ap_pushs s, ap_push]
end


/-! ## Sixty points and their labels -/

/-- the digit of a number at a place, in base 64: a table of points written as one number -/
def nth (l i : Nat) : Nat := l / 64 ^ i % 64
/-- the labels at a point -/
def lbl : List (Nat × List Lb) → Nat → List Lb
  | [], _ => []
  | (i, s) :: l, p => if i = p then s else lbl l p

/-- where a letter takes a point: the digit at the place of the point -/
def mv : L3 → Nat
  | .F => 0x4607b25ece337d874d493388b964300dbe6f734c458cfda21991f7d4033be8b501b65a029c9121a6aad590a6a6
  | .B => 0x99951a70914a92542aa0cc348eb74eee10815c8df8b84027ea02f1b764c31877afd584b98ac3db54d5a97f3c91
  | .T => 0xab4c33a78b32bf98e6ef7519436b9ea3a61f56030977558b8489d33ebc526e23a41020e51c5b465d101c05a28d
/-- the point that a letter takes to a point -/
def mvi : L3 → Nat
  | .F => 0x51397561d5e2d3886892b3f61461cd2c03837dc23acf9c639816b2dea111bafee97adc154822ac65b8099cc416
  | .B => 0x9db3208563ec08162d41f5caab012f73bcb3acb99a0d1a77238e8e8c51f954d0312681ae674da2493d5e52591d
  | .T => 0xbe6cb6baa7bae34579ce92755bbde7670310c526e29287c44c2b251dd8ed6141ab5d102170181a2c828f34e0c5
/-- the labels that a letter meets on its way from a point -/
def lb : L3 → List (Nat × List Lb)
  | .F => [(1, [.v1, .t]), (7, [.v1, .t]), (8, [.h1, .t]), (13, [.h]), (16, [.t1, .v]), (25, [.t1, .v]),
      (29, [.h1, .t]), (33, [.t1, .h]), (48, [.h1]), (54, [.t1, .h])]
  | .B => [(0, [.v1, .t]), (4, [.v1, .t]), (10, [.h]), (14, [.h1, .t]), (16, [.h1, .t]), (24, [.t1, .h]),
      (29, [.t1, .v]), (30, [.t1, .v]), (47, [.t1, .h]), (52, [.h1])]
  | .T => [(2, [.v1, .t]), (6, [.v1, .t]), (8, [.t1, .v]), (14, [.t1, .v]), (21, [.h]), (25, [.h1, .t]),
      (30, [.h1, .t]), (35, [.h1]), (39, [.t1, .h]), (53, [.t1, .h])]

/-- the labels of a string of labels read backwards -/
def binv : List Lb → List Lb → List Lb
  | [], l => l
  | a :: s, l => binv s (a.inv :: l)

theorem mv_lt : ∀ p, p < 60 → ∀ a : L3, nth (mv a) p < 60 := by
  intro p hp a; revert p; cases a <;> decide +kernel
theorem mvi_lt : ∀ p, p < 60 → ∀ a : L3, nth (mvi a) p < 60 := by
  intro p hp a; revert p; cases a <;> decide +kernel
theorem mvi_mv : ∀ p, p < 60 → ∀ a : L3, nth (mvi a) (nth (mv a) p) = p := by
  intro p hp a; revert p; cases a <;> decide +kernel
theorem mv_mvi : ∀ p, p < 60 → ∀ a : L3, nth (mv a) (nth (mvi a) p) = p := by
  intro p hp a; revert p; cases a <;> decide +kernel

/-- a point with a value of its label -/
abbrev Pt (Z : Type) : Type := Fin 60 × Z
theorem pt_ext {Z : Type} : ∀ {x y : Pt Z}, x.1.1 = y.1.1 → x.2 = y.2 → x = y
  | (⟨_, _⟩, _), (⟨_, _⟩, _), rfl, rfl => rfl

section
variable {Z : Type} (t v h : Bj Z)
theorem tm_binv1 : ∀ (s l : List Lb) (z : Z), tm' t v h (binv s l) (tm' t v h s z) = tm' t v h l z
  | [], _, _ => rfl
  | a :: s, l, z => by
    show tm' t v h (binv s (a.inv :: l)) (tm' t v h s (a.f t v h z)) = _
    rw [tm_binv1 s]
    show tm' t v h l (a.inv.f t v h (a.f t v h z)) = _
    have e := Lb.f_inv t v h a.inv z
    have i : a.inv.inv = a := by cases a <;> rfl
    rw [i] at e; rw [e]
theorem inv_inv (a : Lb) : a.inv.inv = a := by cases a <;> rfl
theorem binv_binv : ∀ (s l : List Lb), binv (binv s l) [] = binv l s
  | [], _ => rfl
  | a :: s, l => by
    show binv (binv s (a.inv :: l)) [] = _
    rw [binv_binv s]
    show binv l (a.inv.inv :: s) = _
    rw [inv_inv]
theorem tm_binv2 (s : List Lb) (z : Z) : tm' t v h s (tm' t v h (binv s []) z) = z := by
  have e := tm_binv1 t v h (binv s []) [] z
  rw [binv_binv s []] at e; exact e

/-- a letter on the points with labels: the point moves, the labels on the way act on the value -/
def Lt (a : L3) : Bj (Pt Z) :=
  ⟨fun x => (⟨nth (mv a) x.1.1, mv_lt _ x.1.2 a⟩, tm' t v h (lbl (lb a) x.1.1) x.2),
    fun x => (⟨nth (mvi a) x.1.1, mvi_lt _ x.1.2 a⟩, tm' t v h (binv (lbl (lb a) (nth (mvi a) x.1.1)) []) x.2),
    fun x => by
      obtain ⟨⟨p, hp⟩, z⟩ := x
      refine pt_ext (mvi_mv p hp a) ?_
      show tm' t v h (binv (lbl (lb a) (nth (mvi a) (nth (mv a) p))) []) (tm' t v h (lbl (lb a) p) z) = z
      rw [mvi_mv p hp a]; exact tm_binv1 t v h _ [] z,
    fun x => by
      obtain ⟨⟨p, hp⟩, z⟩ := x
      exact pt_ext (mv_mvi p hp a) (tm_binv2 t v h _ z)⟩
end

/-- a function read at a number, the number read first -/
def atN {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)
/-- a function read at a string of labels, the string read first -/
def atL {α : Type} (l : List Lb) (f : List Lb → α) : α :=
  match l with
  | [] => f []
  | a :: r => f (a :: r)
theorem atN_eq {α : Type} (n : Nat) (f : Nat → α) : atN n f = f n := by cases n <;> rfl
theorem atL_eq {α : Type} (l : List Lb) (f : List Lb → α) : atL l f = f l := by cases l <;> rfl
/-- a string read from a point and a string of labels: the point it reaches and the labels met, the last first -/
def sy : List L3 → Nat → List Lb → Nat × List Lb
  | [], p, s => (p, s)
  | a :: l, p, s => atN (nth (mv a) p) fun q => atL (pushs (lbl (lb a) p) s) fun r => sy l q r
theorem sy_cons (a : L3) (l : List L3) (p : Nat) (s : List Lb) :
    sy (a :: l) p s = sy l (nth (mv a) p) (pushs (lbl (lb a) p) s) := by
  show atN _ _ = _
  rw [atN_eq, atL_eq]

section
variable {Z : Type} (t v h : Bj Z)

/-- the map of a string of letters on the points with labels -/
def rn : List L3 → Pt Z → Pt Z := run (Lt t v h .F) (Lt t v h .B) (Lt t v h .T)
theorem lt_Lt (a : L3) : lt (Lt t v h .F) (Lt t v h .B) (Lt t v h .T) a = Lt t v h a := by cases a <;> rfl
theorem rn_app (s l : List L3) (x : Pt Z) : rn t v h (s ++ l) x = rn t v h l (rn t v h s x) := run_app _ _ _ s l x

theorem sy_rn : ∀ (l : List L3) (p : Nat) (hp : p < 60) (s : List Lb) (z : Z),
    (rn t v h l (⟨p, hp⟩, ap t v h s z)).1.1 = (sy l p s).1 ∧
      (rn t v h l (⟨p, hp⟩, ap t v h s z)).2 = ap t v h (sy l p s).2 z
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | a :: l, p, hp, s, z => by
    have e : rn t v h (a :: l) (⟨p, hp⟩, ap t v h s z) =
        rn t v h l (⟨nth (mv a) p, mv_lt p hp a⟩, ap t v h (pushs (lbl (lb a) p) s) z) := by
      show rn t v h l ((lt _ _ _ a).f _) = _
      rw [lt_Lt, ap_pushs]; rfl
    rw [e, sy_cons]; exact sy_rn l _ _ _ z

/-- two strings with one reading from every point have one map -/
theorem rn_eq {s l : List L3} (e : ∀ p, p < 60 → sy s p [] = sy l p []) (x : Pt Z) :
    rn t v h s x = rn t v h l x := by
  obtain ⟨⟨p, hp⟩, z⟩ := x
  have a := sy_rn t v h s p hp [] z
  have b := sy_rn t v h l p hp [] z
  rw [e p hp] at a
  exact pt_ext (a.1.trans b.1.symm) (a.2.trans b.2.symm)
/-- a string that comes back to the point `p` acts there by its labels alone -/
theorem rn_loop {s : List L3} {p : Nat} (hp : p < 60) (l : List Lb) (e : sy s p [] = (p, l)) (z : Z) :
    rn t v h s (⟨p, hp⟩, z) = (⟨p, hp⟩, ap t v h l z) := by
  have a := sy_rn t v h s p hp [] z
  rw [e] at a; exact pt_ext a.1 a.2

/-- the sixty points with any three one-to-one maps as their labels hold the eleven lines -/
theorem pts_lines : Lines (@btri (Pt Z)) ⟨Lt t v h .F, 1⟩ ⟨Lt t v h .B, 1⟩ ⟨Lt t v h .T, 1⟩ btie :=
  lines_of _ _ _
    (rn_eq t v h (s := [.B, .T, .T, .T, .T]) (l := [.T, .T, .T, .F, .T]) (by decide +kernel))
    (rn_eq t v h (s := [.F, .T, .T, .T, .T]) (l := [.T, .T, .T, .B, .T]) (by decide +kernel))
    (rn_eq t v h (s := [.T, .F, .F, .F, .F]) (l := [.F, .F, .F, .B, .F]) (by decide +kernel))
    (rn_eq t v h (s := [.B, .F, .F, .F, .F]) (l := [.F, .F, .F, .T, .F]) (by decide +kernel))
    (rn_eq t v h (s := [.T, .B, .B, .B, .B]) (l := [.B, .B, .B, .F, .B]) (by decide +kernel))
    (rn_eq t v h (s := [.F, .B, .B, .B, .B]) (l := [.B, .B, .B, .T, .B]) (by decide +kernel))
end

/-! ## Four loops of moves and their readings -/

/-- `n` times a string -/
def rep : Nat → List L3 → List L3
  | 0, _ => []
  | n + 1, l => l ++ rep n l

/-- the string `F³ T³` and its inverse -/
def tu : List L3 := [.F, .F, .F, .T, .T, .T]
def tu1 : List L3 := [.T, .T, .T, .F, .F, .F]
/-- the square of the letter `T`, and the square back, four letters -/
def ho : List L3 := [.T, .T]
def ho1 : List L3 := [.T, .T, .T, .T]
/-- the cube of the letter `T` -/
def cu : List L3 := [.T, .T, .T]
/-- the cube of the letter `F` -/
def cr : List L3 := [.F, .F, .F]

/-- the loop read as `t`, and the loop back -/
def wt : List L3 := rep 3 (ho1 ++ tu1 ++ ho ++ tu)
def wt1 : List L3 := rep 3 (tu1 ++ ho1 ++ tu ++ ho)
/-- the loop read as `v`, and the loop back -/
def wv : List L3 := rep 2 (ho1 ++ tu1 ++ ho ++ tu ++ cu ++ ho1 ++ tu)
def wv1 : List L3 := rep 2 (tu1 ++ ho ++ cu ++ tu1 ++ ho1 ++ tu ++ ho)
/-- the loop read as `h`, and the loop back -/
def wh : List L3 := rep 2 (ho ++ tu1 ++ ho1 ++ tu1)
def wh1 : List L3 := rep 2 (tu ++ ho ++ tu ++ ho1)
/-- a second loop read as `t`, and the loop back -/
def wg : List L3 := rep 2 (ho1 ++ tu ++ ho ++ tu)
def wg1 : List L3 := rep 2 (tu1 ++ ho1 ++ tu1 ++ ho)
/-- the commutator of the loops `wg` and `wh`, and the loop back -/
def ro : List L3 := wg ++ wh ++ wg1 ++ wh1
def ro1 : List L3 := wh ++ wg ++ wh1 ++ wg1

/-- the point where the four loops are read as one label each -/
abbrev o : Nat := 21
/-- the point that the cube of `F` exchanges with `o` -/
abbrev o' : Nat := 10

/-- a loop and the loop back cancel at every point -/
theorem back : ∀ p, p < 60 → sy (wt ++ wt1) p [] = (p, []) ∧ sy (wt1 ++ wt) p [] = (p, []) ∧
    sy (wv ++ wv1) p [] = (p, []) ∧ sy (wv1 ++ wv) p [] = (p, []) ∧
    sy (ro ++ ro1) p [] = (p, []) ∧ sy (ro1 ++ ro) p [] = (p, []) := by decide +kernel
/-- the readings at the point `o` -/
theorem at_o : sy wt o [] = (o, [.t]) ∧ sy wt1 o [] = (o, [.t1]) ∧ sy wv o [] = (o, [.v]) ∧
    sy wv1 o [] = (o, [.v1]) ∧ sy ro o [] = (o, [.h1, .t1, .h, .t]) ∧
    sy ro1 o [] = (o, [.t1, .h1, .t, .h]) ∧ sy wh o [] = (o, [.h]) ∧ sy wh1 o [] = (o, [.h1]) ∧
    sy wg o [] = (o, [.t]) ∧ sy wg1 o [] = (o, [.t1]) := by decide +kernel
/-- at every other point the commutator is read as nothing, or the loops of `t` and `v` are -/
theorem off_o : ∀ p, p < 60 → p = o ∨ (sy ro p [] = (p, []) ∧ sy ro1 p [] = (p, [])) ∨
    (sy wt p [] = (p, []) ∧ sy wt1 p [] = (p, []) ∧ sy wv p [] = (p, []) ∧ sy wv1 p [] = (p, []) ∧
      (sy ro p []).1 = p) := by decide +kernel
/-- the four loops, and the loops back, come back at every point -/
theorem closed : ∀ p, p < 60 → (sy wt p []).1 = p ∧ (sy wt1 p []).1 = p ∧ (sy wv p []).1 = p ∧
    (sy wv1 p []).1 = p ∧ (sy wh p []).1 = p ∧ (sy wh1 p []).1 = p ∧ (sy wg p []).1 = p ∧
    (sy wg1 p []).1 = p := by decide +kernel
/-- the cube of `F` comes back at the second time, and it exchanges `o` and `o'` with no label -/
theorem cross : ∀ p, p < 60 → sy (cr ++ cr) p [] = (p, []) ∧ (p = o → sy cr p [] = (o', [])) ∧
    (p = o' → sy cr p [] = (o, [])) := by decide +kernel

/-! ## The labels: a shift, a shift on a half line, and any sequence of one-to-one maps -/

/-- the next integer -/
def up : Int → Int
  | .ofNat n => .ofNat (n + 1)
  | .negSucc 0 => .ofNat 0
  | .negSucc (n + 1) => .negSucc n
/-- the integer before -/
def dn : Int → Int
  | .ofNat 0 => .negSucc 0
  | .ofNat (n + 1) => .ofNat n
  | .negSucc n => .negSucc (n + 1)
theorem dn_up : ∀ n : Int, dn (up n) = n
  | .ofNat _ => rfl
  | .negSucc 0 => rfl
  | .negSucc (_ + 1) => rfl
theorem up_dn : ∀ n : Int, up (dn n) = n
  | .ofNat 0 => rfl
  | .ofNat (_ + 1) => rfl
  | .negSucc _ => rfl
/-- the shift of the second integer where the first is positive, and back -/
def hu : Int → Int → Int
  | .ofNat (_ + 1), e => up e
  | .ofNat 0, e => e
  | .negSucc _, e => e
def hd : Int → Int → Int
  | .ofNat (_ + 1), e => dn e
  | .ofNat 0, e => e
  | .negSucc _, e => e
theorem hd_hu : ∀ n e : Int, hd n (hu n e) = e
  | .ofNat (_ + 1), e => dn_up e
  | .ofNat 0, _ => rfl
  | .negSucc _, _ => rfl
theorem hu_hd : ∀ n e : Int, hu n (hd n e) = e
  | .ofNat (_ + 1), e => up_dn e
  | .ofNat 0, _ => rfl
  | .negSucc _, _ => rfl
/-- the shift of the second integer where the first is 0 -/
def h0 : Int → Int → Int
  | .ofNat 0, e => up e
  | .ofNat (_ + 1), e => e
  | .negSucc _, e => e
/-- the commutator of the two shifts is the shift at 0 alone -/
theorem hu_h0 : ∀ n e : Int, hd n (hu (up n) e) = h0 n e
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), e => dn_up e
  | .negSucc 0, _ => rfl
  | .negSucc (_ + 1), _ => rfl

section
variable {Y : Type}
/-- a one-to-one map `n` times -/
def itb (b : Bj Y) : Nat → Bj Y
  | 0 => Bj.one
  | n + 1 => (itb b n).comp b
/-- a one-to-one map to an integer power -/
def pw (b : Bj Y) : Int → Bj Y
  | .ofNat n => itb b n
  | .negSucc n => itb b.inv (n + 1)
theorem pw_up (b : Bj Y) : ∀ (e : Int) (y : Y), (pw b (up e)).f y = b.f ((pw b e).f y)
  | .ofNat _, _ => rfl
  | .negSucc 0, y => (b.fg y).symm
  | .negSucc (_ + 1), _ => (b.fg _).symm

/-- the values of the labels: two integers and a point of `Y` -/
abbrev Vl (Y : Type) : Type := Int × Int × Y
/-- the shift of the first integer -/
def bt : Bj (Vl Y) := ⟨fun z => (up z.1, z.2), fun z => (dn z.1, z.2),
  fun z => by show (dn (up z.1), z.2) = z; rw [dn_up], fun z => by show (up (dn z.1), z.2) = z; rw [up_dn]⟩
/-- the shift of the second integer where the first is positive -/
def bh : Bj (Vl Y) := ⟨fun z => (z.1, hu z.1 z.2.1, z.2.2), fun z => (z.1, hd z.1 z.2.1, z.2.2),
  fun z => by show (z.1, hd z.1 (hu z.1 z.2.1), z.2.2) = z; rw [hd_hu],
  fun z => by show (z.1, hu z.1 (hd z.1 z.2.1), z.2.2) = z; rw [hu_hd]⟩
/-- a sequence of one-to-one maps read at the first integer, to the power of the second -/
def bv (G : Int → Bj Y) : Bj (Vl Y) :=
  ⟨fun z => (z.1, z.2.1, (pw (G z.1) z.2.1).f z.2.2), fun z => (z.1, z.2.1, (pw (G z.1) z.2.1).g z.2.2),
    fun z => by show (z.1, z.2.1, (pw (G z.1) z.2.1).g ((pw (G z.1) z.2.1).f z.2.2)) = z; rw [Bj.gf],
    fun z => by show (z.1, z.2.1, (pw (G z.1) z.2.1).f ((pw (G z.1) z.2.1).g z.2.2)) = z; rw [Bj.fg]⟩
end

/-! ## The words -/

/-- the string `w` between `i` loops of `wt` and `i` loops back, with `k` pairs of loops that cancel behind it -/
def dw (w : List L3) (i k : Nat) : List L3 := rep i wt ++ (w ++ (rep i wt1 ++ rep k (wt ++ wt1)))
/-- the word of place `i` in the sequence of words of one length for the places `0, ..., N`, and its inverse -/
def aw (N i : Nat) : List L3 := dw wv1 i (N - i) ++ (ro ++ dw wv i (N - i))
def aw1 (N i : Nat) : List L3 := dw wv1 i (N - i) ++ (ro1 ++ dw wv i (N - i))

section
variable {Y : Type} (G : Int → Bj Y)
/-- the map of a string of letters on the points with labels -/
def R (s : List L3) (x : Pt (Vl Y)) : Pt (Vl Y) := rn bt (bv G) bh s x
theorem R_app (s l : List L3) (x : Pt (Vl Y)) : R G (s ++ l) x = R G l (R G s x) := rn_app _ _ _ s l x
/-- two strings that cancel at every point have inverse maps -/
theorem R_back {s l : List L3} (e : ∀ p, p < 60 → sy (s ++ l) p [] = (p, [])) (x : Pt (Vl Y)) :
    R G l (R G s x) = x := by
  rw [← R_app]; exact rn_eq _ _ _ (l := []) e x
theorem R_t1t (x : Pt (Vl Y)) : R G wt1 (R G wt x) = x := R_back G (fun p h => (back p h).1) x
theorem R_v1v (x : Pt (Vl Y)) : R G wv1 (R G wv x) = x := R_back G (fun p h => (back p h).2.2.1) x
theorem R_vv1 (x : Pt (Vl Y)) : R G wv (R G wv1 x) = x := R_back G (fun p h => (back p h).2.2.2.1) x
theorem R_r1r (x : Pt (Vl Y)) : R G ro1 (R G ro x) = x := R_back G (fun p h => (back p h).2.2.2.2.1) x
theorem R_rr1 (x : Pt (Vl Y)) : R G ro (R G ro1 x) = x := R_back G (fun p h => (back p h).2.2.2.2.2) x

theorem R_rep_comm (l : List L3) : ∀ (n : Nat) (x : Pt (Vl Y)), R G (rep n l) (R G l x) = R G l (R G (rep n l) x)
  | 0, _ => rfl
  | n + 1, x => by
    show R G (l ++ rep n l) (R G l x) = R G l (R G (l ++ rep n l) x)
    rw [R_app, R_app, R_rep_comm l n (R G l x), R_rep_comm l n x]
theorem R_rep_back {s l : List L3} (e : ∀ x, R G l (R G s x) = x) : ∀ (n : Nat) (x : Pt (Vl Y)),
    R G (rep n l) (R G (rep n s) x) = x
  | 0, _ => rfl
  | n + 1, x => by
    show R G (l ++ rep n l) (R G (s ++ rep n s) x) = x
    rw [R_app, R_app, R_rep_comm G s n x, e, R_rep_back e n x]
theorem R_pad : ∀ (k : Nat) (x : Pt (Vl Y)), R G (rep k (wt ++ wt1)) x = x
  | 0, _ => rfl
  | k + 1, x => by
    show R G ((wt ++ wt1) ++ rep k (wt ++ wt1)) x = x
    rw [R_app, R_app, R_t1t, R_pad k x]
theorem R_dw (w : List L3) (i k : Nat) (x : Pt (Vl Y)) :
    R G (dw w i k) x = R G (rep i wt1) (R G w (R G (rep i wt) x)) := by
  show R G (rep i wt ++ (w ++ (rep i wt1 ++ rep k (wt ++ wt1)))) x = _
  rw [R_app, R_app, R_app, R_pad]
theorem R_tt1 (x : Pt (Vl Y)) : R G wt (R G wt1 x) = x := R_back G (fun p h => (back p h).2.1) x
theorem R_dw_back (i k : Nat) (x : Pt (Vl Y)) : R G (dw wv i k) (R G (dw wv1 i k) x) = x := by
  rw [R_dw, R_dw, R_rep_back G (R_tt1 G), R_vv1, R_rep_back G (R_t1t G)]
/-- the word of place `i` and its inverse cancel -/
theorem R_aw_back (N i : Nat) (x : Pt (Vl Y)) : R G (aw1 N i) (R G (aw N i) x) = x := by
  show R G (dw wv1 i (N - i) ++ (ro1 ++ dw wv i (N - i))) (R G (dw wv1 i (N - i) ++ (ro ++ dw wv i (N - i))) x) = x
  rw [R_app, R_app, R_app, R_app]
  have e : ∀ z, R G (dw wv1 i (N - i)) (R G (dw wv i (N - i)) z) = z := fun z => by
    rw [R_dw, R_dw, R_rep_back G (R_tt1 G), R_v1v, R_rep_back G (R_t1t G)]
  rw [e, R_r1r, R_dw_back]

/-! ### At the point `o` -/

/-- `i` steps up -/
def ups : Nat → Int → Int
  | 0, n => n
  | i + 1, n => ups i (up n)
theorem ups_up : ∀ (i : Nat) (n : Int), ups i (up n) = up (ups i n)
  | 0, _ => rfl
  | i + 1, n => ups_up i (up n)
theorem ups_nat : ∀ i j : Nat, ups i (.ofNat j) = .ofNat (j + i)
  | 0, _ => rfl
  | i + 1, j => by
    show ups i (.ofNat (j + 1)) = _
    rw [ups_nat i (j + 1), Nat.add_assoc, Nat.add_comm 1]

/-- the point `o` -/
def oo : Fin 60 := ⟨o, by decide⟩
theorem R_loop {s : List L3} {l : List Lb} (e : sy s o [] = (o, l)) (z : Vl Y) :
    R G s (oo, z) = (oo, ap bt (bv G) bh l z) := rn_loop _ _ _ _ l e z
theorem R_rep_t : ∀ (i : Nat) (n e : Int) (y : Y), R G (rep i wt) (oo, (n, e, y)) = (oo, (ups i n, e, y))
  | 0, _, _, _ => rfl
  | i + 1, n, e, y => by
    show R G (wt ++ rep i wt) (oo, (n, e, y)) = _
    rw [R_app, R_loop G at_o.1]; exact R_rep_t i (up n) e y
theorem R_rep_t1 : ∀ (i : Nat) (n e : Int) (y : Y), R G (rep i wt1) (oo, (ups i n, e, y)) = (oo, (n, e, y))
  | 0, _, _, _ => rfl
  | i + 1, n, e, y => by
    show R G (wt1 ++ rep i wt1) (oo, (ups i (up n), e, y)) = _
    rw [R_app, R_loop G at_o.2.1, ups_up]
    show R G (rep i wt1) (oo, (dn (up (ups i n)), e, y)) = _
    rw [dn_up]; exact R_rep_t1 i n e y
theorem R_dw_v (i k : Nat) (n e : Int) (y : Y) :
    R G (dw wv i k) (oo, (n, e, y)) = (oo, (n, e, (pw (G (ups i n)) e).f y)) := by
  rw [R_dw, R_rep_t, R_loop G at_o.2.2.1]; exact R_rep_t1 G i n e _
theorem R_dw_v1 (i k : Nat) (n e : Int) (y : Y) :
    R G (dw wv1 i k) (oo, (n, e, y)) = (oo, (n, e, (pw (G (ups i n)) e).g y)) := by
  rw [R_dw, R_rep_t, R_loop G at_o.2.2.2.1]; exact R_rep_t1 G i n e _
theorem R_ro (n e : Int) (y : Y) : R G ro (oo, (n, e, y)) = (oo, (n, h0 n e, y)) := by
  rw [R_loop G at_o.2.2.2.2.1]
  show (oo, (dn (up n), hd (dn (up n)) (hu (up n) e), y)) = _
  rw [dn_up, hu_h0]
/-- at `o` and at 0 the word of place `i` acts on `Y` by the map of place `i` -/
theorem R_aw_o (N i : Nat) (e : Int) (y : Y) :
    R G (aw N i) (oo, (.ofNat 0, e, y)) = (oo, (.ofNat 0, up e, (G (.ofNat i)).f y)) := by
  show R G (dw wv1 i (N - i) ++ (ro ++ dw wv i (N - i))) _ = _
  rw [R_app, R_app, R_dw_v1, R_ro, R_dw_v, ups_nat, Nat.zero_add]
  show (oo, (Int.ofNat 0, up e, (pw (G (.ofNat i)) (up e)).f ((pw (G (.ofNat i)) e).g y))) = _
  rw [pw_up, Bj.fg]

/-! ### At the other points -/

/-- a point is not `o` at 0 -/
def Off (x : Pt (Vl Y)) : Prop := x.1.1 = o → x.2.1 = .ofNat 0 → False
theorem R_at {s : List L3} (e : ∀ p, p < 60 → (sy s p []).1 = p) (x : Pt (Vl Y)) : (R G s x).1 = x.1 := by
  obtain ⟨⟨p, hp⟩, z⟩ := x
  have a := (sy_rn bt (bv G) bh s p hp [] z).1
  rw [e p hp] at a
  exact Fin.eq_of_val_eq a
theorem R_rep_at {s : List L3} (e : ∀ x, (R G s x).1 = x.1) : ∀ (n : Nat) (x : Pt (Vl Y)), (R G (rep n s) x).1 = x.1
  | 0, _ => rfl
  | n + 1, x => by
    show (R G (s ++ rep n s) x).1 = _
    rw [R_app, R_rep_at e n, e]
theorem R_dw_at {w : List L3} (e : ∀ x, (R G w x).1 = x.1) (i k : Nat) (x : Pt (Vl Y)) :
    (R G (dw w i k) x).1 = x.1 := by
  rw [R_dw, R_rep_at G (R_at G fun p h => (closed p h).2.1), e, R_rep_at G (R_at G fun p h => (closed p h).1)]
theorem R_id {s : List L3} {p : Nat} (hp : p < 60) (e : sy s p [] = (p, [])) (x : Pt (Vl Y)) (h : x.1.1 = p) :
    R G s x = x := by
  obtain ⟨⟨q, hq⟩, z⟩ := x
  cases h; exact rn_loop _ _ _ hp [] e z
theorem R_rep_id {s : List L3} {x : Pt (Vl Y)} (e : R G s x = x) : ∀ n : Nat, R G (rep n s) x = x
  | 0 => rfl
  | n + 1 => by
    show R G (s ++ rep n s) x = x
    rw [R_app, e, R_rep_id e n]
/-- away from `o` at 0 every word of the sequence acts as the commutator `ro`, whatever its place, and stays away -/
theorem R_aw_off (N i : Nat) (x : Pt (Vl Y)) (hx : Off x) : R G (aw N i) x = R G ro x ∧ Off (R G ro x) := by
  have e0 : R G (aw N i) x = R G (dw wv i (N - i)) (R G ro (R G (dw wv1 i (N - i)) x)) := by
    show R G (dw wv1 i (N - i) ++ (ro ++ dw wv i (N - i))) _ = _
    rw [R_app, R_app]
  rw [e0]
  by_cases hp : x.1.1 = o
  · obtain ⟨⟨p, h60⟩, n, e, y⟩ := x
    have hp' : p = o := hp
    subst hp'
    have hn : ∀ e, h0 n e = e := by
      intro e
      cases n with
      | ofNat k => cases k with
        | zero => exact (hx rfl rfl).elim
        | succ k => rfl
      | negSucc k => rfl
    have r : ∀ (e : Int) (y : Y), R G ro (oo, (n, e, y)) = (oo, (n, e, y)) := fun e y => by rw [R_ro, hn]
    have r1 : R G ro (⟨o, h60⟩, (n, e, y)) = (⟨o, h60⟩, (n, e, y)) := r e y
    have d : R G (dw wv1 i (N - i)) (⟨o, h60⟩, (n, e, y)) = (oo, (n, e, (pw (G (ups i n)) e).g y)) :=
      R_dw_v1 G i (N - i) n e y
    rw [r1]
    refine ⟨?_, hx⟩
    rw [d, r, ← d, R_dw_back]
  · have keep : (R G ro x).1 = x.1 := by
      obtain ⟨⟨p, h60⟩, z⟩ := x
      have a := (sy_rn bt (bv G) bh ro p h60 [] z).1
      refine Fin.eq_of_val_eq (a.trans ?_)
      rcases off_o p h60 with h | h | h
      · exact (hp h).elim
      · exact congrArg Prod.fst h.1
      · exact h.2.2.2.2
    refine ⟨?_, fun h _ => hp ((congrArg Fin.val keep).symm.trans h)⟩
    rcases off_o x.1.1 x.1.2 with h | h | h
    · exact (hp h).elim
    · have k : (R G (dw wv1 i (N - i)) x).1 = x.1 := R_dw_at G (R_at G fun p h => (closed p h).2.2.2.1) i _ x
      rw [R_id G x.1.2 h.1 _ (congrArg Fin.val k), R_dw_back, R_id G x.1.2 h.1 x rfl]
    · have a : ∀ z : Pt (Vl Y), z.1.1 = x.1.1 → R G (dw wv1 i (N - i)) z = z := fun z hz => by
        have e1 := R_rep_id G (R_id G x.1.2 h.1 z hz) i
        have e2 := R_rep_id G (R_id G x.1.2 h.2.1 z hz) i
        rw [R_dw, e1, R_id G x.1.2 h.2.2.2.1 z hz, e2]
      have b : ∀ z : Pt (Vl Y), z.1.1 = x.1.1 → R G (dw wv i (N - i)) z = z := fun z hz => by
        have e1 := R_rep_id G (R_id G x.1.2 h.1 z hz) i
        have e2 := R_rep_id G (R_id G x.1.2 h.2.1 z hz) i
        rw [R_dw, e1, R_id G x.1.2 h.2.2.1 z hz, e2]
      rw [a x rfl, b _ (congrArg Fin.val keep)]
end

/-! ## One length for every place -/

theorem len_app (s : List L3) : ∀ l : List L3, (l ++ s).length = s.length + l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_app s l)
/-- one loop more on each side and one pair less behind keep the length -/
theorem dw_step (w : List L3) (i k : Nat) : (dw w (i + 1) k).length = (dw w i (k + 1)).length := by
  have e : ∀ i k, (dw w i k).length =
      (((rep k (wt ++ wt1)).length + (rep i wt1).length) + w.length) + (rep i wt).length := fun i k => by
    show (rep i wt ++ (w ++ (rep i wt1 ++ rep k (wt ++ wt1)))).length = _
    rw [len_app, len_app, len_app]
  rw [e, e]
  show ((_ + (wt1 ++ rep i wt1).length) + _) + (wt ++ rep i wt).length =
    ((((wt ++ wt1) ++ rep k (wt ++ wt1)).length + _) + _) + _
  rw [len_app, len_app _ wt, len_app _ (wt ++ wt1)]
  show ((_ + (_ + 54)) + _) + (_ + 54) = (((_ + (54 + 54)) + _) + _) + _
  generalize (rep k (wt ++ wt1)).length = c
  generalize (rep i wt1).length = a
  generalize (rep i wt).length = b
  generalize w.length = d
  rw [← Nat.add_assoc c a 54, Nat.add_right_comm (c + a) 54 d, ← Nat.add_assoc _ b 54,
    Nat.add_right_comm _ 54 b, Nat.add_assoc _ 54 54, Nat.add_right_comm c (54 + 54) a,
    Nat.add_right_comm (c + a) (54 + 54) d, Nat.add_right_comm (c + a + d) (54 + 54) b]
theorem dw_len (w : List L3) : ∀ i k : Nat, (dw w i k).length = (dw w 0 (i + k)).length
  | 0, k => by rw [Nat.zero_add]
  | i + 1, k => by rw [dw_step, dw_len w i (k + 1), Nat.add_assoc, Nat.add_comm 1 k]
theorem add_sub : ∀ {i N : Nat}, i < N + 1 → i + (N - i) = N
  | 0, N, _ => by rw [Nat.zero_add]; rfl
  | i + 1, 0, h => (Nat.not_lt_zero i (Nat.lt_of_succ_lt_succ h)).elim
  | i + 1, N + 1, h => by
    rw [Nat.succ_sub_succ, Nat.add_right_comm, add_sub (Nat.lt_of_succ_lt_succ h)]
/-- the words of the places `0, ..., N` have one length -/
theorem aw_len (N : Nat) (i : Fin (N + 1)) : (aw N i.1).length = (aw N 0).length := by
  show (dw wv1 i.1 (N - i.1) ++ (ro ++ dw wv i.1 (N - i.1))).length =
    (dw wv1 0 (N - 0) ++ (ro ++ dw wv 0 (N - 0))).length
  rw [len_app, len_app, len_app, len_app, dw_len wv1 i.1, dw_len wv i.1, add_sub i.2]; rfl
theorem aw1_len (N : Nat) (i : Fin (N + 1)) : (aw1 N i.1).length = (aw1 N 0).length := by
  show (dw wv1 i.1 (N - i.1) ++ (ro1 ++ dw wv i.1 (N - i.1))).length =
    (dw wv1 0 (N - 0) ++ (ro1 ++ dw wv 0 (N - 0))).length
  rw [len_app, len_app, len_app, len_app, dw_len wv1 i.1, dw_len wv i.1, add_sub i.2]; rfl

/-! ## Cubes: the word of a place as a cube between a string and its inverse -/

/-- the string `aw`, `ro1`, whose map moves `Y` at `o` alone, and its inverse -/
def kw (N i : Nat) : List L3 := aw N i ++ ro1
def kw1 (N i : Nat) : List L3 := ro ++ aw1 N i
/-- the letter `F` three times between the string and its inverse: the word of place `i` -/
def cw (N i : Nat) : List L3 := kw N i ++ (cr ++ kw1 N i)
theorem cw_len (N : Nat) (i : Fin (N + 1)) : (cw N i.1).length = (cw N 0).length := by
  show ((aw N i.1 ++ ro1) ++ (cr ++ (ro ++ aw1 N i.1))).length = ((aw N 0 ++ ro1) ++ (cr ++ (ro ++ aw1 N 0))).length
  rw [len_app, len_app _ cr, len_app _ ro, len_app _ (aw N i.1), aw_len, aw1_len, len_app _ (aw N 0 ++ ro1),
    len_app _ cr, len_app _ ro, len_app _ (aw N 0)]

/-- the point `o'` -/
def oo' : Fin 60 := ⟨o', by decide⟩

section
variable {Y : Type} (G : Int → Bj Y)
theorem R_kw_back (N i : Nat) (x : Pt (Vl Y)) : R G (kw1 N i) (R G (kw N i) x) = x := by
  show R G (ro ++ aw1 N i) (R G (aw N i ++ ro1) x) = x
  rw [R_app, R_app, R_rr1, R_aw_back]
theorem R_kw_o (N i : Nat) (e : Int) (y : Y) :
    R G (kw N i) (oo, (.ofNat 0, e, y)) = (oo, (.ofNat 0, e, (G (.ofNat i)).f y)) := by
  show R G (aw N i ++ ro1) _ = _
  rw [R_app, R_aw_o]
  have r := R_ro G (.ofNat 0) e ((G (.ofNat i)).f y)
  have r2 := R_r1r G (oo, (.ofNat 0, e, (G (.ofNat i)).f y))
  rw [r] at r2; exact r2
theorem R_kw_off (N i : Nat) (x : Pt (Vl Y)) (h : Off x) : R G (kw N i) x = x := by
  show R G (aw N i ++ ro1) _ = _
  rw [R_app, (R_aw_off G N i x h).1, R_r1r]
theorem R_kw1_o (N i : Nat) (e : Int) (y : Y) :
    R G (kw1 N i) (oo, (.ofNat 0, e, y)) = (oo, (.ofNat 0, e, (G (.ofNat i)).g y)) := by
  have a := R_kw_back G N i (oo, (.ofNat 0, e, (G (.ofNat i)).g y))
  rw [R_kw_o, Bj.fg] at a; exact a
theorem R_kw1_off (N i : Nat) (x : Pt (Vl Y)) (h : Off x) : R G (kw1 N i) x = x := by
  have a := R_kw_back G N i x
  rw [R_kw_off G N i x h] at a; exact a
theorem R_cr_o (z : Vl Y) : R G cr (oo, z) = (oo', z) := by
  have a := sy_rn bt (bv G) bh cr o (by decide) [] z
  rw [(cross o (by decide)).2.1 rfl] at a; exact pt_ext a.1 a.2
theorem R_cr_o' (z : Vl Y) : R G cr (oo', z) = (oo, z) := by
  have a := sy_rn bt (bv G) bh cr o' (by decide) [] z
  rw [(cross o' (by decide)).2.2 rfl] at a; exact pt_ext a.1 a.2
theorem R_cr_back (x : Pt (Vl Y)) : R G cr (R G cr x) = x := R_back G (fun p h => (cross p h).1) x
theorem off_o' (z : Vl Y) : Off (oo', z) := fun h _ => absurd (show o' = o from h) (by decide)

theorem R_cw (N i : Nat) (x : Pt (Vl Y)) : R G (cw N i) x = R G (kw1 N i) (R G cr (R G (kw N i) x)) := by
  show R G (kw N i ++ (cr ++ kw1 N i)) x = _
  rw [R_app, R_app]
/-- at the two points at 0 the word of place `i` exchanges the points and acts on `Y` by the map of place `i` -/
theorem R_cw_o (N i : Nat) (e : Int) (y : Y) :
    R G (cw N i) (oo, (.ofNat 0, e, y)) = (oo', (.ofNat 0, e, (G (.ofNat i)).f y)) := by
  rw [R_cw, R_kw_o, R_cr_o, R_kw1_off G N i _ (off_o' _)]
theorem R_cw_o' (N i : Nat) (e : Int) (y : Y) :
    R G (cw N i) (oo', (.ofNat 0, e, y)) = (oo, (.ofNat 0, e, (G (.ofNat i)).g y)) := by
  rw [R_cw, R_kw_off G N i _ (off_o' _), R_cr_o', R_kw1_o]
/-- a point is neither `o` at 0 nor `o'` at 0 -/
def Off2 (x : Pt (Vl Y)) : Prop := (x.1 = oo → x.2.1 = .ofNat 0 → False) ∧ (x.1 = oo' → x.2.1 = .ofNat 0 → False)
theorem off2_off {x : Pt (Vl Y)} (h : Off2 x) : Off x := fun a b => h.1 (Fin.eq_of_val_eq a) b
theorem off2_cr {x : Pt (Vl Y)} (h : Off2 x) : Off2 (R G cr x) := by
  have b := R_cr_back G x
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have e : R G cr x = (oo, (R G cr x).2) := Prod.ext h1 rfl
    rw [e, R_cr_o] at b
    exact h.2 (congrArg Prod.fst b).symm ((congrArg (fun x => x.2.1) b).symm.trans h2)
  · have e : R G cr x = (oo', (R G cr x).2) := Prod.ext h1 rfl
    rw [e, R_cr_o'] at b
    exact h.1 (congrArg Prod.fst b).symm ((congrArg (fun x => x.2.1) b).symm.trans h2)
/-- at every other point every word of the sequence acts as the cube of `F` -/
theorem R_cw_off (N i : Nat) (x : Pt (Vl Y)) (h : Off2 x) : R G (cw N i) x = R G cr x := by
  rw [R_cw, R_kw_off G N i _ (off2_off h), R_kw1_off G N i _ (off2_off (off2_cr G h))]
end

/-! ## Strings of places -/

/-- a string of places written in the words of a sequence -/
def cat {N : Nat} (A : Nat → List L3) : List (Fin (N + 1)) → List L3
  | [] => []
  | i :: u => A i.1 ++ cat A u
/-- a string of places read in a sequence of one-to-one maps, the first applied first -/
def act {N : Nat} {Y : Type} (g : Fin (N + 1) → Bj Y) : List (Fin (N + 1)) → Y → Y
  | [], y => y
  | i :: u, y => act g u ((g i).f y)
theorem cat_len {N : Nat} {A : Nat → List L3} (h : ∀ i : Fin (N + 1), (A i.1).length = (A 0).length) :
    ∀ u v : List (Fin (N + 1)), u.length = v.length → (cat A u).length = (cat A v).length
  | [], [], _ => rfl
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e
  | i :: u, j :: v, e => by
    show (A i.1 ++ cat A u).length = (A j.1 ++ cat A v).length
    rw [len_app, len_app, h i, h j, cat_len h u v (Nat.succ.inj e)]
/-- a finite sequence of one-to-one maps read at the integers, the identity at the others -/
def seq {N : Nat} {Y : Type} (g : Fin (N + 1) → Bj Y) : Int → Bj Y
  | .ofNat n => if h : n < N + 1 then g ⟨n, h⟩ else Bj.one
  | .negSucc _ => Bj.one
theorem seq_at {N : Nat} {Y : Type} (g : Fin (N + 1) → Bj Y) (i : Fin (N + 1)) : seq g (.ofNat i.1) = g i :=
  dite_eq_left i.2

section
variable {N : Nat} {Y : Type} (g : Fin (N + 1) → Bj Y)
theorem cat_aw_o : ∀ (u : List (Fin (N + 1))) (e : Int) (y : Y),
    R (seq g) (cat (aw N) u) (oo, (.ofNat 0, e, y)) = (oo, (.ofNat 0, ups u.length e, act g u y))
  | [], _, _ => rfl
  | i :: u, e, y => by
    show R (seq g) (aw N i.1 ++ cat (aw N) u) _ = _
    rw [R_app, R_aw_o, seq_at]; exact cat_aw_o u _ _
theorem cat_aw_off : ∀ (u v : List (Fin (N + 1))) (x : Pt (Vl Y)), Off x → u.length = v.length →
    R (seq g) (cat (aw N) u) x = R (seq g) (cat (aw N) v) x
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => Nat.noConfusion e
  | _ :: _, [], _, _, e => Nat.noConfusion e
  | i :: u, j :: v, x, h, e => by
    show R (seq g) (aw N i.1 ++ cat (aw N) u) x = R (seq g) (aw N j.1 ++ cat (aw N) v) x
    rw [R_app, R_app, (R_aw_off (seq g) N i.1 x h).1, (R_aw_off (seq g) N j.1 x h).1]
    exact cat_aw_off u v _ (R_aw_off (seq g) N i.1 x h).2 (Nat.succ.inj e)
/-- two strings with one number of places and one map on `Y` have one map on the points with labels -/
theorem cat_aw_eq (u v : List (Fin (N + 1))) (l : u.length = v.length) (h : ∀ y, act g u y = act g v y)
    (x : Pt (Vl Y)) : R (seq g) (cat (aw N) u) x = R (seq g) (cat (aw N) v) x := by
  by_cases a : x.1 = oo
  · obtain ⟨p, n, e, y⟩ := x
    have a' : p = oo := a
    subst a'
    by_cases b : n = .ofNat 0
    · subst b; rw [cat_aw_o, cat_aw_o, l, h]
    · exact cat_aw_off g u v _ (fun _ c => b c) l
  · exact cat_aw_off g u v x (fun c _ => a (Fin.eq_of_val_eq c)) l

/-- the two points in turn -/
def oth (b : Bool) : Fin 60 := if b then oo' else oo
/-- the point reached after a number of steps -/
def flip : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => flip n (!b)
theorem cat_cw_o (inv : ∀ i y, (g i).f ((g i).f y) = y) : ∀ (u : List (Fin (N + 1))) (b : Bool) (e : Int) (y : Y),
    R (seq g) (cat (cw N) u) (oth b, (.ofNat 0, e, y)) = (oth (flip u.length b), (.ofNat 0, e, act g u y))
  | [], _, _, _ => rfl
  | i :: u, b, e, y => by
    show R (seq g) (cw N i.1 ++ cat (cw N) u) _ = _
    have gf : (g i).g y = (g i).f y := by
      have a := (g i).gf ((g i).f y)
      rw [inv] at a; exact a
    have s : R (seq g) (cw N i.1) (oth b, (.ofNat 0, e, y)) = (oth (!b), (.ofNat 0, e, (g i).f y)) := by
      cases b with
      | false => exact (R_cw_o (seq g) N i.1 e y).trans (by rw [seq_at]; rfl)
      | true => exact (R_cw_o' (seq g) N i.1 e y).trans (by rw [seq_at, gf]; rfl)
    rw [R_app, s]; exact cat_cw_o inv u _ _ _
theorem cat_cw_off : ∀ (u v : List (Fin (N + 1))) (x : Pt (Vl Y)), Off2 x → u.length = v.length →
    R (seq g) (cat (cw N) u) x = R (seq g) (cat (cw N) v) x
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => Nat.noConfusion e
  | _ :: _, [], _, _, e => Nat.noConfusion e
  | i :: u, j :: v, x, h, e => by
    show R (seq g) (cw N i.1 ++ cat (cw N) u) x = R (seq g) (cw N j.1 ++ cat (cw N) v) x
    rw [R_app, R_app, R_cw_off (seq g) N i.1 x h, R_cw_off (seq g) N j.1 x h]
    exact cat_cw_off u v _ (off2_cr (seq g) h) (Nat.succ.inj e)
/-- the same for the cubes, where each map is its own inverse -/
theorem cat_cw_eq (inv : ∀ i y, (g i).f ((g i).f y) = y) (u v : List (Fin (N + 1))) (l : u.length = v.length)
    (h : ∀ y, act g u y = act g v y) (x : Pt (Vl Y)) :
    R (seq g) (cat (cw N) u) x = R (seq g) (cat (cw N) v) x := by
  obtain ⟨p, n, e, y⟩ := x
  by_cases b : n = .ofNat 0
  · subst b
    by_cases a : p = oo
    · subst a
      show R (seq g) (cat (cw N) u) (oth false, _) = R (seq g) (cat (cw N) v) (oth false, _)
      rw [cat_cw_o g inv, cat_cw_o g inv, l, h]
    · by_cases c : p = oo'
      · subst c
        show R (seq g) (cat (cw N) u) (oth true, _) = R (seq g) (cat (cw N) v) (oth true, _)
        rw [cat_cw_o g inv, cat_cw_o g inv, l, h]
      · exact cat_cw_off g u v _ ⟨fun d _ => a d, fun d _ => c d⟩ l
  · exact cat_cw_off g u v _ ⟨fun _ d => b d, fun _ d => b d⟩ l
end

/-! ## The theorems -/

/-- the ties of a family of relations between strings of places: each relation `u ~ v` as the tie of the two strings,
written in the words `A`, in front of a word variable -/
def Fam {N : Nat} (A : Nat → List L3) (P : List (Fin (N + 1)) → List (Fin (N + 1)) → Prop) (s t : Tm) : Prop :=
  ∃ u v, P u v ∧ s = fr (lw (cat A u)) (.v 0) ∧ t = fr (lw (cat A v)) (.v 0)

section
variable {N : Nat} {Y : Type}
theorem fam_holds (G : Int → Bj Y) {A : Nat → List L3} {P : List (Fin (N + 1)) → List (Fin (N + 1)) → Prop}
    (n : Holds (@btri (Pt (Vl Y))) ⟨Lt bt (bv G) bh .F, 1⟩ ⟨Lt bt (bv G) bh .B, 1⟩ ⟨Lt bt (bv G) bh .T, 1⟩ btie
      (Fam A P) → False)
    (h : ∀ u v, P u v → (cat A u).length = (cat A v).length ∧ ∀ x, R G (cat A u) x = R G (cat A v) x) : False :=
  n fun s t e r => by
    obtain ⟨u, v, p, hs, ht⟩ := e
    subst hs; subst ht
    exact fr_tie _ _ _ r _ _ _ (h u v p).1 (h u v p).2

/-- **A metatheorem.** Take any one-to-one maps `g 0, ..., g N` of a type `Y` and any family `P` of relations between
strings of places that hold for them, the two strings of a relation of one number of places. The eleven lines with the
ties of `P`, written in the words `aw N 0, ..., aw N N`, give no tie between two strings of one number of places whose
maps differ. -/
theorem hold (g : Fin (N + 1) → Bj Y) (P : List (Fin (N + 1)) → List (Fin (N + 1)) → Prop)
    (h : ∀ u v, P u v → u.length = v.length ∧ ∀ y, act g u y = act g v y) (u v : List (Fin (N + 1)))
    (l : u.length = v.length) (y : Y) (ne : act g u y = act g v y → False) (w : Tm) :
    Implies (Fam (aw N) P) (fr (lw (cat (aw N) u)) w) (fr (lw (cat (aw N) v)) w) → False := fun c =>
  fam_holds (seq g) (A := aw N) (P := P) (fun H => by
      have k := fr_cancel _ _ _ _ w _ _ (cat_len (aw_len N) u v l)
        (c _ _ _ _ _ _ (pts_lines bt (bv (seq g)) bh) H fun _ => ⟨Bj.one, 0⟩) (oo, (.ofNat 0, .ofNat 0, y))
      have a := cat_aw_o g u (.ofNat 0) y
      have b := cat_aw_o g v (.ofNat 0) y
      exact ne (congrArg (fun x => x.2.2.2) (a.symm.trans (k.trans b))))
    fun u v p => ⟨cat_len (aw_len N) u v (h u v p).1, cat_aw_eq g u v (h u v p).1 (h u v p).2⟩

/-- **A metatheorem.** The same with cubes: for maps that are their own inverses the words `cw N 0, ..., cw N N`, each
the cube of the letter `F` between a string and its inverse, serve in place of the words `aw`. -/
theorem hold_cubes (g : Fin (N + 1) → Bj Y) (inv : ∀ i y, (g i).f ((g i).f y) = y)
    (P : List (Fin (N + 1)) → List (Fin (N + 1)) → Prop)
    (h : ∀ u v, P u v → u.length = v.length ∧ ∀ y, act g u y = act g v y) (u v : List (Fin (N + 1)))
    (l : u.length = v.length) (y : Y) (ne : act g u y = act g v y → False) (w : Tm) :
    Implies (Fam (cw N) P) (fr (lw (cat (cw N) u)) w) (fr (lw (cat (cw N) v)) w) → False := fun c =>
  fam_holds (seq g) (A := cw N) (P := P) (fun H => by
      have k := fr_cancel _ _ _ _ w _ _ (cat_len (cw_len N) u v l)
        (c _ _ _ _ _ _ (pts_lines bt (bv (seq g)) bh) H fun _ => ⟨Bj.one, 0⟩) (oth false, (.ofNat 0, .ofNat 0, y))
      have a := cat_cw_o g inv u false (.ofNat 0) y
      have b := cat_cw_o g inv v false (.ofNat 0) y
      exact ne (congrArg (fun x => x.2.2.2) (a.symm.trans (k.trans b))))
    fun u v p => ⟨cat_len (cw_len N) u v (h u v p).1, cat_cw_eq g inv u v (h u v p).1 (h u v p).2⟩

/-- the three letters move the point `o` to three points -/
theorem letters_o : ∀ p q : L3, (p = q → False) → nth (mv p) o = nth (mv q) o → False := by
  intro p q; cases p <;> cases q <;> decide +kernel
theorem let_apart {A : Nat → List L3} {P : List (Fin (N + 1)) → List (Fin (N + 1)) → Prop} (G : Int → Bj Unit)
    (h : ∀ u v, P u v → (cat A u).length = (cat A v).length ∧ ∀ x, R G (cat A u) x = R G (cat A v) x)
    (p q : L3) (ne : p = q → False) : Implies (Fam A P) p.tm q.tm → False := fun c =>
  fam_holds G (fun H => by
    have k := (c _ _ _ _ _ _ (pts_lines bt (bv G) bh) H fun _ => ⟨Bj.one, 0⟩).1 (oo, (.ofNat 0, .ofNat 0, ()))
    rw [ev_p, ev_p, lt_Lt, lt_Lt] at k
    exact letters_o p q ne (congrArg (fun x => x.1.1) k)) h
/-- the letters stay apart, whatever the relations between strings of one number of places -/
theorem hold_letters (P : List (Fin (N + 1)) → List (Fin (N + 1)) → Prop) (h : ∀ u v, P u v → u.length = v.length)
    (p q : L3) (ne : p = q → False) : Implies (Fam (aw N) P) p.tm q.tm → False :=
  let_apart (seq fun _ : Fin (N + 1) => Bj.one)
    (fun u v e => ⟨cat_len (aw_len N) u v (h u v e), cat_aw_eq _ u v (h u v e) fun _ => rfl⟩) p q ne
theorem hold_cubes_letters (P : List (Fin (N + 1)) → List (Fin (N + 1)) → Prop)
    (h : ∀ u v, P u v → u.length = v.length) (p q : L3) (ne : p = q → False) :
    Implies (Fam (cw N) P) p.tm q.tm → False :=
  let_apart (seq fun _ : Fin (N + 1) => Bj.one)
    (fun u v e => ⟨cat_len (cw_len N) u v (h u v e), cat_cw_eq _ (fun _ _ => rfl) u v (h u v e) fun _ => rfl⟩) p q ne
end

#print axioms nest_n
#print axioms lines_of
#print axioms run_app
#print axioms ev_p
#print axioms ev_n
#print axioms fr_f
#print axioms fr_n
#print axioms tl_len
#print axioms nl_len
#print axioms tl_inj
#print axioms fr_tie
#print axioms fr_cancel
#print axioms Lb.f_inv
#print axioms ap_push
#print axioms ap_pushs
#print axioms mv_lt
#print axioms mvi_lt
#print axioms mvi_mv
#print axioms mv_mvi
#print axioms pt_ext
#print axioms tm_binv1
#print axioms inv_inv
#print axioms binv_binv
#print axioms tm_binv2
#print axioms atN_eq
#print axioms atL_eq
#print axioms sy_cons
#print axioms lt_Lt
#print axioms rn_app
#print axioms sy_rn
#print axioms rn_eq
#print axioms rn_loop
#print axioms pts_lines
#print axioms back
#print axioms at_o
#print axioms off_o
#print axioms closed
#print axioms cross
#print axioms dn_up
#print axioms up_dn
#print axioms hd_hu
#print axioms hu_hd
#print axioms hu_h0
#print axioms pw_up
#print axioms R_app
#print axioms R_back
#print axioms R_t1t
#print axioms R_v1v
#print axioms R_vv1
#print axioms R_r1r
#print axioms R_rr1
#print axioms R_rep_comm
#print axioms R_rep_back
#print axioms R_pad
#print axioms R_dw
#print axioms R_tt1
#print axioms R_dw_back
#print axioms R_aw_back
#print axioms ups_up
#print axioms ups_nat
#print axioms R_loop
#print axioms R_rep_t
#print axioms R_rep_t1
#print axioms R_dw_v
#print axioms R_dw_v1
#print axioms R_ro
#print axioms R_aw_o
#print axioms R_at
#print axioms R_rep_at
#print axioms R_dw_at
#print axioms R_id
#print axioms R_rep_id
#print axioms R_aw_off
#print axioms len_app
#print axioms dw_step
#print axioms dw_len
#print axioms add_sub
#print axioms aw_len
#print axioms aw1_len
#print axioms cw_len
#print axioms R_kw_back
#print axioms R_kw_o
#print axioms R_kw_off
#print axioms R_kw1_o
#print axioms R_kw1_off
#print axioms R_cr_o
#print axioms R_cr_o'
#print axioms R_cr_back
#print axioms off_o'
#print axioms R_cw
#print axioms R_cw_o
#print axioms R_cw_o'
#print axioms off2_off
#print axioms off2_cr
#print axioms R_cw_off
#print axioms cat_len
#print axioms seq_at
#print axioms cat_aw_o
#print axioms cat_aw_off
#print axioms cat_aw_eq
#print axioms cat_cw_o
#print axioms cat_cw_off
#print axioms cat_cw_eq
#print axioms fam_holds
#print axioms hold
#print axioms hold_cubes
#print axioms letters_o
#print axioms let_apart
#print axioms hold_letters
#print axioms hold_cubes_letters

end Tristar3.Meta.Hold
