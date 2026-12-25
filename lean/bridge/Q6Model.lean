module

public import Path3
public import Count3

/-!
# Bridge: the cube law with the square, read as a monoid: its normal form, cancellation and common multiples

**A bridge**: this file is not a kernel file: it imports Lean's core library and declares inductive types (the six
permutations of the letters, the states of the normal form, the relations of the monoid). It states facts about the
model, never a step of a result of the kernel. Every theorem is printed and depends on no axiom: no `propext`, no
`Quot.sound`, no `Classical.choice` (no `simp`, no `omega`, no lemma of the library that uses them).

**The model.** `Q6 = <x, y, z | b aaa = aaa c, a^6 = b^6>`, `c` the twist of `b` by `a` (`a` kept, the two other
letters exchanged): the six cube clauses (P1, the kernel's `tie_F_*`) and the square (a theorem of the kernel's `Q6`),
read on strings of the letters. Its elements are strings up to `QEq`, the least equivalence holding the relations at
any two places of a string, before and after any strings. **No cancellation is a rule of `QEq`**: the pull-back along
a pair of letters (the kernel's rule at a doubled letter, `Q6CTie`'s at every pair, `Q6Cancel`) is not written here; it
is proved, of every string (`qeq_cancel_left`, `qeq_cancel_right`).

**The normal form.** A state is a stack `s` (the cube-free part, its last letter first), a permutation `q` of the
letters (the cube part's twist) and a count `m` of squares. A letter `b` read on a state is first turned by `q` to
`c = q b`; it then joins the stack, or, when the stack starts with `cc`, it closes the cube `ccc`, which leaves the
stack and joins the cube part: `q` becomes `τ_c ∘ q`, and `m` grows by the squares that cube completes (`dl`). The
normal word of a state is `rev s . x^(6m) . bw q`, with `bw` the six cube words `[]`, `xxx`, `yyy`, `zzz`,
`xxx.yyy`, `yyy.xxx`.

**What is proved, at every string.**
- `run_rel`, `qeq_run`: every relation acts alike on every state whose stack is cube-free, so the reading passes to
  the classes: `qnf` (the state read from the empty one) is kept by `QEq`.
- `qeq_nf`: every string is equal in `Q6` to the normal word of its state.
- `qeq_iff_nf`: two strings are equal in `Q6` exactly when they read to one state; `nf_nw`: the normal word of a state
  with a cube-free stack reads back to that state. So every class holds exactly one normal word.
- `step_inj`, `qeq_cancel_right`, `qeq_cancel_left`: `Q6` is cancellative, on the right by the reading (a letter acts
  one to one on states), on the left by the reversal (the relations are kept by it).
- `qeq_len`: equal strings have one count (the count is kept by every relation).
- `x6_central`, `fifth`, `common_right`, `common_left`: the square `x^6` commutes with every string; every letter
  `a` has `a . a^5 = x^6`; so any two strings have a common right multiple and a common left multiple, a power of the
  square, with the complements written letter by letter. With cancellation these are Ore's conditions, stated on
  strings alone; the group of fractions they give (Ore's theorem, classical) is not built here.

The reading pushes the cubes to the back of the string; it is stated and proved here at every string.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Letters compared and twisted, the six permutations -/

/-- two letters are the same -/
def G.same : G → G → Bool
  | .x, .x => true
  | .x, .y => false
  | .x, .z => false
  | .y, .x => false
  | .y, .y => true
  | .y, .z => false
  | .z, .x => false
  | .z, .y => false
  | .z, .z => true

/-- the twist of `b` by `a`: `a` kept, the two other letters exchanged -/
def G.tws : G → G → G
  | .x, .x => .x
  | .x, .y => .z
  | .x, .z => .y
  | .y, .x => .z
  | .y, .y => .y
  | .y, .z => .x
  | .z, .x => .y
  | .z, .y => .x
  | .z, .z => .z

theorem G.tws_tws : ∀ (a b : G), G.tws a (G.tws a b) = b := by
  intro a b
  cases a <;> cases b <;> rfl

theorem G.tws_self : ∀ (a : G), G.tws a a = a := by
  intro a
  cases a <;> rfl

theorem G.same_self : ∀ (a : G), G.same a a = true := by
  intro a
  cases a <;> rfl

theorem G.eq_of_same : ∀ {a b : G}, G.same a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

set_option genInjectivity false in
/-- the six permutations of the letters: the identity, the three twists, the turn `x -> y -> z -> x` and its mirror -/
inductive Pm : Type where
  | e | tx | ty | tz | tn | tm

/-- a permutation applied to a letter -/
def Pm.ap : Pm → G → G
  | .e, g => g
  | .tx, g => G.tws .x g
  | .ty, g => G.tws .y g
  | .tz, g => G.tws .z g
  | .tn, .x => .y
  | .tn, .y => .z
  | .tn, .z => .x
  | .tm, .x => .z
  | .tm, .y => .x
  | .tm, .z => .y

/-- the twist of a letter as a permutation -/
def tau : G → Pm := G.sel .tx .ty .tz

/-- the composite `p ∘ q`: `q` first, then `p` -/
def Pm.comp : Pm → Pm → Pm
  | .e, .e => .e
  | .e, .tx => .tx
  | .e, .ty => .ty
  | .e, .tz => .tz
  | .e, .tn => .tn
  | .e, .tm => .tm
  | .tx, .e => .tx
  | .tx, .tx => .e
  | .tx, .ty => .tn
  | .tx, .tz => .tm
  | .tx, .tn => .ty
  | .tx, .tm => .tz
  | .ty, .e => .ty
  | .ty, .tx => .tm
  | .ty, .ty => .e
  | .ty, .tz => .tn
  | .ty, .tn => .tz
  | .ty, .tm => .tx
  | .tz, .e => .tz
  | .tz, .tx => .tn
  | .tz, .ty => .tm
  | .tz, .tz => .e
  | .tz, .tn => .tx
  | .tz, .tm => .ty
  | .tn, .e => .tn
  | .tn, .tx => .tz
  | .tn, .ty => .tx
  | .tn, .tz => .ty
  | .tn, .tn => .tm
  | .tn, .tm => .e
  | .tm, .e => .tm
  | .tm, .tx => .ty
  | .tm, .ty => .tz
  | .tm, .tz => .tx
  | .tm, .tn => .e
  | .tm, .tm => .tn

/-- the squares a cube `c` adds when it joins the cube part `q`: one when `τ_c ∘ q` is of lower degree than `q` -/
def dl : G → Pm → Nat
  | .x, .e => 0
  | .x, .tx => 1
  | .x, .ty => 0
  | .x, .tz => 0
  | .x, .tn => 1
  | .x, .tm => 1
  | .y, .e => 0
  | .y, .tx => 0
  | .y, .ty => 1
  | .y, .tz => 0
  | .y, .tn => 1
  | .y, .tm => 1
  | .z, .e => 0
  | .z, .tx => 0
  | .z, .ty => 0
  | .z, .tz => 1
  | .z, .tn => 1
  | .z, .tm => 1


/-- the cube words of the six permutations -/
def bw : Pm → List G
  | .e => []
  | .tx => [.x, .x, .x]
  | .ty => [.y, .y, .y]
  | .tz => [.z, .z, .z]
  | .tn => [.x, .x, .x, .y, .y, .y]
  | .tm => [.y, .y, .y, .x, .x, .x]

/-- the square `x^6` -/
def x6 : List G := [.x, .x, .x, .x, .x, .x]

/-- `m` squares -/
def x6p : Nat → List G
  | 0 => []
  | m + 1 => x6 ++ x6p m

theorem ap_comp : ∀ (p q : Pm) (g : G), (Pm.comp p q).ap g = p.ap (q.ap g) := by
  intro p q g
  cases p <;> cases q <;> cases g <;> rfl

theorem tau_ap : ∀ (c : G), (tau c).ap c = c := by
  intro c
  cases c <;> rfl

/-- a cube's twist read twice is no twist -/
theorem tau_tau : ∀ (c : G) (q : Pm), Pm.comp (tau c) (Pm.comp (tau c) q) = q := by
  intro c q
  cases c <;> cases q <;> rfl

/-- the same cube twice adds one square -/
theorem dl_dl : ∀ (c : G) (q : Pm), dl c q + dl c (Pm.comp (tau c) q) = 1 := by
  intro c q
  cases c <;> cases q <;> rfl

/-- a cube `aaa` read after a closing `dd`: the twists agree with `dd` read after the cube -/
theorem perm_swap : ∀ (d a : G) (q : Pm),
    Pm.comp (tau ((Pm.comp (tau d) q).ap a)) (Pm.comp (tau d) q) = Pm.comp (tau d) (Pm.comp (tau (q.ap a)) q) := by
  intro d a q
  cases d <;> cases a <;> cases q <;> rfl

/-- and so do the squares -/
theorem dl_swap : ∀ (d a : G) (q : Pm),
    dl d q + dl ((Pm.comp (tau d) q).ap a) (Pm.comp (tau d) q) = dl (q.ap a) q + dl d (Pm.comp (tau (q.ap a)) q) := by
  intro d a q
  cases d <;> cases a <;> cases q <;> rfl

/-- the letter `c` of the cube clause `b aaa ~ aaa c`, read after the cube, is `b` read before it -/
theorem ap_clause : ∀ (a b : G) (q : Pm), (Pm.comp (tau (q.ap a)) q).ap (G.tws a b) = q.ap b := by
  intro a b q
  cases a <;> cases b <;> cases q <;> rfl

/-! ## The monoid: strings up to the cube clauses and the square -/

/-- the relations: the cube clause `b aaa ~ aaa c` (`c` the twist of `b` by `a`) and the square `a^6 ~ b^6` -/
inductive QRel : List G → List G → Prop where
  | cube (a b : G) : QRel [b, a, a, a] [a, a, a, G.tws a b]
  | sq (a b : G) : QRel [a, a, a, a, a, a] [b, b, b, b, b, b]

/-- one relation at two places of a string, before and after any strings -/
inductive QStep : List G → List G → Prop where
  | mk (l r : List G) {L R : List G} : QRel L R → QStep (l ++ L ++ r) (l ++ R ++ r)

/-- equality in `Q6`: the least equivalence holding the relations -/
inductive QEq : List G → List G → Prop where
  | refl (l : List G) : QEq l l
  | step {a b : List G} : QStep a b → QEq a b
  | symm {a b : List G} : QEq a b → QEq b a
  | trans {a b c : List G} : QEq a b → QEq b c → QEq a c

theorem qeq_of_eq {a b : List G} (h : a = b) : QEq a b := h ▸ QEq.refl a

/-- the cube clause, forward: `b aaa ~ aaa c` -/
theorem qfw (l r : List G) (a b : G) : QEq (l ++ [b, a, a, a] ++ r) (l ++ [a, a, a, G.tws a b] ++ r) :=
  QEq.step (QStep.mk l r (QRel.cube a b))

/-- the cube clause, backward: `aaa b ~ c aaa` -/
theorem qbw (l r : List G) (a b : G) : QEq (l ++ [a, a, a, b] ++ r) (l ++ [G.tws a b, a, a, a] ++ r) := by
  have h := QEq.symm (qfw l r a (G.tws a b))
  rw [G.tws_tws] at h
  exact h

/-- the square -/
theorem qsq (l r : List G) (a b : G) : QEq (l ++ [a, a, a, a, a, a] ++ r) (l ++ [b, b, b, b, b, b] ++ r) :=
  QEq.step (QStep.mk l r (QRel.sq a b))

theorem assoc4 (m l L r : List G) : m ++ (l ++ L ++ r) = m ++ l ++ L ++ r := by
  rw [app_assoc m l L, app_assoc m (l ++ L) r]

theorem qstep_left (m : List G) {a b : List G} (h : QStep a b) : QStep (m ++ a) (m ++ b) := by
  cases h with
  | mk l r hr => rw [assoc4, assoc4]; exact QStep.mk (m ++ l) r hr

theorem qstep_right (m : List G) {a b : List G} (h : QStep a b) : QStep (a ++ m) (b ++ m) := by
  cases h with
  | mk l r hr => rw [app_assoc (l ++ _) r m, app_assoc (l ++ _) r m]; exact QStep.mk l (r ++ m) hr

theorem qeq_left (m : List G) {a b : List G} (h : QEq a b) : QEq (m ++ a) (m ++ b) := by
  induction h with
  | refl l => exact QEq.refl _
  | step s => exact QEq.step (qstep_left m s)
  | symm _ ih => exact QEq.symm ih
  | trans _ _ ih1 ih2 => exact QEq.trans ih1 ih2

theorem qeq_right (m : List G) {a b : List G} (h : QEq a b) : QEq (a ++ m) (b ++ m) := by
  induction h with
  | refl l => exact QEq.refl _
  | step s => exact QEq.step (qstep_right m s)
  | symm _ ih => exact QEq.symm ih
  | trans _ _ ih1 ih2 => exact QEq.trans ih1 ih2

/-- `QEq` is a congruence of the product -/
theorem qeq_app {a a' b b' : List G} (h : QEq a a') (k : QEq b b') : QEq (a ++ b) (a' ++ b') :=
  QEq.trans (qeq_right b h) (qeq_left a' k)

/-! ## The cube part: the square central, a letter through the cube part, a cube into it -/

/-- the square commutes with a letter: `xxx xxx b ~ xxx c xxx ~ b xxx xxx` -/
theorem x6_pass (b : G) : QEq (x6 ++ [b]) ([b] ++ x6) := by
  have h1 := qbw [.x, .x, .x] [] .x b
  have h2 := qbw [] [.x, .x, .x] .x (G.tws .x b)
  rw [G.tws_tws] at h2
  exact QEq.trans h1 h2

theorem x6p_pass : ∀ (m : Nat) (b : G), QEq (x6p m ++ [b]) ([b] ++ x6p m)
  | 0, b => QEq.refl [b]
  | m + 1, b => by
    show QEq (x6 ++ x6p m ++ [b]) ([b] ++ (x6 ++ x6p m))
    rw [app_assoc]
    refine QEq.trans (qeq_left x6 (x6p_pass m b)) ?_
    rw [← app_assoc, ← app_assoc]
    exact qeq_right _ (x6_pass b)

/-- **the square is central**: `x^(6m)` commutes with every string -/
theorem x6_central (m : Nat) : ∀ (w : List G), QEq (x6p m ++ w) (w ++ x6p m)
  | [] => by rw [app_nil]; exact QEq.refl _
  | b :: w => by
    show QEq (x6p m ++ ([b] ++ w)) ([b] ++ w ++ x6p m)
    rw [← app_assoc, app_assoc [b]]
    exact QEq.trans (qeq_right w (x6p_pass m b)) (by rw [app_assoc]; exact qeq_left [b] (x6_central m w))

theorem x6_comm : ∀ (m : Nat), x6 ++ x6p m = x6p m ++ x6
  | 0 => rfl
  | m + 1 => by
    show x6 ++ (x6 ++ x6p m) = x6 ++ x6p m ++ x6
    exact (congrArg (x6 ++ ·) (x6_comm m)).trans (app_assoc x6 (x6p m) x6).symm

theorem x6p_add (m : Nat) : ∀ (n : Nat), x6p (m + n) = x6p m ++ x6p n
  | 0 => (app_nil _).symm
  | n + 1 => by
    show x6 ++ x6p (m + n) = x6p m ++ (x6 ++ x6p n)
    rw [x6p_add m n, ← app_assoc, ← app_assoc, x6_comm m]

/-- a cube `ccc` joins the cube part `bw q`: it gives the cube part of `τ_c ∘ q`, with the squares it adds -/
theorem cc_bw : ∀ (c : G) (q : Pm), QEq ([c, c, c] ++ bw q) (x6p (dl c q) ++ bw (Pm.comp (tau c) q))
  | .x, .e => (QEq.refl [.x, .x, .x])
  | .x, .tx => (QEq.refl [.x, .x, .x, .x, .x, .x])
  | .x, .ty => (QEq.refl [.x, .x, .x, .y, .y, .y])
  | .x, .tz => (QEq.trans (qbw [] [.z, .z] .x .z : QEq [.x, .x, .x, .z, .z, .z] [.y, .x, .x, .x, .z, .z])
      (QEq.trans (qbw [.y] [.z] .x .z : QEq [.y, .x, .x, .x, .z, .z] [.y, .y, .x, .x, .x, .z])
      (qbw [.y, .y] [] .x .z : QEq [.y, .y, .x, .x, .x, .z] [.y, .y, .y, .x, .x, .x])))
  | .x, .tn => (QEq.refl [.x, .x, .x, .x, .x, .x, .y, .y, .y])
  | .x, .tm => (QEq.trans (qfw [.x, .x, .x, .y, .y] [] .x .y : QEq [.x, .x, .x, .y, .y, .y, .x, .x, .x] [.x, .x, .x, .y, .y, .x, .x, .x, .z])
      (QEq.trans (qfw [.x, .x, .x, .y] [.z] .x .y : QEq [.x, .x, .x, .y, .y, .x, .x, .x, .z] [.x, .x, .x, .y, .x, .x, .x, .z, .z])
      (qfw [.x, .x, .x] [.z, .z] .x .y : QEq [.x, .x, .x, .y, .x, .x, .x, .z, .z] [.x, .x, .x, .x, .x, .x, .z, .z, .z])))
  | .y, .e => (QEq.refl [.y, .y, .y])
  | .y, .tx => (QEq.refl [.y, .y, .y, .x, .x, .x])
  | .y, .ty => (qsq [] [] .y .x : QEq [.y, .y, .y, .y, .y, .y] [.x, .x, .x, .x, .x, .x])
  | .y, .tz => (QEq.trans (qbw [] [.z, .z] .y .z : QEq [.y, .y, .y, .z, .z, .z] [.x, .y, .y, .y, .z, .z])
      (QEq.trans (qbw [.x] [.z] .y .z : QEq [.x, .y, .y, .y, .z, .z] [.x, .x, .y, .y, .y, .z])
      (qbw [.x, .x] [] .y .z : QEq [.x, .x, .y, .y, .y, .z] [.x, .x, .x, .y, .y, .y])))
  | .y, .tn => (QEq.trans (qfw [.y, .y, .y, .x, .x] [] .y .x : QEq [.y, .y, .y, .x, .x, .x, .y, .y, .y] [.y, .y, .y, .x, .x, .y, .y, .y, .z])
      (QEq.trans (qfw [.y, .y, .y, .x] [.z] .y .x : QEq [.y, .y, .y, .x, .x, .y, .y, .y, .z] [.y, .y, .y, .x, .y, .y, .y, .z, .z])
      (QEq.trans (qfw [.y, .y, .y] [.z, .z] .y .x : QEq [.y, .y, .y, .x, .y, .y, .y, .z, .z] [.y, .y, .y, .y, .y, .y, .z, .z, .z])
      (qsq [] [.z, .z, .z] .y .x : QEq [.y, .y, .y, .y, .y, .y, .z, .z, .z] [.x, .x, .x, .x, .x, .x, .z, .z, .z]))))
  | .y, .tm => (qsq [] [.x, .x, .x] .y .x : QEq [.y, .y, .y, .y, .y, .y, .x, .x, .x] [.x, .x, .x, .x, .x, .x, .x, .x, .x])
  | .z, .e => (QEq.refl [.z, .z, .z])
  | .z, .tx => (QEq.trans (qfw [.z, .z] [] .x .z : QEq [.z, .z, .z, .x, .x, .x] [.z, .z, .x, .x, .x, .y])
      (QEq.trans (qfw [.z] [.y] .x .z : QEq [.z, .z, .x, .x, .x, .y] [.z, .x, .x, .x, .y, .y])
      (qfw [] [.y, .y] .x .z : QEq [.z, .x, .x, .x, .y, .y] [.x, .x, .x, .y, .y, .y])))
  | .z, .ty => (QEq.trans (qfw [.z, .z] [] .y .z : QEq [.z, .z, .z, .y, .y, .y] [.z, .z, .y, .y, .y, .x])
      (QEq.trans (qfw [.z] [.x] .y .z : QEq [.z, .z, .y, .y, .y, .x] [.z, .y, .y, .y, .x, .x])
      (qfw [] [.x, .x] .y .z : QEq [.z, .y, .y, .y, .x, .x] [.y, .y, .y, .x, .x, .x])))
  | .z, .tz => (qsq [] [] .z .x : QEq [.z, .z, .z, .z, .z, .z] [.x, .x, .x, .x, .x, .x])
  | .z, .tn => (QEq.trans (qfw [.z, .z] [.y, .y, .y] .x .z : QEq [.z, .z, .z, .x, .x, .x, .y, .y, .y] [.z, .z, .x, .x, .x, .y, .y, .y, .y])
      (QEq.trans (qfw [.z] [.y, .y, .y, .y] .x .z : QEq [.z, .z, .x, .x, .x, .y, .y, .y, .y] [.z, .x, .x, .x, .y, .y, .y, .y, .y])
      (QEq.trans (qfw [] [.y, .y, .y, .y, .y] .x .z : QEq [.z, .x, .x, .x, .y, .y, .y, .y, .y] [.x, .x, .x, .y, .y, .y, .y, .y, .y])
      (qsq [.x, .x, .x] [] .y .x : QEq [.x, .x, .x, .y, .y, .y, .y, .y, .y] [.x, .x, .x, .x, .x, .x, .x, .x, .x]))))
  | .z, .tm => (QEq.trans (qbw [.z, .z, .z] [.x, .x] .y .x : QEq [.z, .z, .z, .y, .y, .y, .x, .x, .x] [.z, .z, .z, .z, .y, .y, .y, .x, .x])
      (QEq.trans (qbw [.z, .z, .z, .z] [.x] .y .x : QEq [.z, .z, .z, .z, .y, .y, .y, .x, .x] [.z, .z, .z, .z, .z, .y, .y, .y, .x])
      (QEq.trans (qbw [.z, .z, .z, .z, .z] [] .y .x : QEq [.z, .z, .z, .z, .z, .y, .y, .y, .x] [.z, .z, .z, .z, .z, .z, .y, .y, .y])
      (qsq [] [.y, .y, .y] .z .x : QEq [.z, .z, .z, .z, .z, .z, .y, .y, .y] [.x, .x, .x, .x, .x, .x, .y, .y, .y]))))

/-- a letter crosses the cube part `bw q` from behind, turned by `q` -/
theorem bw_pass : ∀ (q : Pm) (b : G), QEq (bw q ++ [b]) ([q.ap b] ++ bw q)
  | .e, .x => (QEq.refl [.x])
  | .e, .y => (QEq.refl [.y])
  | .e, .z => (QEq.refl [.z])
  | .tx, .x => (QEq.refl [.x, .x, .x, .x])
  | .tx, .y => (qbw [] [] .x .y : QEq [.x, .x, .x, .y] [.z, .x, .x, .x])
  | .tx, .z => (qbw [] [] .x .z : QEq [.x, .x, .x, .z] [.y, .x, .x, .x])
  | .ty, .x => (qbw [] [] .y .x : QEq [.y, .y, .y, .x] [.z, .y, .y, .y])
  | .ty, .y => (QEq.refl [.y, .y, .y, .y])
  | .ty, .z => (qbw [] [] .y .z : QEq [.y, .y, .y, .z] [.x, .y, .y, .y])
  | .tz, .x => (qbw [] [] .z .x : QEq [.z, .z, .z, .x] [.y, .z, .z, .z])
  | .tz, .y => (qbw [] [] .z .y : QEq [.z, .z, .z, .y] [.x, .z, .z, .z])
  | .tz, .z => (QEq.refl [.z, .z, .z, .z])
  | .tn, .x => (QEq.trans (qbw [.x, .x, .x] [] .y .x : QEq [.x, .x, .x, .y, .y, .y, .x] [.x, .x, .x, .z, .y, .y, .y])
      (qbw [] [.y, .y, .y] .x .z : QEq [.x, .x, .x, .z, .y, .y, .y] [.y, .x, .x, .x, .y, .y, .y]))
  | .tn, .y => (qbw [] [.y, .y, .y] .x .y : QEq [.x, .x, .x, .y, .y, .y, .y] [.z, .x, .x, .x, .y, .y, .y])
  | .tn, .z => (qbw [.x, .x, .x] [] .y .z : QEq [.x, .x, .x, .y, .y, .y, .z] [.x, .x, .x, .x, .y, .y, .y])
  | .tm, .x => (qbw [] [.x, .x, .x] .y .x : QEq [.y, .y, .y, .x, .x, .x, .x] [.z, .y, .y, .y, .x, .x, .x])
  | .tm, .y => (QEq.trans (qbw [.y, .y, .y] [] .x .y : QEq [.y, .y, .y, .x, .x, .x, .y] [.y, .y, .y, .z, .x, .x, .x])
      (qbw [] [.x, .x, .x] .y .z : QEq [.y, .y, .y, .z, .x, .x, .x] [.x, .y, .y, .y, .x, .x, .x]))
  | .tm, .z => (qbw [.y, .y, .y] [] .x .z : QEq [.y, .y, .y, .x, .x, .x, .z] [.y, .y, .y, .y, .x, .x, .x])

/-- a letter crosses the cube part from behind, turned by its permutation -/
theorem cw_pass (q : Pm) (m : Nat) (b : G) : QEq (x6p m ++ bw q ++ [b]) ([q.ap b] ++ (x6p m ++ bw q)) := by
  rw [app_assoc]
  refine QEq.trans (qeq_left (x6p m) (bw_pass q b)) ?_
  rw [← app_assoc, ← app_assoc]
  exact qeq_right _ (x6p_pass m (q.ap b))

/-- a cube joins the cube part: `ccc . x^(6m) . bw q ~ x^(6(m + dl)) . bw (τ_c ∘ q)` -/
theorem cc_m (c : G) (q : Pm) (m : Nat) :
    QEq ([c, c, c] ++ (x6p m ++ bw q)) (x6p (m + dl c q) ++ bw (Pm.comp (tau c) q)) := by
  rw [← app_assoc]
  refine QEq.trans (qeq_right (bw q) (QEq.symm (x6_central m [c, c, c]))) ?_
  rw [app_assoc, x6p_add, app_assoc]
  exact qeq_left (x6p m) (cc_bw c q)

/-! ## The states and the reading -/

set_option genInjectivity false in
/-- a state: the cube-free part as a stack (its last letter first), the twist of the cube part, its squares -/
structure St : Type where
  s : List G
  q : Pm
  m : Nat

/-- the stack starts with `cc` -/
def tt (c : G) : List G → Bool
  | [] => false
  | [_] => false
  | d :: e :: _ => G.same c d && G.same c e

/-- the stack without its first two letters -/
def dr2 : List G → List G
  | [] => []
  | [_] => []
  | _ :: _ :: r => r

/-- the letter `c`, already turned, read on a stack: it closes a cube with `cc`, or joins the stack -/
def stepC (c : G) (q : Pm) (m : Nat) (s : List G) : St :=
  cond (tt c s) ⟨dr2 s, Pm.comp (tau c) q, m + dl c q⟩ ⟨c :: s, q, m⟩

/-- a letter read on a state: turned by the cube part, then read on the stack -/
def step (σ : St) (b : G) : St := stepC (σ.q.ap b) σ.q σ.m σ.s

/-- a string read on a state, letter by letter -/
def run : St → List G → St
  | σ, [] => σ
  | σ, b :: w => run (step σ b) w

/-- the empty state -/
def start : St := ⟨[], .e, 0⟩

/-- the state of a string -/
def qnf (w : List G) : St := run start w

/-- no three equal letters next to each other -/
def cf : List G → Bool
  | [] => true
  | a :: r => !(tt a r) && cf r

/-- the normal word of a state: the cube-free part in order, the squares, the cube word -/
def nw (σ : St) : List G := rv σ.s ++ x6p σ.m ++ bw σ.q

theorem run_app : ∀ (σ : St) (u v : List G), run σ (u ++ v) = run (run σ u) v
  | _, [], _ => rfl
  | σ, b :: u, v => run_app (step σ b) u v

theorem stepC_t {c : G} {q : Pm} {m : Nat} {s : List G} (h : tt c s = true) :
    stepC c q m s = ⟨dr2 s, Pm.comp (tau c) q, m + dl c q⟩ := by
  unfold stepC
  rw [h]
  rfl

theorem stepC_f {c : G} {q : Pm} {m : Nat} {s : List G} (h : tt c s = false) : stepC c q m s = ⟨c :: s, q, m⟩ := by
  unfold stepC
  rw [h]
  rfl

theorem tt_self (c : G) (r : List G) : tt c (c :: c :: r) = true := by
  cases c <;> rfl

theorem tt_pop : ∀ {c : G} {s : List G}, tt c s = true → s = c :: c :: dr2 s
  | _, [], h => by cases h
  | _, [_], h => by cases h
  | c, d :: e :: r, h => by
    cases c <;> cases d <;> cases e <;> first | rfl | cases h

theorem tt_cons : ∀ {c : G} {s : List G}, tt c (c :: s) = true → s = c :: dr2 (c :: s)
  | _, [], h => by cases h
  | c, d :: r, h => by
    cases c <;> cases d <;> first | rfl | cases h

theorem and_l : ∀ {a b : Bool}, (a && b) = true → a = true := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

theorem and_r : ∀ {a b : Bool}, (a && b) = true → b = true := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

theorem not_t : ∀ {a : Bool}, (!a) = true → a = false := by
  intro a h
  cases a <;> first | rfl | cases h

theorem len_cons (a : G) (r : List G) : (a :: r).length = r.length + 1 := rfl

theorem cf_head {a : G} {r : List G} (h : cf (a :: r) = true) : tt a r = false := not_t (and_l h)

theorem cf_tail {a : G} {r : List G} (h : cf (a :: r) = true) : cf r = true := and_r h

theorem cf_cons {a : G} {r : List G} (h1 : tt a r = false) (h2 : cf r = true) : cf (a :: r) = true := by
  show (!(tt a r) && cf r) = true
  rw [h1, h2]
  rfl

/-- the reading keeps the stack cube-free -/
theorem cf_step (σ : St) (b : G) (h : cf σ.s = true) : cf (step σ b).s = true := by
  show cf (stepC (σ.q.ap b) σ.q σ.m σ.s).s = true
  cases ht : tt (σ.q.ap b) σ.s with
  | true =>
    rw [stepC_t ht]
    have e := tt_pop ht
    rw [e] at h
    exact cf_tail (cf_tail h)
  | false =>
    rw [stepC_f ht]
    exact cf_cons ht h

theorem cf_run : ∀ (σ : St) (w : List G), cf σ.s = true → cf (run σ w).s = true
  | _, [], h => h
  | σ, b :: w, h => cf_run (step σ b) w (cf_step σ b h)

theorem cf_nf (w : List G) : cf (qnf w).s = true := cf_run start w rfl

/-! ## A cube read on a state, and the relations act alike -/

theorem ap_after {c a : G} {q : Pm} (h : q.ap a = c) : (Pm.comp (tau c) q).ap a = c := by
  rw [ap_comp, h, tau_ap]

/-- **a cube read on a state with a cube-free stack** keeps the stack and joins the cube part -/
theorem step_t {σ : St} {b : G} (h : tt (σ.q.ap b) σ.s = true) :
    step σ b = ⟨dr2 σ.s, Pm.comp (tau (σ.q.ap b)) σ.q, σ.m + dl (σ.q.ap b) σ.q⟩ := stepC_t h

theorem step_f {σ : St} {b : G} (h : tt (σ.q.ap b) σ.s = false) : step σ b = ⟨σ.q.ap b :: σ.s, σ.q, σ.m⟩ :=
  stepC_f h

theorem run_cube (σ : St) (a : G) (hs : cf σ.s = true) :
    run σ [a, a, a] = ⟨σ.s, Pm.comp (tau (σ.q.ap a)) σ.q, σ.m + dl (σ.q.ap a) σ.q⟩ := by
  cases σ with
  | mk s q m =>
  show step (step (step ⟨s, q, m⟩ a) a) a = ⟨s, Pm.comp (tau (q.ap a)) q, m + dl (q.ap a) q⟩
  generalize hc : q.ap a = c
  have hc' : (Pm.comp (tau c) q).ap a = c := ap_after hc
  change cf s = true at hs
  cases h1 : tt c s with
  | true =>
    have e := tt_pop h1
    have k1 : tt c (dr2 s) = false := by
      rw [e] at hs
      exact cf_head (cf_tail hs)
    have k2 : tt c (c :: dr2 s) = false := by
      rw [e] at hs
      exact cf_head hs
    have e1 : step ⟨s, q, m⟩ a = ⟨dr2 s, Pm.comp (tau c) q, m + dl c q⟩ := by
      show stepC (q.ap a) q m s = _
      rw [hc, stepC_t h1]
    have e2 : step ⟨dr2 s, Pm.comp (tau c) q, m + dl c q⟩ a = ⟨c :: dr2 s, Pm.comp (tau c) q, m + dl c q⟩ := by
      show stepC ((Pm.comp (tau c) q).ap a) _ _ (dr2 s) = _
      rw [hc', stepC_f k1]
    have e3 : step ⟨c :: dr2 s, Pm.comp (tau c) q, m + dl c q⟩ a
        = ⟨c :: c :: dr2 s, Pm.comp (tau c) q, m + dl c q⟩ := by
      show stepC ((Pm.comp (tau c) q).ap a) _ _ (c :: dr2 s) = _
      rw [hc', stepC_f k2]
    rw [e1, e2, e3, ← e]
  | false =>
    have e1 : step ⟨s, q, m⟩ a = ⟨c :: s, q, m⟩ := by
      show stepC (q.ap a) q m s = _
      rw [hc, stepC_f h1]
    rw [e1]
    cases h2 : tt c (c :: s) with
    | true =>
      have e := tt_cons h2
      have k : tt c (dr2 (c :: s)) = false := by
        rw [e] at hs
        exact cf_head hs
      have e2 : step ⟨c :: s, q, m⟩ a = ⟨dr2 (c :: s), Pm.comp (tau c) q, m + dl c q⟩ := by
        show stepC (q.ap a) q m (c :: s) = _
        rw [hc, stepC_t h2]
      have e3 : step ⟨dr2 (c :: s), Pm.comp (tau c) q, m + dl c q⟩ a
          = ⟨c :: dr2 (c :: s), Pm.comp (tau c) q, m + dl c q⟩ := by
        show stepC ((Pm.comp (tau c) q).ap a) _ _ (dr2 (c :: s)) = _
        rw [hc', stepC_f k]
      rw [e2, e3, ← e]
    | false =>
      have e2 : step ⟨c :: s, q, m⟩ a = ⟨c :: c :: s, q, m⟩ := by
        show stepC (q.ap a) q m (c :: s) = _
        rw [hc, stepC_f h2]
      have e3 : step ⟨c :: c :: s, q, m⟩ a = ⟨s, Pm.comp (tau c) q, m + dl c q⟩ := by
        show stepC (q.ap a) q m (c :: c :: s) = _
        rw [hc, stepC_t (tt_self c s)]
        rfl
      rw [e2, e3]

/-- a square read on a state with a cube-free stack adds one square -/
theorem run_sq (σ : St) (a : G) (hs : cf σ.s = true) :
    run σ [a, a, a, a, a, a] = ⟨σ.s, σ.q, σ.m + 1⟩ := by
  show run (run σ [a, a, a]) [a, a, a] = _
  rw [run_cube σ a hs]
  generalize hc : σ.q.ap a = c
  have hc' : (Pm.comp (tau c) σ.q).ap a = c := ap_after hc
  rw [run_cube ⟨σ.s, Pm.comp (tau c) σ.q, σ.m + dl c σ.q⟩ a hs]
  show (⟨σ.s, Pm.comp (tau ((Pm.comp (tau c) σ.q).ap a)) (Pm.comp (tau c) σ.q),
    σ.m + dl c σ.q + dl ((Pm.comp (tau c) σ.q).ap a) (Pm.comp (tau c) σ.q)⟩ : St) = _
  rw [hc', tau_tau, Nat.add_assoc, dl_dl]

/-- **each relation acts alike** on every state whose stack is cube-free -/
theorem run_rel (σ : St) (hs : cf σ.s = true) {L R : List G} (h : QRel L R) : run σ L = run σ R := by
  cases h with
  | sq a b => rw [run_sq σ a hs, run_sq σ b hs]
  | cube a b =>
    show run (step σ b) [a, a, a] = step (run σ [a, a, a]) (G.tws a b)
    rw [run_cube (step σ b) a (cf_step σ b hs), run_cube σ a hs]
    cases σ with
    | mk s q m =>
    show _ = stepC ((Pm.comp (tau (q.ap a)) q).ap (G.tws a b)) _ _ s
    rw [ap_clause]
    show (⟨(stepC (q.ap b) q m s).s, Pm.comp (tau ((stepC (q.ap b) q m s).q.ap a)) (stepC (q.ap b) q m s).q,
      (stepC (q.ap b) q m s).m + dl ((stepC (q.ap b) q m s).q.ap a) (stepC (q.ap b) q m s).q⟩ : St) = _
    cases ht : tt (q.ap b) s with
    | false => rw [stepC_f ht, stepC_f ht]
    | true =>
      rw [stepC_t ht, stepC_t ht]
      show (⟨dr2 s, _, m + dl (q.ap b) q + _⟩ : St) = ⟨dr2 s, _, m + dl (q.ap a) q + _⟩
      rw [perm_swap, Nat.add_assoc, Nat.add_assoc, dl_swap]

theorem run_step (σ : St) (hs : cf σ.s = true) {u v : List G} (h : QStep u v) : run σ u = run σ v := by
  cases h with
  | mk l r hr =>
    rw [run_app σ (l ++ _) r, run_app σ l, run_app σ (l ++ _) r, run_app σ l,
      run_rel (run σ l) (cf_run σ l hs) hr]

/-- **the reading passes to the classes**: equal strings in `Q6` read alike on every state with a cube-free stack -/
theorem qeq_run {u v : List G} (h : QEq u v) : ∀ (σ : St), cf σ.s = true → run σ u = run σ v := by
  induction h with
  | refl _ => exact fun _ _ => rfl
  | step s => exact fun σ hs => run_step σ hs s
  | symm _ ih => exact fun σ hs => (ih σ hs).symm
  | trans _ _ ih1 ih2 => exact fun σ hs => (ih1 σ hs).trans (ih2 σ hs)

/-! ## Every string is equal to its normal word -/

theorem rv_cons (g : G) (r : List G) : rv (g :: r) = rv r ++ [g] := rfl

/-- reading one letter: the normal word followed by the letter is equal to the normal word of the next state -/
theorem qeq_step (σ : St) (b : G) : QEq (nw σ ++ [b]) (nw (step σ b)) := by
  cases σ with
  | mk s q m =>
  show QEq (rv s ++ x6p m ++ bw q ++ [b]) (nw (stepC (q.ap b) q m s))
  rw [app_assoc (rv s), app_assoc (rv s)]
  refine QEq.trans (qeq_left (rv s) (cw_pass q m b)) ?_
  cases ht : tt (q.ap b) s with
  | false =>
    rw [stepC_f ht]
    show QEq _ (rv s ++ [q.ap b] ++ x6p m ++ bw q)
    refine qeq_of_eq ?_
    repeat rw [app_assoc]
  | true =>
    rw [stepC_t ht]
    have e := tt_pop ht
    show QEq (rv s ++ ([q.ap b] ++ (x6p m ++ bw q))) (rv (dr2 s) ++ x6p (m + dl (q.ap b) q) ++ bw _)
    rw [e, rv_cons, rv_cons, app_assoc, app_assoc, app_assoc, ← e]
    refine qeq_left (rv (dr2 s)) ?_
    exact cc_m (q.ap b) q m

theorem qeq_run_nw : ∀ (w : List G) (σ : St), QEq (nw σ ++ w) (nw (run σ w))
  | [], σ => by rw [app_nil]; exact QEq.refl _
  | b :: w, σ => by
    show QEq (nw σ ++ ([b] ++ w)) _
    rw [← app_assoc]
    exact QEq.trans (qeq_right w (qeq_step σ b)) (qeq_run_nw w (step σ b))

/-- **every string is equal in `Q6` to the normal word of its state** -/
theorem qeq_nf (w : List G) : QEq w (nw (qnf w)) := qeq_run_nw w start

/-- **two strings are equal in `Q6` exactly when they read to one state** -/
theorem qeq_iff_nf {a b : List G} : QEq a b ↔ qnf a = qnf b :=
  ⟨fun h => qeq_run h start rfl,
   fun h => QEq.trans (qeq_nf a) (QEq.symm (h ▸ qeq_nf b))⟩

/-! ## The normal words read back to their states -/

theorem run_rv : ∀ (s : List G), cf s = true → run start (rv s) = ⟨s, .e, 0⟩
  | [], _ => rfl
  | g :: r, h => by
    rw [rv_cons, run_app, run_rv r (cf_tail h)]
    show stepC g .e 0 r = _
    rw [stepC_f (cf_head h)]

theorem run_x6p (s : List G) (q : Pm) (hs : cf s = true) : ∀ (m n : Nat), run ⟨s, q, m⟩ (x6p n) = ⟨s, q, m + n⟩
  | _, 0 => rfl
  | m, n + 1 => by
    show run ⟨s, q, m⟩ (x6 ++ x6p n) = _
    rw [run_app]
    show run (run ⟨s, q, m⟩ [.x, .x, .x, .x, .x, .x]) (x6p n) = _
    rw [run_sq ⟨s, q, m⟩ .x hs]
    show run ⟨s, q, m + 1⟩ (x6p n) = _
    rw [run_x6p s q hs (m + 1) n, Nat.add_right_comm]
    rfl

theorem run_bw (s : List G) (m : Nat) (hs : cf s = true) : ∀ (q : Pm), run ⟨s, .e, m⟩ (bw q) = ⟨s, q, m⟩
  | .e => rfl
  | .tx => run_cube ⟨s, .e, m⟩ .x hs
  | .ty => run_cube ⟨s, .e, m⟩ .y hs
  | .tz => run_cube ⟨s, .e, m⟩ .z hs
  | .tn => by
    show run ⟨s, .e, m⟩ ([.x, .x, .x] ++ [.y, .y, .y]) = _
    rw [run_app, run_cube ⟨s, .e, m⟩ .x hs]
    exact run_cube ⟨s, .tx, m + 0⟩ .y hs
  | .tm => by
    show run ⟨s, .e, m⟩ ([.y, .y, .y] ++ [.x, .x, .x]) = _
    rw [run_app, run_cube ⟨s, .e, m⟩ .y hs]
    exact run_cube ⟨s, .ty, m + 0⟩ .x hs

/-- **the normal word of a state with a cube-free stack reads back to that state** -/
theorem nf_nw (σ : St) (hs : cf σ.s = true) : qnf (nw σ) = σ := by
  cases σ with
  | mk s q m =>
  show run start (rv s ++ x6p m ++ bw q) = _
  rw [run_app, run_app, run_rv s hs, run_x6p s .e hs 0 m, Nat.zero_add, run_bw s m hs q]

/-- **every class holds exactly one normal word**: two normal words of states with cube-free stacks are equal in `Q6`
only when the states are one -/
theorem nw_inj {σ τ : St} (hσ : cf σ.s = true) (hτ : cf τ.s = true) (h : QEq (nw σ) (nw τ)) : σ = τ :=
  (nf_nw σ hσ).symm.trans ((qeq_iff_nf.1 h).trans (nf_nw τ hτ))

/-! ## Cancellation -/

theorem add_cancel_r : ∀ {a b : Nat} (n : Nat), a + n = b + n → a = b
  | _, _, 0, h => h
  | _, _, n + 1, h => add_cancel_r n (Nat.succ.inj h)

theorem cons_inj2 {a b : G} {l m : List G} (h : a :: l = b :: m) : a = b ∧ l = m :=
  ⟨(List.cons.inj h).1, (List.cons.inj h).2⟩

theorem st_s {σ τ : St} (h : σ = τ) : σ.s = τ.s := congrArg St.s h
theorem st_q {σ τ : St} (h : σ = τ) : σ.q = τ.q := congrArg St.q h
theorem st_m {σ τ : St} (h : σ = τ) : σ.m = τ.m := congrArg St.m h

theorem st_eq : ∀ {σ τ : St}, σ.s = τ.s → σ.q = τ.q → σ.m = τ.m → σ = τ
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h1, h2, h3 => by
    cases h1
    cases h2
    cases h3
    rfl

theorem comp_inj {c : G} {q q' : Pm} (h : Pm.comp (tau c) q = Pm.comp (tau c) q') : q = q' := by
  rw [← tau_tau c q, ← tau_tau c q', h]

/-- a pushed letter and a closed cube give different states -/
theorem push_pop {c c' : G} {q q' : Pm} {m m' : Nat} {s s' : List G} (b : G) (hc : q.ap b = c) (hc' : q'.ap b = c')
    (hs' : cf s' = true) (ht' : tt c' s' = true)
    (h : (⟨c :: s, q, m⟩ : St) = ⟨dr2 s', Pm.comp (tau c') q', m' + dl c' q'⟩) : False := by
  have hq : q = Pm.comp (tau c') q' := st_q h
  have hsx : c :: s = dr2 s' := st_s h
  have e1 : c = c' := by
    rw [← hc, hq, ap_comp, hc', tau_ap]
  have e := tt_pop ht'
  rw [e, ← hsx, ← e1] at hs'
  have k := cf_head hs'
  rw [tt_self] at k
  cases k

/-- **a letter acts one to one** on the states with a cube-free stack -/
theorem step_inj {σ τ : St} (b : G) (hσ : cf σ.s = true) (hτ : cf τ.s = true) (h : step σ b = step τ b) :
    σ = τ := by
  cases σ with
  | mk s q m =>
  cases τ with
  | mk s' q' m' =>
  change stepC (q.ap b) q m s = stepC (q'.ap b) q' m' s' at h
  cases h1 : tt (q.ap b) s with
  | false =>
    cases h2 : tt (q'.ap b) s' with
    | false =>
      rw [stepC_f h1, stepC_f h2] at h
      have hq := st_q h
      have hm := st_m h
      have hs := (cons_inj2 (st_s h)).2
      exact st_eq hs hq hm
    | true =>
      rw [stepC_f h1, stepC_t h2] at h
      exact (push_pop b rfl rfl hτ h2 h).elim
  | true =>
    cases h2 : tt (q'.ap b) s' with
    | false =>
      rw [stepC_t h1, stepC_f h2] at h
      exact (push_pop b rfl rfl hσ h1 h.symm).elim
    | true =>
      rw [stepC_t h1, stepC_t h2] at h
      have ec : q.ap b = q'.ap b := by
        have k := congrArg (fun t : St => t.q.ap b) h
        change (Pm.comp (tau (q.ap b)) q).ap b = (Pm.comp (tau (q'.ap b)) q').ap b at k
        rw [ap_comp, ap_comp, tau_ap, tau_ap] at k
        exact k
      have hq0 := st_q h
      change Pm.comp (tau (q.ap b)) q = Pm.comp (tau (q'.ap b)) q' at hq0
      rw [ec] at hq0
      have hq := comp_inj hq0
      have hm0 := st_m h
      change m + dl (q.ap b) q = m' + dl (q'.ap b) q' at hm0
      rw [ec, hq] at hm0
      have hm := add_cancel_r _ hm0
      have hs : s = s' := by
        rw [tt_pop h1, tt_pop h2, ec]
        exact congrArg (fun r => q'.ap b :: q'.ap b :: r) (st_s h)
      exact st_eq hs hq hm

/-- one letter cancels on the right -/
theorem qeq_cancel_last {u v : List G} (b : G) (h : QEq (u ++ [b]) (v ++ [b])) : QEq u v := by
  have e := qeq_iff_nf.1 h
  change run start (u ++ [b]) = run start (v ++ [b]) at e
  rw [run_app, run_app] at e
  exact qeq_iff_nf.2 (step_inj b (cf_nf u) (cf_nf v) e)

/-- **`Q6` is right cancellative**: a common string on the right cancels -/
theorem qeq_cancel_right : ∀ (w : List G) {u v : List G}, QEq (u ++ w) (v ++ w) → QEq u v
  | [], _, _, h => by rw [app_nil, app_nil] at h; exact h
  | b :: w, u, v, h => by
    have k : QEq (u ++ [b] ++ w) (v ++ [b] ++ w) := by
      rw [app_assoc, app_assoc]
      exact h
    exact qeq_cancel_last b (qeq_cancel_right w k)

/-! ## The reversal, and cancellation on the left -/

theorem rv_app : ∀ (a b : List G), rv (a ++ b) = rv b ++ rv a
  | [], b => (app_nil (rv b)).symm
  | g :: a, b => by
    show rv (a ++ b) ++ [g] = rv b ++ (rv a ++ [g])
    rw [rv_app a b, app_assoc]

theorem rv_rv : ∀ (a : List G), rv (rv a) = a
  | [] => rfl
  | g :: a => by
    show rv (rv a ++ [g]) = g :: a
    rw [rv_app, rv_rv a]
    rfl

theorem qrel_rv {L R : List G} (h : QRel L R) : QEq (rv L) (rv R) := by
  cases h with
  | cube a b => exact qbw [] [] a b
  | sq a b => exact qsq [] [] a b

/-- **the reversal keeps `Q6`**: the cube clauses read backwards are cube clauses, the squares are palindromes -/
theorem qeq_rv {u v : List G} (h : QEq u v) : QEq (rv u) (rv v) := by
  induction h with
  | refl _ => exact QEq.refl _
  | step s => cases s with
    | mk l r hr =>
      rw [rv_app, rv_app, rv_app, rv_app, ← app_assoc, ← app_assoc]
      exact qeq_right (rv l) (qeq_left (rv r) (qrel_rv hr))
  | symm _ ih => exact QEq.symm ih
  | trans _ _ ih1 ih2 => exact QEq.trans ih1 ih2

/-- **`Q6` is left cancellative** -/
theorem qeq_cancel_left (w : List G) {u v : List G} (h : QEq (w ++ u) (w ++ v)) : QEq u v := by
  have k := qeq_rv h
  rw [rv_app, rv_app] at k
  have k2 := qeq_rv (qeq_cancel_right (rv w) k)
  rw [rv_rv, rv_rv] at k2
  exact k2

/-! ## The count -/

theorem qrel_len {L R : List G} (h : QRel L R) : L.length = R.length := by
  cases h <;> rfl

/-- **the count is kept**: equal strings have one length -/
theorem qeq_len {u v : List G} (h : QEq u v) : u.length = v.length := by
  induction h with
  | refl _ => rfl
  | step s => cases s with
    | mk l r hr => rw [len_app, len_app, len_app, len_app, qrel_len hr]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Common multiples: every letter divides the square -/

/-- **`a . a^5 = x^6`** at every letter -/
theorem fifth (a : G) : QEq ([a] ++ [a, a, a, a, a]) x6 := by
  cases a
  · exact QEq.refl _
  · exact qsq [] [] .y .x
  · exact qsq [] [] .z .x

/-- the square commutes with every string -/
theorem x6_central1 (w : List G) : QEq (x6 ++ w) (w ++ x6) := by
  have h := x6_central 1 w
  change QEq (x6 ++ [] ++ w) (w ++ (x6 ++ [])) at h
  rw [app_nil] at h
  exact h

/-- the complement of a string: `a^5` for each letter, the last letter's first -/
def cpl : List G → List G
  | [] => []
  | a :: w => cpl w ++ [a, a, a, a, a]

/-- **a string times its complement is a power of the square**: `w . cpl w = x^(6 |w|)` -/
theorem cpl_right : ∀ (w : List G), QEq (w ++ cpl w) (x6p w.length)
  | [] => QEq.refl []
  | a :: w => by
    show QEq ([a] ++ w ++ (cpl w ++ [a, a, a, a, a])) (x6 ++ x6p w.length)
    have e1 : [a] ++ w ++ (cpl w ++ [a, a, a, a, a]) = [a] ++ (w ++ cpl w ++ [a, a, a, a, a]) := by
      rw [app_assoc [a] w, app_assoc w (cpl w)]
    have e2 : [a] ++ ([a, a, a, a, a] ++ x6p w.length) = [a] ++ [a, a, a, a, a] ++ x6p w.length :=
      (app_assoc _ _ _).symm
    rw [e1]
    refine QEq.trans (qeq_left [a] (qeq_right _ (cpl_right w))) ?_
    refine QEq.trans (qeq_left [a] (x6_central w.length [a, a, a, a, a])) ?_
    rw [e2]
    exact qeq_right _ (fifth a)

/-- **the complement times a string is a power of the square**: `cpl w . w = x^(6 |w|)` -/
theorem cpl_left : ∀ (w : List G), QEq (cpl w ++ w) (x6p w.length)
  | [] => QEq.refl []
  | a :: w => by
    show QEq (cpl w ++ [a, a, a, a, a] ++ ([a] ++ w)) (x6 ++ x6p w.length)
    have e1 : cpl w ++ [a, a, a, a, a] ++ ([a] ++ w) = cpl w ++ ([a, a, a, a, a] ++ [a] ++ w) := by
      rw [app_assoc (cpl w), ← app_assoc [a, a, a, a, a] [a] w]
    have e2 : cpl w ++ (w ++ x6) = cpl w ++ w ++ x6 := (app_assoc _ _ _).symm
    rw [e1]
    refine QEq.trans (qeq_left (cpl w) (qeq_right w (fifth a))) ?_
    refine QEq.trans (qeq_left (cpl w) (x6_central1 w)) ?_
    rw [e2]
    refine QEq.trans (qeq_right x6 (cpl_left w)) ?_
    exact qeq_of_eq (x6_comm w.length).symm

/-- **any two strings have a common right multiple**, a power of the square:
`u . (cpl u . x^(6|v|)) = v . (cpl v . x^(6|u|))` in `Q6` -/
theorem common_right (u v : List G) :
    QEq (u ++ (cpl u ++ x6p v.length)) (v ++ (cpl v ++ x6p u.length)) := by
  rw [← app_assoc, ← app_assoc]
  refine QEq.trans (qeq_right _ (cpl_right u)) ?_
  refine QEq.trans ?_ (QEq.symm (qeq_right _ (cpl_right v)))
  rw [← x6p_add, ← x6p_add, Nat.add_comm]
  exact QEq.refl _

/-- **any two strings have a common left multiple**, a power of the square:
`(x^(6|v|) . cpl u) . u = (x^(6|u|) . cpl v) . v` in `Q6` -/
theorem common_left (u v : List G) :
    QEq (x6p v.length ++ cpl u ++ u) (x6p u.length ++ cpl v ++ v) := by
  rw [app_assoc, app_assoc]
  refine QEq.trans (qeq_left _ (cpl_left u)) ?_
  refine QEq.trans ?_ (QEq.symm (qeq_left _ (cpl_left v)))
  rw [← x6p_add, ← x6p_add, Nat.add_comm]
  exact QEq.refl _

#print axioms G.tws_tws
#print axioms G.tws_self
#print axioms G.same_self
#print axioms G.eq_of_same
#print axioms ap_comp
#print axioms tau_ap
#print axioms tau_tau
#print axioms dl_dl
#print axioms perm_swap
#print axioms dl_swap
#print axioms ap_clause
#print axioms qeq_of_eq
#print axioms qfw
#print axioms qbw
#print axioms qsq
#print axioms assoc4
#print axioms qstep_left
#print axioms qstep_right
#print axioms qeq_left
#print axioms qeq_right
#print axioms qeq_app
#print axioms x6_pass
#print axioms x6p_pass
#print axioms x6_central
#print axioms x6_comm
#print axioms x6p_add
#print axioms cc_bw
#print axioms bw_pass
#print axioms cw_pass
#print axioms cc_m
#print axioms run_app
#print axioms stepC_t
#print axioms stepC_f
#print axioms tt_self
#print axioms tt_pop
#print axioms tt_cons
#print axioms and_l
#print axioms and_r
#print axioms not_t
#print axioms len_cons
#print axioms cf_head
#print axioms cf_tail
#print axioms cf_cons
#print axioms cf_step
#print axioms cf_run
#print axioms cf_nf
#print axioms ap_after
#print axioms step_t
#print axioms step_f
#print axioms run_cube
#print axioms run_sq
#print axioms run_rel
#print axioms run_step
#print axioms qeq_run
#print axioms rv_cons
#print axioms qeq_step
#print axioms qeq_run_nw
#print axioms qeq_nf
#print axioms qeq_iff_nf
#print axioms run_rv
#print axioms run_x6p
#print axioms run_bw
#print axioms nf_nw
#print axioms nw_inj
#print axioms add_cancel_r
#print axioms cons_inj2
#print axioms st_s
#print axioms st_q
#print axioms st_m
#print axioms st_eq
#print axioms comp_inj
#print axioms push_pop
#print axioms step_inj
#print axioms qeq_cancel_last
#print axioms qeq_cancel_right
#print axioms rv_app
#print axioms rv_rv
#print axioms qrel_rv
#print axioms qeq_rv
#print axioms qeq_cancel_left
#print axioms qrel_len
#print axioms qeq_len
#print axioms fifth
#print axioms x6_central1
#print axioms cpl_right
#print axioms cpl_left
#print axioms common_right
#print axioms common_left

end Tristar3.Bridge
