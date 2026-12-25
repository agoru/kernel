module

public import MetaPerm

/-! # Metatheorems: two closings of the Coxeter diagram at a leg, as models with the letters apart

**A metatheorem**. Two permutation models of the eleven lines with no count (`MetaPerm`), read with Lean's core library:
statements about the rules, never a step of a derivation (the header of `MetaLines`).

`C2` is the group of the six exchanges modulo the sixth power and `xx w ~ zz w`, the closing of the bond `∞` at `2`,
of order 18, in its regular action (`c2F`, `c2B`, `c2T`). `G2` is the group of the six exchanges modulo the sixth power
and `xx zzzz xx w ~ zz xxxxxx w`, the closing of the bond of two arms at a host at `2`, `G0[2]`, of order 576, acting
faithfully on the 96 cosets of the cycle of `x` (`g2F`, `g2B`, `g2T`). The orders, the faithful action and the letters,
written by their cycles, were computed with the coset enumeration of `tests/cosets.py`,
and every statement below is checked here on the written letters. Each holds the eleven lines (`c2_lines`,
`g2_lines`), keeps the letters apart (`c2_apart`, `g2_apart`) and holds its closing at every word (`SqXZ`, `c2_sq`;
`ArmsXZ`, `g2_arms`), so no collapse rule takes either closing to a tie of two letters (`c2_no_collapse`,
`g2_no_collapse`). In `G2`, `x` has order six (`g2_x6`), and `b = x³` with the three arms `a_j = x^(2j) y³ x^(6-2j)`,
`j = 0, 1, 2`, each written out by its cycles and read off its word (`qw`; `g2b`, `g2a0`, `g2a1`, `g2a2`; `g2b_word`,
`g2a0_word`, `g2a1_word`, `g2a2_word`), meet the Coxeter relations of `D4`, `b` the centre node:
`b² = a_j² = (b a_j)³ = (a_i a_j)² = 1` (`g2_d4`), with `b a_j` and `a_i a_j` not the identity (`g2_d4_exact`).

The statements `_no_collapse` say that a collapse rule does not exist (`NoCollapse`), a statement about every
derivation over the lines; the relations are about the group the letters generate in the model.
-/

@[expose] public section

namespace Tristar3.Meta

/-- a string of letters read as one permutation, the first applied first -/
def qw {n : Nat} (F B T : Perm n) : List L3 → Perm n
  | [] => Perm.one n
  | a :: l => (a.q F B T).comp (qw F B T l)

/-- the closing `xx w ~ zz w`, at every word `w` -/
def SqXZ (s t : Tm) : Prop := ∃ w : Tm, s = pre [(.T, .T)] w ∧ t = pre [(.B, .B)] w

/-- the closing `xx zzzz xx w ~ zz xxxxxx w`, at every word `w` -/
def ArmsXZ (s t : Tm) : Prop :=
  ∃ w : Tm, s = pre [(.T, .T), (.B, .B), (.B, .B), (.T, .T)] w ∧ t = pre [(.B, .B), (.T, .T), (.T, .T), (.T, .T)] w

/-- the letter `y` of `C2`, by its cycles on the points `0, ..., 17` -/
def c2F : Perm 18 := Perm.ofCycles 18
  [[0, 14, 13, 5, 6, 7], [1, 17, 15, 4, 3, 2], [8, 11, 16, 12, 9, 10]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `z` of `C2`, by its cycles on the points `0, ..., 17` -/
def c2B : Perm 18 := Perm.ofCycles 18
  [[0, 15, 13, 3, 6, 1], [2, 11, 17, 12, 4, 10], [5, 8, 7, 16, 14, 9]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `x` of `C2`, by its cycles on the points `0, ..., 17` -/
def c2T : Perm 18 := Perm.ofCycles 18
  [[0, 12, 13, 10, 6, 11], [1, 16, 15, 9, 3, 8], [2, 7, 17, 14, 4, 5]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `C2` holds the eleven lines -/
theorem c2_lines : Lines (@qtri 18) c2F c2B c2T qtie :=
  qperm_lines c2F c2B c2T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `C2` keeps the three letters apart -/
theorem c2_apart : (qtie c2F c2B → False) ∧ (qtie c2F c2T → False) ∧ (qtie c2B c2T → False) := by
  decide +kernel

/-- `C2` keeps every two distinct letters apart -/
theorem c2_letters (a b : L3) (hab : a ≠ b) :
    qtie (a.tm.ev qtri c2F c2B c2T (fun _ => c2T)) (b.tm.ev qtri c2F c2B c2T (fun _ => c2T)) → False := by
  cases a <;> cases b <;> first | exact absurd rfl hab | decide +kernel

/-- the letter `y` of `G2`, by its cycles on the points `0, ..., 95` -/
def g2F : Perm 96 := Perm.ofCycles 96
  [[0, 9, 17, 5, 6, 7], [1, 32, 33, 4, 3, 2], [8, 60, 63, 25, 44, 41], [10, 34, 28, 18, 16, 51], [12, 55, 48, 22, 21, 20], [13, 40, 52, 31, 30, 29], [14, 56, 49], [15, 24, 73, 35, 54, 58], [19, 42], [23, 27, 81, 38, 37, 36], [26, 75, 76, 53, 47, 39], [43, 93, 61, 57, 74, 45], [46, 90], [50, 72, 78], [59, 83, 86, 80, 85, 66], [62, 79, 68, 64, 94, 87], [65, 67, 84, 70, 69, 91], [71, 77, 95, 88, 89, 82]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `z` of `G2`, by its cycles on the points `0, ..., 95` -/
def g2B : Perm 96 := Perm.ofCycles 96
  [[0, 3, 18, 11, 12, 1], [2, 37, 45, 19, 24, 23], [4, 34, 35, 17, 14, 31], [6, 57, 48, 32, 40, 49], [7, 22, 42, 10, 9, 8], [13, 44, 70, 28, 27, 26], [15, 21, 50, 51, 43, 29], [16, 47, 20], [25, 33], [30, 76, 38, 55, 64, 63], [36, 89, 91, 46, 79, 71], [39, 85, 68, 74, 77, 78], [41, 54, 90, 61, 60, 59], [52, 67, 87], [53, 72, 88, 73, 69, 86], [56, 62, 58, 75, 93, 65], [66, 94, 92, 84, 83, 82], [80, 81]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `x` of `G2`, by its cycles on the points `0, ..., 95` -/
def g2T : Perm 96 := Perm.ofCycles 96
  [[1, 16, 15, 7, 14, 13], [2, 8], [3, 30, 49, 9, 43, 20], [4, 5, 32, 10, 11, 22], [6, 25, 17, 12, 19, 18], [21, 62, 41, 40, 39, 23], [24, 46, 45, 44, 80, 63], [26, 72, 71, 58, 67, 66], [27, 61, 42, 54, 38, 33], [28, 57, 52, 35, 55, 50], [29, 69, 68], [31, 60, 65, 51, 37, 53], [34, 75, 48], [36, 59], [47, 74, 70, 56, 64, 73], [76, 83, 87, 93, 89, 78], [77, 84, 90, 94, 88, 81], [79, 92, 91, 85, 95, 86]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `G2` holds the eleven lines -/
theorem g2_lines : Lines (@qtri 96) g2F g2B g2T qtie :=
  qperm_lines g2F g2B g2T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `G2` keeps the three letters apart -/
theorem g2_apart : (qtie g2F g2B → False) ∧ (qtie g2F g2T → False) ∧ (qtie g2B g2T → False) := by
  decide +kernel

/-- `G2` keeps every two distinct letters apart -/
theorem g2_letters (a b : L3) (hab : a ≠ b) :
    qtie (a.tm.ev qtri g2F g2B g2T (fun _ => g2T)) (b.tm.ev qtri g2F g2B g2T (fun _ => g2T)) → False := by
  cases a <;> cases b <;> first | exact absurd rfl hab | decide +kernel

/-- `C2` holds `xx w ~ zz w` at every word -/
theorem c2_sq : Holds (@qtri 18) c2F c2B c2T qtie SqXZ := fun s t h ρ =>
  match h with
  | ⟨w, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of c2F c2B c2T ρ w _ _ (by decide +kernel)

/-- no collapse rule takes `xx w ~ zz w` to a tie of two letters -/
theorem c2_no_collapse : NoCollapse SqXZ := fun a b hab =>
  not_implies c2_lines c2_sq (fun _ => c2T) (c2_letters a b hab)

/-- `G2` holds `xx zzzz xx w ~ zz xxxxxx w` at every word -/
theorem g2_arms : Holds (@qtri 96) g2F g2B g2T qtie ArmsXZ := fun s t h ρ =>
  match h with
  | ⟨w, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of g2F g2B g2T ρ w _ _ (by decide +kernel)

/-- no collapse rule takes `xx zzzz xx w ~ zz xxxxxx w` to a tie of two letters -/
theorem g2_no_collapse : NoCollapse ArmsXZ := fun a b hab =>
  not_implies g2_lines g2_arms (fun _ => g2T) (g2_letters a b hab)

/-- in `G2`, `x` has order six: `x⁶` is the identity, and `x²` and `x³` are not -/
theorem g2_x6 : (∀ i, i < 96 → (qw g2F g2B g2T [.T, .T, .T, .T, .T, .T]).f i = i) ∧
    ((∀ i, i < 96 → (qw g2F g2B g2T [.T, .T]).f i = i) → False) ∧
    ((∀ i, i < 96 → (qw g2F g2B g2T [.T, .T, .T]).f i = i) → False) := by
  decide +kernel

/-- the element `b` of `G2`, by its cycles -/
def g2b : Perm 96 := Perm.ofCycles 96
  [[1, 7], [2, 8], [3, 9], [4, 10], [5, 11], [6, 12], [13, 15], [14, 16], [17, 18], [19, 25], [20, 49], [21, 40], [22, 32], [23, 41], [24, 44], [26, 58], [27, 54], [28, 35], [30, 43], [31, 51], [33, 42], [36, 59], [37, 60], [38, 61], [39, 62], [45, 63], [46, 80], [47, 56], [50, 52], [53, 65], [55, 57], [64, 74], [66, 71], [67, 72], [70, 73], [76, 93], [77, 94], [78, 87], [79, 85], [81, 90], [83, 89], [84, 88], [86, 91], [92, 95]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `g2b` is the word `x x x` read in `G2` -/
theorem g2b_word : ∀ i, i < 96 → (qw g2F g2B g2T [.T, .T, .T]).f i = g2b.f i := by
  decide +kernel

/-- the element `a_0` of `G2`, by its cycles -/
def g2a0 : Perm 96 := Perm.ofCycles 96
  [[0, 5], [1, 4], [2, 33], [3, 32], [6, 9], [7, 17], [8, 25], [10, 18], [12, 22], [13, 31], [15, 35], [16, 34], [19, 42], [20, 48], [21, 55], [23, 38], [24, 54], [26, 53], [27, 37], [28, 51], [29, 52], [30, 40], [36, 81], [39, 76], [41, 63], [43, 57], [44, 60], [45, 61], [46, 90], [47, 75], [58, 73], [59, 80], [62, 64], [65, 70], [66, 86], [67, 69], [68, 87], [71, 88], [74, 93], [77, 89], [79, 94], [82, 95], [83, 85], [84, 91]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `g2a0` is the word `y y y` read in `G2` -/
theorem g2a0_word : ∀ i, i < 96 → (qw g2F g2B g2T [.F, .F, .F]).f i = g2a0.f i := by
  decide +kernel

/-- the element `a_1` of `G2`, by its cycles -/
def g2a1 : Perm 96 := Perm.ofCycles 96
  [[0, 22], [1, 57], [2, 54], [4, 43], [5, 12], [6, 16], [7, 37], [8, 18], [9, 34], [10, 25], [11, 14], [13, 75], [17, 27], [19, 30], [20, 62], [21, 44], [23, 70], [24, 33], [26, 90], [28, 69], [29, 76], [31, 47], [36, 94], [38, 65], [39, 52], [40, 42], [41, 89], [45, 59], [46, 53], [48, 64], [49, 50], [51, 67], [55, 60], [56, 72], [58, 85], [61, 80], [63, 77], [68, 71], [73, 83], [78, 92], [79, 81], [82, 91], [84, 95], [87, 88]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `g2a1` is the word `x x y y y x x x x` read in `G2` -/
theorem g2a1_word : ∀ i, i < 96 → (qw g2F g2B g2T [.T, .T, .F, .F, .F, .T, .T, .T, .T]).f i = g2a1.f i := by
  decide +kernel

/-- the element `a_2` of `G2`, by its cycles -/
def g2a2 : Perm 96 := Perm.ofCycles 96
  [[0, 10], [2, 61], [3, 35], [5, 18], [6, 38], [7, 48], [8, 12], [9, 23], [11, 49], [13, 19], [14, 50], [15, 32], [16, 65], [17, 20], [21, 87], [22, 25], [24, 59], [26, 29], [27, 62], [28, 41], [30, 75], [31, 42], [33, 45], [34, 70], [36, 84], [37, 64], [39, 46], [40, 47], [44, 88], [51, 63], [52, 53], [54, 80], [55, 68], [56, 78], [60, 71], [66, 74], [67, 77], [69, 89], [72, 92], [76, 90], [79, 82], [81, 91], [86, 93], [94, 95]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- `g2a2` is the word `x x x x y y y x x` read in `G2` -/
theorem g2a2_word : ∀ i, i < 96 → (qw g2F g2B g2T [.T, .T, .T, .T, .F, .F, .F, .T, .T]).f i = g2a2.f i := by
  decide +kernel

/-- in `G2`, `b = x³` and the arms `a_j = x^(2j) y³ x^(6-2j)` meet the Coxeter relations of `D4`, `b` the centre
node: `b²`, `a_j²`, `(b a_j)³` and `(a_i a_j)²` are the identity -/
theorem g2_d4 :
    (∀ i, i < 96 → ((g2b).comp g2b).f i = i) ∧
    (∀ i, i < 96 → ((g2a0).comp g2a0).f i = i) ∧
    (∀ i, i < 96 → ((g2a1).comp g2a1).f i = i) ∧
    (∀ i, i < 96 → ((g2a2).comp g2a2).f i = i) ∧
    (∀ i, i < 96 → ((((((g2b).comp g2a0).comp g2b).comp g2a0).comp g2b).comp g2a0).f i = i) ∧
    (∀ i, i < 96 → ((((((g2b).comp g2a1).comp g2b).comp g2a1).comp g2b).comp g2a1).f i = i) ∧
    (∀ i, i < 96 → ((((((g2b).comp g2a2).comp g2b).comp g2a2).comp g2b).comp g2a2).f i = i) ∧
    (∀ i, i < 96 → ((((g2a0).comp g2a1).comp g2a0).comp g2a1).f i = i) ∧
    (∀ i, i < 96 → ((((g2a0).comp g2a2).comp g2a0).comp g2a2).f i = i) ∧
    (∀ i, i < 96 → ((((g2a1).comp g2a2).comp g2a1).comp g2a2).f i = i) := by
  decide +kernel

/-- in `G2`, `b a_j` and `a_i a_j` are not the identity, so the orders in `g2_d4` are exact -/
theorem g2_d4_exact :
    ((∀ i, i < 96 → ((g2b).comp g2a0).f i = i) → False) ∧
    ((∀ i, i < 96 → ((g2b).comp g2a1).f i = i) → False) ∧
    ((∀ i, i < 96 → ((g2b).comp g2a2).f i = i) → False) ∧
    ((∀ i, i < 96 → ((g2a0).comp g2a1).f i = i) → False) ∧
    ((∀ i, i < 96 → ((g2a0).comp g2a2).f i = i) → False) ∧
    ((∀ i, i < 96 → ((g2a1).comp g2a2).f i = i) → False) := by
  decide +kernel

#print axioms c2_lines
#print axioms c2_apart
#print axioms c2_letters
#print axioms g2_lines
#print axioms g2_apart
#print axioms g2_letters
#print axioms c2_sq
#print axioms c2_no_collapse
#print axioms g2_arms
#print axioms g2_no_collapse
#print axioms g2_x6
#print axioms g2b_word
#print axioms g2a0_word
#print axioms g2a1_word
#print axioms g2a2_word
#print axioms g2_d4
#print axioms g2_d4_exact

end Tristar3.Meta
