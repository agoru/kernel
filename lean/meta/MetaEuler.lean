module

public import MetaPerm

/-! # Metatheorems: the closure of `(tc)^m` gives no (P162), at the members `m = 4, 5, 6, 7, 9`

**A metatheorem**. Five permutation models of the eleven lines with no count (`MetaPerm`), read with Lean's core
library: statements about the rules, never a step of a derivation (the header of `MetaLines`).

With `t = x³y³` the turn and `c = x²` the host step, `tc = x³y³x²` (`tcl`). The ties `(tc)^m w ~ w`, at every two
distinct letters `x y` and every word `w`, hold the normal closure `N_m` of `(tc)^m`, read in a model with no count,
where `x⁶` is one, and its images under the relabellings; the string `tc` written `n + 1` times, that string written
`k + 1` times, gives the same for `(tc)^((n+1)(k+1))` (`lrep`, `TCm n k`). (P162),
`R x² R x⁴ w ~ x² R x⁴ R w` with `R = t` (`MetaTower`), says, with `x⁶` one, that `t` and `c t c⁻¹` commute; both
have length `0` modulo six, so they lie in `G₀'`, the kernel of the length modulo six, and where (P162) fails, their
commutator is a member of `G₀''` that the model keeps apart from one.

The model `eu<m>` is a subgroup of `PGL(2, q)` acting on the `q + 1` points of the projective line over `F_q`, the point
`u` for `0 ≤ u < q` and the point at infinity as `q`: its letter `x` is the map `u ↦ (3u - 3)/u` and `y` the map
`u ↦ (au + b)/(cu + d)` of the matrix `((a, b), (c, d))` written beside it, both of order six, and `z` is `x³ y x³`.
The letters are written by their cycles, and every statement below is checked here on them: each model holds the
eleven lines (`eu<m>_lines`), keeps the letters apart (`eu<m>_apart`), has each letter's sixth power fixing every
point, so it is a quotient of `G₀` (`eu<m>_x6`), has `(tc)^m` fixing every point at every two distinct letters
(`eu<m>_tc`), and has two permutations for the strings of (P162) at every two distinct letters (`eu<m>_p162`).

| model | `q` | points | `y` |
|---|---|---|---|
| `eu4` | 7 | 8 | `((1, 1), (6, 2))` |
| `eu5` | 5 | 6 | `((0, 2), (1, 3))` |
| `eu6` | 11 | 12 | `((2, 4), (8, 1))` |
| `eu7` | 13 | 14 | `((2, 10), (9, 1))` |
| `eu9` | 19 | 20 | `((0, 1), (16, 3))` |

So no derived rule takes the ties `(tc)^(m(k+1)) w ~ w` to (P162), at any `k`, at any two distinct letters and any word
(`tc<m>_not_p162`): `G₀''` is not in `N_(m(k+1))` for `m = 4, 5, 6, 7, 9`. Every `m` from `4` to `10` is a multiple of
one of them. And no chain ties the two sides of (P162) (`p162_no_chain`, in `eu5`).

Each says that a derived rule does not exist (`Implies`), a statement about every derivation over the lines.
-/

@[expose] public section

namespace Tristar3.Meta

/-- `tc = x³y³x²`, the turn and the host step, at the letters `x y`, two at a time -/
def tcl (x y : L3) : List (L3 × L3) := [(x, x), (x, y), (y, y), (x, x)]

/-- the string `l` written `k + 1` times -/
def lrep : Nat → List (L3 × L3) → List (L3 × L3)
  | 0, l => l
  | k + 1, l => l ++ lrep k l

/-- the ties `(tc)^((n+1)(k+1)) w ~ w`, the string `tc` written `n + 1` times and that string `k + 1` times, at every
two distinct letters `x y` and every word `w`: in a model with no count they hold the normal closure of
`(tc)^((n+1)(k+1))` -/
def TCm (n k : Nat) (s t : Tm) : Prop :=
  ∃ (x y : L3) (w : Tm), x ≠ y ∧ s = pre (lrep k (lrep n (tcl x y))) w ∧ t = w

/-- two strings one after the other read at a point: the first, then the second -/
theorem qcv_append {n : Nat} (F B T : Perm n) (l₂ : List (L3 × L3)) :
    ∀ (l₁ : List (L3 × L3)) (i : Nat), (qcv F B T (l₁ ++ l₂)).f i = (qcv F B T l₂).f ((qcv F B T l₁).f i)
  | [], _ => rfl
  | (_, _) :: l₁, _ => qcv_append F B T l₂ l₁ _

/-- a string that fixes every point fixes every point written `k + 1` times -/
theorem qcv_lrep {n : Nat} (F B T : Perm n) (l : List (L3 × L3)) (h : ∀ i, i < n → (qcv F B T l).f i = i) :
    ∀ (k i : Nat), i < n → (qcv F B T (lrep k l)).f i = i
  | 0, i, hi => h i hi
  | k + 1, i, hi => by
    show (qcv F B T (l ++ lrep k l)).f i = i
    rw [qcv_append, h i hi, qcv_lrep F B T l h k i hi]

/-- a model where `(tc)^(m+1)` fixes every point, at every two distinct letters, holds the ties
`(tc)^((m+1)(k+1)) w ~ w` -/
theorem tc_holds {n : Nat} (F B T : Perm n) (m : Nat)
    (htc : ∀ x y : L3, x ≠ y → ∀ i, i < n → (qcv F B T (lrep m (tcl x y))).f i = i) (k : Nat) :
    Holds (@qtri n) F B T qtie (TCm m k) := fun s t h ρ =>
  match h with
  | ⟨x, y, w, hxy, hs, ht⟩ => by
    rw [hs, ht]
    exact fun i hi => by rw [qpre_f, qcv_lrep F B T _ (htc x y hxy) k i hi]

/-- a model of the lines where `(tc)^(m+1)` fixes every point and (P162) fails, at every two distinct letters: no
derived rule takes the ties `(tc)^((m+1)(k+1)) w ~ w` to (P162) -/
theorem tc_not_p162 {n : Nat} (F B T : Perm n) (m : Nat) (hl : Lines (@qtri n) F B T qtie)
    (htc : ∀ x y : L3, x ≠ y → ∀ i, i < n → (qcv F B T (lrep m (tcl x y))).f i = i)
    (hp : ∀ x y : L3, x ≠ y →
      (∀ i, i < n → (qcv F B T (p162l x y)).f i = (qcv F B T (p162r x y)).f i) → False)
    (k : Nat) (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies (TCm m k) (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  not_implies hl (tc_holds F B T m htc k) (fun _ => T)
    (fun h => hp x' y' h' (qtie_pre_cancel F B T (fun _ => T) w _ _ h))

/-- the letter `y` of `eu4`, in `PGL(2, 7)`, by its cycles on the points `0, ..., 7` -/
def eu4F : Perm 8 := Perm.ofCycles 8 [[0, 4, 1, 2, 7, 6]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `eu4`, in `PGL(2, 7)`, by its cycles on the points `0, ..., 7` -/
def eu4B : Perm 8 := Perm.ofCycles 8 [[0, 5, 6, 2, 4, 3]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `eu4`, in `PGL(2, 7)`, by its cycles on the points `0, ..., 7` -/
def eu4T : Perm 8 := Perm.ofCycles 8 [[0, 7, 3, 2, 5, 1]]
  (by decide) (by decide) (by decide) (by decide)

/-- `eu4` holds the eleven lines -/
theorem eu4_lines : Lines (@qtri 8) eu4F eu4B eu4T qtie :=
  qperm_lines eu4F eu4B eu4T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `eu4` keeps the three letters apart -/
theorem eu4_apart : (qtie eu4F eu4B → False) ∧ (qtie eu4F eu4T → False) ∧ (qtie eu4B eu4T → False) := by
  decide

/-- in `eu4` the sixth power of each letter fixes every point -/
theorem eu4_x6 (a : L3) : ∀ i, i < 8 → (qcv eu4F eu4B eu4T [(a, a), (a, a), (a, a)]).f i = i := by
  cases a <;> decide

/-- in `eu4`, `(tc)^4` fixes every point, at every two distinct letters -/
theorem eu4_tc (x y : L3) (hxy : x ≠ y) : ∀ i, i < 8 → (qcv eu4F eu4B eu4T (lrep 3 (tcl x y))).f i = i := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- in `eu4` the strings of (P162) have two permutations, at every two distinct letters -/
theorem eu4_p162 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 8 → (qcv eu4F eu4B eu4T (p162l x y)).f i = (qcv eu4F eu4B eu4T (p162r x y)).f i) → False := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- no derived rule takes the ties `(tc)^(4(k+1)) w ~ w` to (P162), at any two distinct letters and any word -/
theorem tc4_not_p162 (k : Nat) (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies (TCm 3 k) (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  tc_not_p162 eu4F eu4B eu4T 3 eu4_lines eu4_tc eu4_p162 k x' y' h' w

/-- the letter `y` of `eu5`, in `PGL(2, 5)`, by its cycles on the points `0, ..., 5` -/
def eu5F : Perm 6 := Perm.ofCycles 6 [[0, 4, 1, 3, 2, 5]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `eu5`, in `PGL(2, 5)`, by its cycles on the points `0, ..., 5` -/
def eu5B : Perm 6 := Perm.ofCycles 6 [[0, 4, 2, 5, 3, 1]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `eu5`, in `PGL(2, 5)`, by its cycles on the points `0, ..., 5` -/
def eu5T : Perm 6 := Perm.ofCycles 6 [[0, 5, 3, 2, 4, 1]]
  (by decide) (by decide) (by decide) (by decide)

/-- `eu5` holds the eleven lines -/
theorem eu5_lines : Lines (@qtri 6) eu5F eu5B eu5T qtie :=
  qperm_lines eu5F eu5B eu5T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `eu5` keeps the three letters apart -/
theorem eu5_apart : (qtie eu5F eu5B → False) ∧ (qtie eu5F eu5T → False) ∧ (qtie eu5B eu5T → False) := by
  decide

/-- in `eu5` the sixth power of each letter fixes every point -/
theorem eu5_x6 (a : L3) : ∀ i, i < 6 → (qcv eu5F eu5B eu5T [(a, a), (a, a), (a, a)]).f i = i := by
  cases a <;> decide

/-- in `eu5`, `(tc)^5` fixes every point, at every two distinct letters -/
theorem eu5_tc (x y : L3) (hxy : x ≠ y) : ∀ i, i < 6 → (qcv eu5F eu5B eu5T (lrep 4 (tcl x y))).f i = i := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- in `eu5` the strings of (P162) have two permutations, at every two distinct letters -/
theorem eu5_p162 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 6 → (qcv eu5F eu5B eu5T (p162l x y)).f i = (qcv eu5F eu5B eu5T (p162r x y)).f i) → False := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- no derived rule takes the ties `(tc)^(5(k+1)) w ~ w` to (P162), at any two distinct letters and any word -/
theorem tc5_not_p162 (k : Nat) (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies (TCm 4 k) (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  tc_not_p162 eu5F eu5B eu5T 4 eu5_lines eu5_tc eu5_p162 k x' y' h' w

/-- the letter `y` of `eu6`, in `PGL(2, 11)`, by its cycles on the points `0, ..., 11` -/
def eu6F : Perm 12 := Perm.ofCycles 12 [[0, 4, 11, 3, 7, 9], [1, 8, 2, 5, 10, 6]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `eu6`, in `PGL(2, 11)`, by its cycles on the points `0, ..., 11` -/
def eu6B : Perm 12 := Perm.ofCycles 12 [[0, 6, 4, 5, 3, 9], [1, 11, 8, 2, 10, 7]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `eu6`, in `PGL(2, 11)`, by its cycles on the points `0, ..., 11` -/
def eu6T : Perm 12 := Perm.ofCycles 12 [[0, 11, 3, 2, 7, 1], [4, 5, 9, 10, 6, 8]]
  (by decide) (by decide) (by decide) (by decide)

/-- `eu6` holds the eleven lines -/
theorem eu6_lines : Lines (@qtri 12) eu6F eu6B eu6T qtie :=
  qperm_lines eu6F eu6B eu6T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `eu6` keeps the three letters apart -/
theorem eu6_apart : (qtie eu6F eu6B → False) ∧ (qtie eu6F eu6T → False) ∧ (qtie eu6B eu6T → False) := by
  decide

/-- in `eu6` the sixth power of each letter fixes every point -/
theorem eu6_x6 (a : L3) : ∀ i, i < 12 → (qcv eu6F eu6B eu6T [(a, a), (a, a), (a, a)]).f i = i := by
  cases a <;> decide

/-- in `eu6`, `(tc)^6` fixes every point, at every two distinct letters -/
theorem eu6_tc (x y : L3) (hxy : x ≠ y) : ∀ i, i < 12 → (qcv eu6F eu6B eu6T (lrep 5 (tcl x y))).f i = i := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- in `eu6` the strings of (P162) have two permutations, at every two distinct letters -/
theorem eu6_p162 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 12 → (qcv eu6F eu6B eu6T (p162l x y)).f i = (qcv eu6F eu6B eu6T (p162r x y)).f i) → False := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- no derived rule takes the ties `(tc)^(6(k+1)) w ~ w` to (P162), at any two distinct letters and any word -/
theorem tc6_not_p162 (k : Nat) (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies (TCm 5 k) (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  tc_not_p162 eu6F eu6B eu6T 5 eu6_lines eu6_tc eu6_p162 k x' y' h' w

/-- the letter `y` of `eu7`, in `PGL(2, 13)`, by its cycles on the points `0, ..., 13` -/
def eu7F : Perm 14 := Perm.ofCycles 14 [[0, 10, 13, 6, 3, 8], [1, 9, 7, 2, 11, 5]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `eu7`, in `PGL(2, 13)`, by its cycles on the points `0, ..., 13` -/
def eu7B : Perm 14 := Perm.ofCycles 14 [[0, 11, 5, 3, 4, 12], [1, 13, 2, 6, 8, 10]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `eu7`, in `PGL(2, 13)`, by its cycles on the points `0, ..., 13` -/
def eu7T : Perm 14 := Perm.ofCycles 14 [[0, 13, 3, 2, 8, 1], [4, 12, 6, 9, 7, 10]]
  (by decide) (by decide) (by decide) (by decide)

/-- `eu7` holds the eleven lines -/
theorem eu7_lines : Lines (@qtri 14) eu7F eu7B eu7T qtie :=
  qperm_lines eu7F eu7B eu7T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `eu7` keeps the three letters apart -/
theorem eu7_apart : (qtie eu7F eu7B → False) ∧ (qtie eu7F eu7T → False) ∧ (qtie eu7B eu7T → False) := by
  decide

/-- in `eu7` the sixth power of each letter fixes every point -/
theorem eu7_x6 (a : L3) : ∀ i, i < 14 → (qcv eu7F eu7B eu7T [(a, a), (a, a), (a, a)]).f i = i := by
  cases a <;> decide

/-- in `eu7`, `(tc)^7` fixes every point, at every two distinct letters -/
theorem eu7_tc (x y : L3) (hxy : x ≠ y) : ∀ i, i < 14 → (qcv eu7F eu7B eu7T (lrep 6 (tcl x y))).f i = i := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- in `eu7` the strings of (P162) have two permutations, at every two distinct letters -/
theorem eu7_p162 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 14 → (qcv eu7F eu7B eu7T (p162l x y)).f i = (qcv eu7F eu7B eu7T (p162r x y)).f i) → False := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- no derived rule takes the ties `(tc)^(7(k+1)) w ~ w` to (P162), at any two distinct letters and any word -/
theorem tc7_not_p162 (k : Nat) (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies (TCm 6 k) (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  tc_not_p162 eu7F eu7B eu7T 6 eu7_lines eu7_tc eu7_p162 k x' y' h' w

/-- the letter `y` of `eu9`, in `PGL(2, 19)`, by its cycles on the points `0, ..., 19` -/
def eu9F : Perm 20 := Perm.ofCycles 20 [[0, 13, 10, 7, 1, 19], [2, 6, 5, 11, 12, 4], [8, 9, 15, 14, 18, 16]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `eu9`, in `PGL(2, 19)`, by its cycles on the points `0, ..., 19` -/
def eu9B : Perm 20 := Perm.ofCycles 20 [[0, 14, 4, 19, 15, 5], [2, 13, 7, 10, 3, 11], [6, 17, 8, 16, 9, 12]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `eu9`, in `PGL(2, 19)`, by its cycles on the points `0, ..., 19` -/
def eu9T : Perm 20 := Perm.ofCycles 20 [[0, 19, 3, 2, 11, 1], [4, 7, 8, 5, 10, 16], [6, 12, 17, 14, 15, 18]]
  (by decide) (by decide) (by decide) (by decide)

/-- `eu9` holds the eleven lines -/
theorem eu9_lines : Lines (@qtri 20) eu9F eu9B eu9T qtie :=
  qperm_lines eu9F eu9B eu9T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `eu9` keeps the three letters apart -/
theorem eu9_apart : (qtie eu9F eu9B → False) ∧ (qtie eu9F eu9T → False) ∧ (qtie eu9B eu9T → False) := by
  decide

/-- in `eu9` the sixth power of each letter fixes every point -/
theorem eu9_x6 (a : L3) : ∀ i, i < 20 → (qcv eu9F eu9B eu9T [(a, a), (a, a), (a, a)]).f i = i := by
  cases a <;> decide

/-- in `eu9`, `(tc)^9` fixes every point, at every two distinct letters -/
theorem eu9_tc (x y : L3) (hxy : x ≠ y) : ∀ i, i < 20 → (qcv eu9F eu9B eu9T (lrep 8 (tcl x y))).f i = i := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- in `eu9` the strings of (P162) have two permutations, at every two distinct letters -/
theorem eu9_p162 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 20 → (qcv eu9F eu9B eu9T (p162l x y)).f i = (qcv eu9F eu9B eu9T (p162r x y)).f i) → False := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide +kernel

/-- no derived rule takes the ties `(tc)^(9(k+1)) w ~ w` to (P162), at any two distinct letters and any word -/
theorem tc9_not_p162 (k : Nat) (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies (TCm 8 k) (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  tc_not_p162 eu9F eu9B eu9T 8 eu9_lines eu9_tc eu9_p162 k x' y' h' w

/-- no chain ties the two sides of (P162), at any two distinct letters and any word: they are apart in `eu5` -/
theorem p162_no_chain (x y : L3) (hxy : x ≠ y) (w : Tm) : Chain (pre (p162l x y) w) (pre (p162r x y) w) → False :=
  not_chain eu5_lines (fun _ => eu5T)
    (fun h => eu5_p162 x y hxy (qtie_pre_cancel eu5F eu5B eu5T (fun _ => eu5T) w _ _ h))

#print axioms qcv_append
#print axioms qcv_lrep
#print axioms tc_holds
#print axioms tc_not_p162
#print axioms eu4_lines
#print axioms eu4_apart
#print axioms eu4_x6
#print axioms eu4_tc
#print axioms eu4_p162
#print axioms tc4_not_p162
#print axioms eu5_lines
#print axioms eu5_apart
#print axioms eu5_x6
#print axioms eu5_tc
#print axioms eu5_p162
#print axioms tc5_not_p162
#print axioms eu6_lines
#print axioms eu6_apart
#print axioms eu6_x6
#print axioms eu6_tc
#print axioms eu6_p162
#print axioms tc6_not_p162
#print axioms eu7_lines
#print axioms eu7_apart
#print axioms eu7_x6
#print axioms eu7_tc
#print axioms eu7_p162
#print axioms tc7_not_p162
#print axioms eu9_lines
#print axioms eu9_apart
#print axioms eu9_x6
#print axioms eu9_tc
#print axioms eu9_p162
#print axioms tc9_not_p162
#print axioms p162_no_chain

end Tristar3.Meta
