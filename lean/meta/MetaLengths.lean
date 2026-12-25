module

public import MetaPerm

/-! # Metatheorems: congruences across two lengths, in `S3` and in the heap beside the length modulo 10

**A metatheorem**. Two permutation models of the eleven lines with no count (`MetaPerm`), read with Lean's core
library: statements about the rules, never a step of a derivation (the header of `MetaLines`).

`S3` reads the letters `x`, `y`, `z` (`T`, `F`, `B`) as the transpositions `(1 2)`, `(0 2)`, `(0 1)` of the points
`0, 1, 2` and the act as the product of its three places, with no length. It holds the eleven lines (`s3_lines`) and keeps
the letters apart (`s3_apart`). Every word is tied to the one letter that is its value, at every reading of its word
variables by letters (`s3_value`); a doubled letter is a neutral, `[a a w] ~ w` (`s3_neutral`), and a letter's cube is
the letter, `[a a a] ~ a` (`s3_idem`). So the separations of the initial model, that tied words have the same length,
have no collapse form: no collapse rule takes the whole family of the neutrals, or of the cubes, to a tie of two
letters (`s3_neutral_no_collapse`, `s3_idem_no_collapse`).

`H10`, the heap beside the length modulo 10, reads each letter as its transposition on the points `0, 1, 2` and one step
of the rotation of the ten points `3, ..., 12`, the length modulo 10. It holds the eleven lines (`h10_lines`) and keeps
the letters apart (`h10_apart`); it ties `x⁵` and `x¹⁵`, the images under `s5` of `x` and `x x x`, and keeps `x` and
`x x x` apart (`h10_split`). So three statements: the length split, that two tied powers of one letter have the same
length, fails in a model of the lines (`h10_lines`, `h10_split`), so it does not follow from them; the pull across two
lengths is no derived rule: no derived rule takes `x⁵ ~ x¹⁵` to `x ~ x x x` (`h10_pull`); and `x⁵ ~ x¹⁵` has no collapse
form: no derived rule takes it to a tie of two letters (`h10_split_no_collapse`).

Each says that a derived rule does not exist (`Implies`, `NoCollapse`), a statement about every derivation over the
lines.
-/

@[expose] public section

namespace Tristar3.Meta

/-- `y` of `S3`, the transposition `(0 2)` -/
def s3F : Perm 3 := Perm.ofCycles 3 [[0, 2]] (by decide) (by decide) (by decide) (by decide)
/-- `z` of `S3`, the transposition `(0 1)` -/
def s3B : Perm 3 := Perm.ofCycles 3 [[0, 1]] (by decide) (by decide) (by decide) (by decide)
/-- `x` of `S3`, the transposition `(1 2)` -/
def s3T : Perm 3 := Perm.ofCycles 3 [[1, 2]] (by decide) (by decide) (by decide) (by decide)

/-- a letter of `S3` -/
def L3.s3 : L3 → Perm 3
  | .F => s3F
  | .B => s3B
  | .T => s3T

/-- a word read in `S3` -/
abbrev es3 (ρ : Nat → Perm 3) (t : Tm) : Perm 3 := t.ev qtri s3F s3B s3T ρ

/-- the letter of a word read in `S3` -/
theorem es3_letter (ρ : Nat → Perm 3) (a : L3) : es3 ρ a.tm = a.s3 := by cases a <;> rfl

/-- `S3` holds the eleven lines -/
theorem s3_lines : Lines (@qtri 3) s3F s3B s3T qtie :=
  qperm_lines s3F s3B s3T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `S3` keeps the three letters apart -/
theorem s3_apart : (qtie s3F s3B → False) ∧ (qtie s3F s3T → False) ∧ (qtie s3B s3T → False) := by decide

/-- in a permutation model with no count the tie is carried by the three places at once -/
theorem qtie_tri {n : Nat} {a a' b b' c c' : Perm n} (ha : qtie a a') (hb : qtie b b') (hc : qtie c c') :
    qtie (qtri a b c) (qtri a' b' c') := fun i hi => by
  show c.f (b.f (a.f i)) = c'.f (b'.f (a'.f i))
  rw [ha i hi, hb _ (a'.f_lt i hi), hc _ (b'.f_lt _ (a'.f_lt i hi))]

/-- the product of three letters of `S3` is a letter -/
def L3.val (a b c : L3) : L3 :=
  match a, b, c with
  | .F, .F, .F => .F | .F, .F, .B => .B | .F, .F, .T => .T
  | .F, .B, .F => .T | .F, .B, .B => .F | .F, .B, .T => .B
  | .F, .T, .F => .B | .F, .T, .B => .T | .F, .T, .T => .F
  | .B, .F, .F => .B | .B, .F, .B => .T | .B, .F, .T => .F
  | .B, .B, .F => .F | .B, .B, .B => .B | .B, .B, .T => .T
  | .B, .T, .F => .T | .B, .T, .B => .F | .B, .T, .T => .B
  | .T, .F, .F => .T | .T, .F, .B => .F | .T, .F, .T => .B
  | .T, .B, .F => .B | .T, .B, .B => .T | .T, .B, .T => .F
  | .T, .T, .F => .F | .T, .T, .B => .B | .T, .T, .T => .T

/-- the product of three letters of `S3` is the letter `L3.val` -/
theorem s3_val (a b c : L3) : qtie (qtri a.s3 b.s3 c.s3) (L3.val a b c).s3 := by
  cases a <;> cases b <;> cases c <;> decide

/-- every word read in `S3`, its word variables read as letters, is tied to a letter -/
theorem s3_value (ρ : Nat → Perm 3) (hρ : ∀ n, ∃ a : L3, qtie (ρ n) a.s3) :
    ∀ t : Tm, ∃ a : L3, qtie (es3 ρ t) a.s3
  | .F => ⟨.F, fun _ _ => rfl⟩
  | .B => ⟨.B, fun _ _ => rfl⟩
  | .T => ⟨.T, fun _ _ => rfl⟩
  | .v n => hρ n
  | .tri p q r =>
    match s3_value ρ hρ p, s3_value ρ hρ q, s3_value ρ hρ r with
    | ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩ =>
      ⟨L3.val a b c, fun i hi => (qtie_tri ha hb hc i hi).trans (s3_val a b c i hi)⟩

/-- the neutrals: a doubled letter in front of a word, `[a a w] ~ w` -/
def Neutral (s t : Tm) : Prop := ∃ (a : L3) (w : Tm), s = .tri a.tm a.tm w ∧ t = w

/-- the cubes: a letter's cube is the letter, `[a a a] ~ a` -/
def Idem (s t : Tm) : Prop := ∃ a : L3, s = .tri a.tm a.tm a.tm ∧ t = a.tm

/-- a letter of `S3` is its own inverse -/
theorem s3_sq (a : L3) : ∀ i, i < 3 → a.s3.f (a.s3.f i) = i := by cases a <;> decide

/-- in `S3` a doubled letter is a neutral, at every word -/
theorem s3_neutral : Holds (@qtri 3) s3F s3B s3T qtie Neutral := fun s t h ρ =>
  match h with
  | ⟨a, w, hs, ht⟩ => by
    rw [hs, ht]
    intro i hi
    show (es3 ρ w).f ((es3 ρ a.tm).f ((es3 ρ a.tm).f i)) = (es3 ρ w).f i
    rw [es3_letter, s3_sq a i hi]

/-- in `S3` a letter's cube is the letter -/
theorem s3_idem : Holds (@qtri 3) s3F s3B s3T qtie Idem := fun s t h ρ =>
  match h with
  | ⟨a, hs, ht⟩ => by
    rw [hs, ht]
    intro i hi
    show (es3 ρ a.tm).f ((es3 ρ a.tm).f ((es3 ρ a.tm).f i)) = (es3 ρ a.tm).f i
    rw [es3_letter, s3_sq a i hi]

/-- `S3` keeps every two distinct letters apart -/
theorem s3_letters (a b : L3) (hab : a ≠ b) : qtie (es3 (fun _ => s3T) a.tm) (es3 (fun _ => s3T) b.tm) → False := by
  cases a <;> cases b <;> first | exact absurd rfl hab | decide

/-- no collapse rule takes the whole family of the neutrals to a tie of two letters -/
theorem s3_neutral_no_collapse : NoCollapse Neutral := fun a b hab =>
  not_implies s3_lines s3_neutral (fun _ => s3T) (s3_letters a b hab)

/-- no collapse rule takes the whole family of the cubes to a tie of two letters -/
theorem s3_idem_no_collapse : NoCollapse Idem := fun a b hab =>
  not_implies s3_lines s3_idem (fun _ => s3T) (s3_letters a b hab)

/-- `y` of `H10`: the transposition `(0 2)` and one step of the ten points `3, ..., 12` -/
def h10F : Perm 13 := Perm.ofCycles 13 [[0, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]]
  (by decide) (by decide) (by decide) (by decide)
/-- `z` of `H10` -/
def h10B : Perm 13 := Perm.ofCycles 13 [[0, 1], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]]
  (by decide) (by decide) (by decide) (by decide)
/-- `x` of `H10` -/
def h10T : Perm 13 := Perm.ofCycles 13 [[1, 2], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12]]
  (by decide) (by decide) (by decide) (by decide)

/-- a letter of `H10` -/
def L3.h10 : L3 → Perm 13
  | .F => h10F
  | .B => h10B
  | .T => h10T

/-- a word read in `H10`, its word variables at `x` -/
abbrev eh (t : Tm) : Perm 13 := t.ev qtri h10F h10B h10T (fun _ => h10T)

/-- `H10` holds the eleven lines -/
theorem h10_lines : Lines (@qtri 13) h10F h10B h10T qtie :=
  qperm_lines h10F h10B h10T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `H10` keeps the three letters apart -/
theorem h10_apart : (qtie h10F h10B → False) ∧ (qtie h10F h10T → False) ∧ (qtie h10B h10T → False) := by decide

/-- `x x x` -/
def xxx : Tm := .tri .T .T .T

/-- `H10` ties `x⁵` and `x¹⁵`, the images under `s5` of `x` and `x x x`, and keeps `x` and `x x x` apart -/
theorem h10_split : qtie (eh Tm.T.s5) (eh xxx.s5) ∧ (qtie (eh .T) (eh xxx) → False) := by decide

/-- `H10` keeps every two distinct letters apart -/
theorem h10_letters (a b : L3) (hab : a ≠ b) : qtie (eh a.tm) (eh b.tm) → False := by
  cases a <;> cases b <;> first | exact absurd rfl hab | decide

/-- in `H10` the tie `x⁵ ~ x¹⁵` holds at every reading -/
theorem h10_pair : Holds (@qtri 13) h10F h10B h10T qtie (Pair Tm.T.s5 xxx.s5) := fun s t h ρ => by
  rw [h.1, h.2]; exact h10_split.1

/-- the pull across two lengths: no derived rule takes `x⁵ ~ x¹⁵` to `x ~ x x x` -/
theorem h10_pull : Implies (Pair Tm.T.s5 xxx.s5) .T xxx → False :=
  not_implies h10_lines h10_pair (fun _ => h10T) h10_split.2

/-- no collapse rule takes `x⁵ ~ x¹⁵` to a tie of two letters -/
theorem h10_split_no_collapse (a b : L3) (hab : a ≠ b) : Implies (Pair Tm.T.s5 xxx.s5) a.tm b.tm → False :=
  not_implies h10_lines h10_pair (fun _ => h10T) (h10_letters a b hab)

#print axioms es3_letter
#print axioms s3_lines
#print axioms s3_apart
#print axioms qtie_tri
#print axioms s3_val
#print axioms s3_value
#print axioms s3_sq
#print axioms s3_neutral
#print axioms s3_idem
#print axioms s3_letters
#print axioms s3_neutral_no_collapse
#print axioms s3_idem_no_collapse
#print axioms h10_lines
#print axioms h10_apart
#print axioms h10_split
#print axioms h10_letters
#print axioms h10_pair
#print axioms h10_pull
#print axioms h10_split_no_collapse

end Tristar3.Meta
