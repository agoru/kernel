module

public import MetaThetaP
public import MetaLengths

/-! # Metatheorems: the residue of the fixed role, and the order of the even screw on the Gray graph

**A metatheorem**. Two permutation models of the eleven lines with no count (`MetaPerm`), read with Lean's core library:
statements about the rules, never a step of a derivation (the header of `MetaLines`).

`P9` is the group of the exchanges modulo the sixth power and (P54), `x²y²z² w ~ L w`, of order 54, acting on the 9
cosets of the cycle of `x` (`e9F`, `e9B`, `e9T`). It holds the eleven lines (`e9_lines`) with the letters apart
(`e9_apart`), and the whole family of (P54), at every three distinct letters and every word (`e9_p54s`, `e9_p54`). In
it `a^k b a^(6-k)` and `a⁶ c` are apart at `k = 1` and `k = 5`, for every three distinct letters `a, b, c` (`conj7`,
`lc7`, `e9_roles`), so no chain ties them (`roles3_no_chain`). `S3` (`MetaLengths`) ties them, with its letters apart,
so they have no collapse form (`s3_roles`, `roles3_no_collapse`). At `k = 3` the tie is the exchange at the pivot `a`,
read at `a³`. At `k = 0, 2, 4` the tie identifies two letters, read in the group (computed), so its form is a collapse
rule and it is not stated here. So the conjugate of a letter by a power of another is the third letter at residue
three; at residues one and five no chain says so, and at the even residues the computation shows a collapse.

`P27` is the group of the exchanges modulo the sixth power and (P162), of order 162, the layout of the Gray graph, on
the 27 cosets of the cycle of `x` (`e27F`, `e27B`, `e27T`). It holds the eleven lines (`e27_lines`) with the letters
apart (`e27_apart`) and the whole family of (P162) (`e27_p162s`, `e27_p162`). With `c = x²` and `t = R = x³y³`, the even
screw `c t` has order nine there: `(c t)⁹` is the identity and `(c t)³` is not (`ct3`, `x24`, `e27_ct9`, `e27_ct3`).
So no derived rule takes the family of (P162) to `(c t)³ w ~ x²⁴ w`, at any word `w` (`p162_not_ct3`). `P9`, the
layout of the Pappus graph, holds `(c t)³ w ~ x²⁴ w` at every word with its letters apart, so that family has no
collapse form (`CT3`, `e9_ct3`, `ct3_no_collapse`).

The orders and the letters, written by their cycles, were computed with the coset enumeration of
`tests/cosets.py`, and every statement below is checked here on the written letters. The
statements `_no_chain` and `p162_not_ct3` are about every derivation over the lines, and `_no_collapse` say that a
collapse rule does not exist.
-/

@[expose] public section

namespace Tristar3.Meta

/-- `a^k b a^(6-k)`, a string of seven letters -/
def conj7 (k : Nat) (a b : L3) : List L3 := List.replicate k a ++ b :: List.replicate (6 - k) a

/-- `a⁶ c`, a string of seven letters -/
def lc7 (a c : L3) : List L3 := List.replicate 6 a ++ [c]

/-- `(c t)³ = (x² x³y³)³`, two letters at a time -/
def ct3 : List (L3 × L3) :=
  [(.T, .T), (.T, .T), (.T, .F), (.F, .F), (.T, .T), (.T, .T), (.T, .F), (.F, .F), (.T, .T), (.T, .T), (.T, .F), (.F, .F)]

/-- `x²⁴`, two letters at a time -/
def x24 : List (L3 × L3) := List.replicate 12 (.T, .T)

/-- `(c t)³ w ~ x²⁴ w`, at every word `w` -/
def CT3 (s t : Tm) : Prop := ∃ w : Tm, s = pre ct3 w ∧ t = pre x24 w

/-- the letter `y` of `P9`, by its cycles on the points `0, ..., 8` -/
def e9F : Perm 9 := Perm.ofCycles 9
  [[0, 6, 8, 3, 4, 5], [1, 2]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `P9`, by its cycles on the points `0, ..., 8` -/
def e9B : Perm 9 := Perm.ofCycles 9
  [[0, 2, 4, 7, 8, 1], [5, 6]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `P9`, by its cycles on the points `0, ..., 8` -/
def e9T : Perm 9 := Perm.ofCycles 9
  [[1, 6, 7, 5, 2, 3], [4, 8]]
  (by decide) (by decide) (by decide) (by decide)

/-- `P9` holds the eleven lines -/
theorem e9_lines : Lines (@qtri 9) e9F e9B e9T qtie :=
  qperm_lines e9F e9B e9T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `P9` keeps the three letters apart -/
theorem e9_apart : (qtie e9F e9B → False) ∧ (qtie e9F e9T → False) ∧ (qtie e9B e9T → False) := by
  decide

/-- in `P9` the strings of (P54) have one permutation, at every three distinct letters -/
theorem e9_p54s (x y z : L3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ i, i < 9 → (qcv e9F e9B e9T (p54l x y z)).f i = (qcv e9F e9B e9T (p54r x)).f i := by
  cases x <;> cases y <;> cases z <;>
    first
      | exact absurd rfl hxy
      | exact absurd rfl hxz
      | exact absurd rfl hyz
      | decide

/-- `P9` holds the whole family of (P54) -/
theorem e9_p54 : Holds (@qtri 9) e9F e9B e9T qtie P54 := fun s t h ρ =>
  match h with
  | ⟨x, y, z, w, hxy, hxz, hyz, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of e9F e9B e9T ρ w (p54l x y z) (p54r x) (e9_p54s x y z hxy hxz hyz)

/-- the letter `y` of `P27`, by its cycles on the points `0, ..., 26` -/
def e27F : Perm 27 := Perm.ofCycles 27
  [[0, 16, 17, 5, 6, 7], [1, 14, 19, 4, 3, 2], [8, 21, 13, 26, 23, 25], [9, 20, 10, 12, 22, 18], [15, 24]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `P27`, by its cycles on the points `0, ..., 26` -/
def e27B : Perm 27 := Perm.ofCycles 27
  [[0, 14, 18, 11, 12, 1], [2, 26, 15, 21, 19, 20], [3, 25, 4, 6, 24, 17], [7, 16, 23, 10, 9, 8], [13, 22]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `P27`, by its cycles on the points `0, ..., 26` -/
def e27T : Perm 27 := Perm.ofCycles 27
  [[1, 16, 15, 7, 14, 13], [2, 22, 19, 8, 24, 23], [3, 10, 11, 9, 4, 5], [6, 21, 18, 12, 26, 17], [20, 25]]
  (by decide) (by decide) (by decide) (by decide)

/-- `P27` holds the eleven lines -/
theorem e27_lines : Lines (@qtri 27) e27F e27B e27T qtie :=
  qperm_lines e27F e27B e27T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `P27` keeps the three letters apart -/
theorem e27_apart : (qtie e27F e27B → False) ∧ (qtie e27F e27T → False) ∧ (qtie e27B e27T → False) := by
  decide

/-- in `P9`, `a b a⁵` and `a⁵ b a` are each apart from `a⁶ c`, for every three distinct letters -/
theorem e9_roles (a b c : L3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (qtie ((wstr (conj7 1 a b)).ev qtri e9F e9B e9T (fun _ => e9T)) ((wstr (lc7 a c)).ev qtri e9F e9B e9T (fun _ => e9T)) →
      False) ∧
    (qtie ((wstr (conj7 5 a b)).ev qtri e9F e9B e9T (fun _ => e9T)) ((wstr (lc7 a c)).ev qtri e9F e9B e9T (fun _ => e9T)) →
      False) := by
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide

/-- no chain ties `a b a⁵`, nor `a⁵ b a`, to `a⁶ c`, for any three distinct letters `a, b, c` -/
theorem roles3_no_chain (a b c : L3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Chain (wstr (conj7 1 a b)) (wstr (lc7 a c)) → False) ∧ (Chain (wstr (conj7 5 a b)) (wstr (lc7 a c)) → False) :=
  ⟨not_chain e9_lines (fun _ => e9T) (e9_roles a b c hab hac hbc).1,
    not_chain e9_lines (fun _ => e9T) (e9_roles a b c hab hac hbc).2⟩

/-- in `S3`, `a b a⁵` and `a⁵ b a` are each tied to `a⁶ c`, for every three distinct letters -/
theorem s3_roles (a b c : L3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    qtie (es3 (fun _ => s3T) (wstr (conj7 1 a b))) (es3 (fun _ => s3T) (wstr (lc7 a c))) ∧
    qtie (es3 (fun _ => s3T) (wstr (conj7 5 a b))) (es3 (fun _ => s3T) (wstr (lc7 a c))) := by
  cases a <;> cases b <;> cases c <;> first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide

/-- no collapse rule takes `a b a⁵ ~ a⁶ c`, nor `a⁵ b a ~ a⁶ c`, to a tie of two letters -/
theorem roles3_no_collapse (a b c : L3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    NoCollapse (Pair (wstr (conj7 1 a b)) (wstr (lc7 a c))) ∧ NoCollapse (Pair (wstr (conj7 5 a b)) (wstr (lc7 a c))) :=
  ⟨fun d e hde => not_implies s3_lines
      (fun s t h ρ => by
        rw [h.1, h.2, wstr_ev s3F s3B s3T ρ (fun _ => s3T), wstr_ev s3F s3B s3T ρ (fun _ => s3T)]
        exact (s3_roles a b c hab hac hbc).1)
      (fun _ => s3T) (s3_letters d e hde),
    fun d e hde => not_implies s3_lines
      (fun s t h ρ => by
        rw [h.1, h.2, wstr_ev s3F s3B s3T ρ (fun _ => s3T), wstr_ev s3F s3B s3T ρ (fun _ => s3T)]
        exact (s3_roles a b c hab hac hbc).2)
      (fun _ => s3T) (s3_letters d e hde)⟩

/-- in `P27` the strings of (P162) have one permutation, at every two letters -/
theorem e27_p162s (x y : L3) :
    ∀ i, i < 27 → (qcv e27F e27B e27T (p162l x y)).f i = (qcv e27F e27B e27T (p162r x y)).f i := by
  cases x <;> cases y <;> decide

/-- `P27` holds the whole family of (P162) -/
theorem e27_p162 : Holds (@qtri 27) e27F e27B e27T qtie P162 := fun s t h ρ =>
  match h with
  | ⟨x, y, w, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of e27F e27B e27T ρ w (p162l x y) (p162r x y) (e27_p162s x y)

/-- in `P27`, `(c t)⁹` is the identity -/
theorem e27_ct9 : ∀ i, i < 27 → (qcv e27F e27B e27T (ct3 ++ ct3 ++ ct3)).f i = i := by
  decide +kernel

/-- in `P27`, `(c t)³` and `x²⁴` have two permutations -/
theorem e27_ct3 : (∀ i, i < 27 → (qcv e27F e27B e27T ct3).f i = (qcv e27F e27B e27T x24).f i) → False := by
  decide

/-- no derived rule takes the whole family of (P162) to `(c t)³ w ~ x²⁴ w`, at any word `w` -/
theorem p162_not_ct3 (w : Tm) : Implies P162 (pre ct3 w) (pre x24 w) → False :=
  not_implies e27_lines e27_p162 (fun _ => e27T)
    (fun h => e27_ct3 (qtie_pre_cancel e27F e27B e27T (fun _ => e27T) w _ _ h))

/-- `P9` holds `(c t)³ w ~ x²⁴ w` at every word -/
theorem e9_ct3 : Holds (@qtri 9) e9F e9B e9T qtie CT3 := fun s t h ρ =>
  match h with
  | ⟨w, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of e9F e9B e9T ρ w ct3 x24 (by decide)

/-- `P9` keeps every two distinct letters apart -/
theorem e9_letters (a b : L3) (hab : a ≠ b) :
    qtie (a.tm.ev qtri e9F e9B e9T (fun _ => e9T)) (b.tm.ev qtri e9F e9B e9T (fun _ => e9T)) → False := by
  cases a <;> cases b <;> first | exact absurd rfl hab | decide

/-- no collapse rule takes `(c t)³ w ~ x²⁴ w`, at every word, to a tie of two letters -/
theorem ct3_no_collapse : NoCollapse CT3 := fun a b hab =>
  not_implies e9_lines e9_ct3 (fun _ => e9T) (e9_letters a b hab)

#print axioms e9_lines
#print axioms e9_apart
#print axioms e9_p54s
#print axioms e9_p54
#print axioms e27_lines
#print axioms e27_apart
#print axioms e9_roles
#print axioms roles3_no_chain
#print axioms s3_roles
#print axioms roles3_no_collapse
#print axioms e9_ct3
#print axioms e9_letters
#print axioms ct3_no_collapse
#print axioms e27_p162s
#print axioms e27_p162
#print axioms e27_ct9
#print axioms e27_ct3
#print axioms p162_not_ct3

end Tristar3.Meta
