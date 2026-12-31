module

public import MetaCox

/-! # Metatheorems: the four lines of `G0⁺/F4`, read in the model `C2`

**A metatheorem**. Statements about the model `C2` of `MetaCox`, the group of the six exchanges modulo the sixth power
and `xx w ~ zz w`, of order 18 in its regular action, read with Lean's core library: never a step of a derivation (the
header of `MetaLines`).

`C2` is `G0/F4` (its order computed with the coset enumeration of `tests/cosets.py`), and its part of even length is
`G0⁺/F4`, two cyclic groups of order three. With `t = x³y³` and `c = x²` (`tW`, `cW`), a string read in `C2` as one
permutation (`c2w`, `qw` of `MetaCox`): `t` and `c` have order three and commute, and `t`, `c`, `t c`, `t² c` lie on
the four different lines, the subgroups of order three (`four_lines`). A level writes each letter as its `k`-th power
(`lvlW`), a constant level each letter as one word (`cstW`, here `x`); a level kills a string when the string it
writes fixes every point of `C2` (`c2fix`). The cube level kills `c` and none of `t`, `t c`, `t² c` (`cube_level`);
the constant level `x` kills `t` and none of `c`, `t c`, `t² c` (`const_level`); `s5` fixes `t`, takes `c` to `c²`,
and takes `t c` to `(t² c)²` and `t² c` to `(t c)²`, so it keeps the lines of `t` and of `c` and exchanges the two
diagonals (`s5_lines`).
-/

@[expose] public section

namespace Tristar3.Meta

/-- a string read in `C2` -/
def c2w (w : List L3) : Perm 18 := qw c2F c2B c2T w

/-- `t = x³y³` -/
def tW : List L3 := [.T, .T, .T, .F, .F, .F]

/-- `c = x²` -/
def cW : List L3 := [.T, .T]

/-- the permutation fixes every point -/
def c2fix {n : Nat} (p : Perm n) : Prop := ∀ i, i < n → p.f i = i

instance {n : Nat} (p : Perm n) : Decidable (c2fix p) := inferInstanceAs (Decidable (∀ i, i < n → p.f i = i))

/-- the level `s_k`: each letter written as its `k`-th power -/
def lvlW (k : Nat) (w : List L3) : List L3 := w.flatMap (fun a => List.replicate k a)

/-- a constant level: each letter written as the word `u` -/
def cstW (u w : List L3) : List L3 := w.flatMap (fun _ => u)

/-- `t` and `c` have order three and commute, and `t`, `c`, `t c`, `t² c` lie on four different lines -/
theorem four_lines :
    c2fix (c2w (tW ++ tW ++ tW)) ∧ c2fix (c2w (cW ++ cW ++ cW)) ∧
    (c2fix (c2w tW) → False) ∧ (c2fix (c2w cW) → False) ∧
    qtie (c2w (tW ++ cW)) (c2w (cW ++ tW)) ∧
    (qtie (c2w tW) (c2w cW) → False) ∧ (qtie (c2w tW) (c2w (cW ++ cW)) → False) ∧
    (qtie (c2w tW) (c2w (tW ++ cW)) → False) ∧ (qtie (c2w tW) (c2w (tW ++ cW ++ tW ++ cW)) → False) ∧
    (qtie (c2w tW) (c2w (tW ++ tW ++ cW)) → False) ∧
    (qtie (c2w tW) (c2w (tW ++ tW ++ cW ++ tW ++ tW ++ cW)) → False) ∧
    (qtie (c2w cW) (c2w (tW ++ cW)) → False) ∧ (qtie (c2w cW) (c2w (tW ++ cW ++ tW ++ cW)) → False) ∧
    (qtie (c2w cW) (c2w (tW ++ tW ++ cW)) → False) ∧
    (qtie (c2w cW) (c2w (tW ++ tW ++ cW ++ tW ++ tW ++ cW)) → False) ∧
    (qtie (c2w (tW ++ cW)) (c2w (tW ++ tW ++ cW)) → False) ∧
    (qtie (c2w (tW ++ cW)) (c2w (tW ++ tW ++ cW ++ tW ++ tW ++ cW)) → False) := by
  decide +kernel

/-- the cube level kills `c` and none of `t`, `t c`, `t² c` -/
theorem cube_level :
    c2fix (c2w (lvlW 3 cW)) ∧ (c2fix (c2w (lvlW 3 tW)) → False) ∧
    (c2fix (c2w (lvlW 3 (tW ++ cW))) → False) ∧
    (c2fix (c2w (lvlW 3 (tW ++ tW ++ cW))) → False) := by
  decide +kernel

/-- the constant level `x` kills `t` and none of `c`, `t c`, `t² c` -/
theorem const_level :
    c2fix (c2w (cstW [.T] tW)) ∧ (c2fix (c2w (cstW [.T] cW)) → False) ∧
    (c2fix (c2w (cstW [.T] (tW ++ cW))) → False) ∧
    (c2fix (c2w (cstW [.T] (tW ++ tW ++ cW))) → False) := by
  decide +kernel

/-- `s5` fixes `t`, takes `c` to `c²`, `t c` to `(t² c)²` and `t² c` to `(t c)²`: it keeps the lines of `t` and `c`
and exchanges the two diagonals -/
theorem s5_lines :
    qtie (c2w (lvlW 5 tW)) (c2w tW) ∧ qtie (c2w (lvlW 5 cW)) (c2w (cW ++ cW)) ∧
    qtie (c2w (lvlW 5 (tW ++ cW))) (c2w (tW ++ tW ++ cW ++ tW ++ tW ++ cW)) ∧
    qtie (c2w (lvlW 5 (tW ++ tW ++ cW))) (c2w (tW ++ cW ++ tW ++ cW)) := by
  decide +kernel

#print axioms four_lines
#print axioms cube_level
#print axioms const_level
#print axioms s5_lines

end Tristar3.Meta
