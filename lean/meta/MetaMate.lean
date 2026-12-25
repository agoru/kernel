module

public import MetaPerm

/-! # Metatheorems: (G*) does not give (P162), in a quotient of order 162

**A metatheorem**. A permutation model of the eleven lines with no count (`MetaPerm`), on 27 points, read with Lean's
core library: statements about the rules, never a step of a derivation (the header of `MetaLines`).

The model `Mt` is the group of the six exchanges modulo the sixth power and the commutation of squares (G*),
`x²y² = y²x²` at every two letters, of order 162: the quotient of that group by its normal subgroup of index 162
other than the second derived subgroup. It acts on the 27 cosets of the cycle of `x`; its order and its letters `mtF`,
`mtB`, `mtT`, written by their cycles, were computed with the coset enumeration of `tests/cosets.py`, and every statement below is checked here on the written letters. It holds the eleven lines
(`mate_lines`), keeps the letters apart (`mate_apart`), and holds the whole family of (G*), `x²y² w ~ y²x² w` at every
relabelling and every word `w` (`mate_gstar`); (P162), `R x² R x⁴ w ~ x² R x⁴ R w` with `R = x³y³`, fails there at
every two distinct letters and every word (`mate_p162`). So no derived rule takes the family of (G*) to (P162)
(`gstar_not_p162`), the converse of `p162_not_gstar` (`MetaTower`, in `m162`): neither of the two gives the other.

Each says that a derived rule does not exist (`Implies`), a statement about every derivation over the lines.
-/

@[expose] public section

namespace Tristar3.Meta

/-- the letter `y` of `Mt`, by its cycles on the points `0, ..., 26` -/
def mtF : Perm 27 := Perm.ofCycles 27 [[0, 13, 14, 3, 4, 5], [1, 2], [6, 21, 9, 16, 23, 19], [8, 25, 24, 18, 17, 12], [10, 20], [15, 22]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `Mt`, by its cycles on the points `0, ..., 26` -/
def mtB : Perm 27 := Perm.ofCycles 27 [[0, 15, 16, 7, 8, 1], [2, 24, 11, 14, 20, 19], [4, 26, 21, 22, 17, 10], [5, 6], [12, 23], [13, 18]]
  (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `Mt`, by its cycles on the points `0, ..., 26` -/
def mtT : Perm 27 := Perm.ofCycles 27 [[1, 12, 11, 5, 10, 9], [2, 3, 22, 6, 7, 18], [4, 8], [13, 26, 23, 15, 25, 20], [14, 16], [21, 24]]
  (by decide) (by decide) (by decide) (by decide)

/-- `Mt` holds the eleven lines -/
theorem mate_lines : Lines (@qtri 27) mtF mtB mtT qtie :=
  qperm_lines mtF mtB mtT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `Mt` keeps the three letters apart -/
theorem mate_apart : (qtie mtF mtB → False) ∧ (qtie mtF mtT → False) ∧ (qtie mtB mtT → False) := by decide

/-- in `Mt` the strings of (G*) have one permutation, at every two letters -/
theorem mate_gs (x y : L3) : ∀ i, i < 27 → (qcv mtF mtB mtT (gsl x y)).f i = (qcv mtF mtB mtT (gsr x y)).f i := by
  cases x <;> cases y <;> decide

/-- `Mt` holds the whole family of (G*) -/
theorem mate_gstar : Holds (@qtri 27) mtF mtB mtT qtie Gstar := fun s t h ρ =>
  match h with
  | ⟨x, y, w, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of mtF mtB mtT ρ w (gsl x y) (gsr x y) (mate_gs x y)

/-- in `Mt` the strings of (P162) have two permutations, at every two distinct letters -/
theorem mate_p162 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 27 → (qcv mtF mtB mtT (p162l x y)).f i = (qcv mtF mtB mtT (p162r x y)).f i) → False := by
  cases x <;> cases y <;> first | exact absurd rfl hxy | decide

/-- no derived rule takes the whole family of (G*) to (P162), at any two distinct letters and any word -/
theorem gstar_not_p162 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies Gstar (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  not_implies mate_lines mate_gstar (fun _ => mtT)
    (fun h => mate_p162 x' y' h' (qtie_pre_cancel mtF mtB mtT (fun _ => mtT) w _ _ h))

#print axioms mate_lines
#print axioms mate_apart
#print axioms mate_gs
#print axioms mate_gstar
#print axioms mate_p162
#print axioms gstar_not_p162

end Tristar3.Meta
