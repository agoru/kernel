module

public import Q6Count

/-!
# Bridge: the number of elements of `Q6` of each length

**A bridge**: this file is not a kernel file. `num n` is the sequence `0, 3, 9, 27, 75, 207, ...` with
`num (n + 2) = 2 num (n + 1) + 2 num n + 3`, whose closed form is `((1 + √3)^(n+1) + (1 - √3)^(n+1)) / 2 - 1`.

* `ncls_num`: the count of `Q6Count` satisfies this recurrence from the length one on.
* `q6_number`: **`Q6` has `num n` elements of length `n`, at every `n ≥ 1`**: `num n` strings of `n` letters, no two
  equal in `Q6`, to one of which every string of `n` letters is equal.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-- the number of elements of length `n ≥ 1` -/
def num : Nat → Nat
  | 0 => 0
  | 1 => 3
  | n + 2 => 2 * num (n + 1) + 2 * num n + 3

theorem three_dbl (a : Nat) : 3 * (2 * a) = 2 * (3 * a) := by
  rw [Nat.succ_mul 2 (2 * a), Nat.succ_mul 2 a, Nat.mul_add]

theorem three_two (a b : Nat) : 3 * (2 * a + 2 * b) = 2 * (3 * a) + 2 * (3 * b) := by
  rw [Nat.mul_add, three_dbl, three_dbl]

theorem cfc_three (n : Nat) : cfc (n + 1) = 3 * hh n := by
  show hh n + hh n + hh n = 3 * hh n
  rw [← Nat.two_mul, Nat.succ_mul 2]

theorem hh_two (n : Nat) : hh (n + 2) = 2 * hh (n + 1) + 2 * hh n := by
  rw [Nat.two_mul, Nat.two_mul]
  rfl

theorem cfc_rec (n : Nat) : cfc (n + 3) = 2 * cfc (n + 2) + 2 * cfc (n + 1) := by
  rw [cfc_three, cfc_three, cfc_three, hh_two, three_two]

theorem hic_rec : ∀ n : Nat, hic (n + 3) = 2 * hic (n + 2) + 2 * hic (n + 1) + 3
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    show 3 * cfc (n + 3) + hic (n + 3) = 2 * (3 * cfc (n + 2) + hic (n + 2)) + 2 * (3 * cfc (n + 1) + hic (n + 1)) + 3
    rw [cfc_rec, three_two, Nat.mul_add 2 (3 * cfc (n + 2)), Nat.mul_add 2 (3 * cfc (n + 1)), Nat.add_add_add_comm,
      Nat.add_assoc _ _ 3, ← hic_rec n]

theorem ncls_rec (n : Nat) : ncls (n + 3) = 2 * ncls (n + 2) + 2 * ncls (n + 1) + 3 := by
  show cfc (n + 3) + hic (n + 3) = 2 * (cfc (n + 2) + hic (n + 2)) + 2 * (cfc (n + 1) + hic (n + 1)) + 3
  rw [cfc_rec, hic_rec, Nat.mul_add 2 (cfc (n + 2)), Nat.mul_add 2 (cfc (n + 1)),
    ← Nat.add_assoc (2 * cfc (n + 2) + 2 * cfc (n + 1)) _ 3, Nat.add_add_add_comm (2 * cfc (n + 2))]

/-- the count of the classes has the recurrence -/
theorem ncls_num : ∀ n : Nat, ncls (n + 1) = num (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [ncls_rec, ncls_num (n + 1), ncls_num n]
    rfl

/-- the normal words of a list of states without repeats are apart in `Q6` -/
theorem nd_apart : ∀ {l : List St}, (∀ σ, σ ∈ l → qnf (nw σ) = σ) → ND l → (l.map nw).Pairwise (fun u v => ¬ QEq u v)
  | _, _, .nil => .nil
  | σ :: l, h, .cons k n => by
    refine .cons (fun w m e => ?_) (nd_apart (fun τ m => h τ (.tail _ m)) n)
    obtain ⟨τ, m, i⟩ := mem_map_inv m
    rw [← i] at e
    have c := q6class_iff.1 e
    rw [h σ (.head _), h τ (.tail _ m)] at c
    exact k τ m c

/-- **the number of elements of `Q6` of each length** -/
theorem q6_number (n : Nat) : ∃ l : List (List G), l.length = num (n + 1) ∧ (∀ w, w ∈ l → w.length = n + 1) ∧
    l.Pairwise (fun u v => ¬ QEq u v) ∧ ∀ w : List G, w.length = n + 1 → ∃ v, v ∈ l ∧ QEq w v := by
  refine ⟨(nst (n + 1)).map nw, ?_, ?_, ?_, ?_⟩
  · rw [len_map, nst_len, ncls_num]
  · intro w m
    obtain ⟨σ, m, e⟩ := mem_map_inv m
    exact e ▸ (q6class_hit (n + 1) m).1
  · exact nd_apart (fun σ m => (q6class_hit (n + 1) m).2) (nst_nd (n + 1))
  · intro w e
    refine ⟨nw (qnf w), ?_, qeq_nf w⟩
    have m := q6class_mem w
    rw [e] at m
    exact mem_map m

#print axioms three_dbl
#print axioms three_two
#print axioms cfc_three
#print axioms hh_two
#print axioms cfc_rec
#print axioms hic_rec
#print axioms ncls_rec
#print axioms ncls_num
#print axioms nd_apart
#print axioms q6_number

end Tristar3.Bridge
