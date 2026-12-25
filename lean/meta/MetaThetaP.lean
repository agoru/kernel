module

public import MetaPerm

/-! # Metatheorems: the models `Θ_p` at `p = 5` and `p = 7`, member by member

**A metatheorem**. Two permutation models of the eleven lines with no count (`MetaPerm`), read with Lean's core library:
statements about the rules, never a step of a derivation (the header of `MetaLines`).

`Θ_p` is the group of the six exchanges modulo the sixth power and `(xyz)^(2p)`; with `a`, `b`, `c` the generators of
the three factors, `Θ_p = K_p ⋊ S3`, `K_p = ⟨a, b, c | a³, b³, c³, (ab)^(3p), (bc)^(3p), (ca)^(3p)⟩`. A finite quotient:
send `a`, `b`, `c` to the affine maps `t ↦ ωt`, `t ↦ ωt`, `t ↦ ω²t + 1` of the field `F` of `p` elements when `p ≡ 1
mod 3` and of `p²` when `p ≡ 2 mod 3`, `ω` a cube root of 1 in `F` (each of order three, `ab` of order three, `bc` and
`ca` translations of order `p`), and induce up to `Θ_p` over the six cosets of `K_p`, as `MetaTheta` does, on
`6 · 25 = 150` points at `p = 5` and `6 · 7 = 42` at `p = 7`; the action on a system of blocks of two points is the
model here, on 75 points at `p = 5` (`t5F`, `t5B`, `t5T`) and 21 at `p = 7` (`t7F`, `t7B`, `t7T`). The letters, written
by their cycles, were computed from these maps, and every statement below is checked here on the written
letters. Each model holds the eleven lines (`t5_lines`, `t7_lines`) and keeps the letters apart (`t5_apart`,
`t7_apart`).

In each, the closing at `xyz` holds at `p`, `(xyz)^(2p) w ~ L^p w` at every word `w`, with
`L = x⁶` (`Clos`, `t5_clos`, `t7_clos`), and not at `1` (`t5_clos1`, `t7_clos1`); so no derived rule takes the closing
at `p` to the closing at `1` (`t5_not_clos1`, `t7_not_clos1`). And the cancellation of `p` copies, `u^p ~ v^p` gives
`u ~ v`, is no derived rule at `u = (xyz)³`, `v = L xyz`: `u^p` and `v^p` are tied and `u` and `v` apart
(`t5_copies`, `t7_copies`). These are the members `p = 5` and `p = 7` of a family over the primes, each member a statement
of its own.

Each says that a derived rule does not exist (`Implies`), a statement about every derivation over the lines.
-/

@[expose] public section

namespace Tristar3.Meta

/-- `(xyz)^(2k)`, its letters two at a time: `(x, y), (z, x), (y, z)`, `k` times -/
def xyzp : Nat → List (L3 × L3)
  | 0 => []
  | k + 1 => (.T, .F) :: (.B, .T) :: (.F, .B) :: xyzp k

/-- `L^k = x^(6k)`, its letters two at a time -/
def lp : Nat → List (L3 × L3)
  | 0 => []
  | k + 1 => (.T, .T) :: (.T, .T) :: (.T, .T) :: lp k

/-- the closing at `xyz` at `k`: `(xyz)^(2k) w ~ L^k w`, at every word `w` -/
def Clos (k : Nat) (s t : Tm) : Prop := ∃ w : Tm, s = pre (xyzp k) w ∧ t = pre (lp k) w

/-- a string of letters of odd length as a word, read `[a b [c d [...]]]` -/
def wstr : List L3 → Tm
  | [] => .T
  | [a] => a.tm
  | a :: b :: r => .tri a.tm b.tm (wstr r)

/-- a string read at any two values of the word variables: it names none -/
theorem wstr_ev {n : Nat} (F B T : Perm n) (ρ ρ' : Nat → Perm n) :
    ∀ l : List L3, (wstr l).ev qtri F B T ρ = (wstr l).ev qtri F B T ρ'
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: b :: r => by
    show qtri (a.tm.ev qtri F B T ρ) (b.tm.ev qtri F B T ρ) ((wstr r).ev qtri F B T ρ) =
      qtri (a.tm.ev qtri F B T ρ') (b.tm.ev qtri F B T ρ') ((wstr r).ev qtri F B T ρ')
    rw [L3.q_ev F B T ρ a, L3.q_ev F B T ρ b, L3.q_ev F B T ρ' a, L3.q_ev F B T ρ' b, wstr_ev F B T ρ ρ' r]

/-- `(xyz)^k` as a string -/
def xyzs : Nat → List L3
  | 0 => []
  | k + 1 => .T :: .F :: .B :: xyzs k

/-- `(L xyz)^k = (x⁶ x y z)^k` as a string -/
def lxyzs : Nat → List L3
  | 0 => []
  | k + 1 => .T :: .T :: .T :: .T :: .T :: .T :: .T :: .F :: .B :: lxyzs k

/-- the letter `y` of the model of `Θ_5`, by its cycles on the points `0, ..., 74` -/
def t5F : Perm 75 := Perm.ofCycles 75
  [[0, 50], [1, 74, 5, 51, 24, 55], [2, 68, 10, 52, 18, 60], [3, 62, 15, 53, 12, 65], [4, 56, 20, 54, 6, 70], [7, 69, 9, 57, 19, 59], [8, 63, 14, 58, 13, 64], [11, 71, 23, 61, 21, 73], [16, 72, 17, 66, 22, 67], [25, 30, 29], [26, 35, 48], [27, 40, 42], [28, 45, 36], [31, 34, 49], [32, 39, 43], [33, 44, 37], [41, 47, 46]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `z` of the model of `Θ_5`, by its cycles on the points `0, ..., 74` -/
def t5B : Perm 75 := Perm.ofCycles 75
  [[0, 5, 4], [1, 10, 23], [2, 15, 17], [3, 20, 11], [6, 9, 24], [7, 14, 18], [8, 19, 12], [16, 22, 21], [25, 50], [26, 74, 30, 51, 49, 55], [27, 68, 35, 52, 43, 60], [28, 62, 40, 53, 37, 65], [29, 56, 45, 54, 31, 70], [32, 69, 34, 57, 44, 59], [33, 63, 39, 58, 38, 64], [36, 71, 48, 61, 46, 73], [41, 72, 42, 66, 47, 67]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `x` of the model of `Θ_5`, by its cycles on the points `0, ..., 74` -/
def t5T : Perm 75 := Perm.ofCycles 75
  [[0, 25], [1, 49, 5, 26, 24, 30], [2, 43, 10, 27, 18, 35], [3, 37, 15, 28, 12, 40], [4, 31, 20, 29, 6, 45], [7, 44, 9, 32, 19, 34], [8, 38, 14, 33, 13, 39], [11, 46, 23, 36, 21, 48], [16, 47, 17, 41, 22, 42], [50, 55, 54], [51, 60, 73], [52, 65, 67], [53, 70, 61], [56, 59, 74], [57, 64, 68], [58, 69, 62], [66, 72, 71]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- a word read in the model of `Θ_5`, its word variables at `x` -/
abbrev et5 (t : Tm) : Perm 75 := t.ev qtri t5F t5B t5T (fun _ => t5T)

/-- the model of `Θ_5` holds the eleven lines -/
theorem t5_lines : Lines (@qtri 75) t5F t5B t5T qtie :=
  qperm_lines t5F t5B t5T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- the model of `Θ_5` keeps the three letters apart -/
theorem t5_apart : (qtie t5F t5B → False) ∧ (qtie t5F t5T → False) ∧ (qtie t5B t5T → False) := by
  decide +kernel

/-- in the model of `Θ_5`, `(xyz)^10` and `L^5` have one permutation -/
theorem t5_closp : ∀ i, i < 75 → (qcv t5F t5B t5T (xyzp 5)).f i = (qcv t5F t5B t5T (lp 5)).f i := by
  decide +kernel

/-- in the model of `Θ_5` the closing at `xyz` holds at 5, at every word -/
theorem t5_clos : Holds (@qtri 75) t5F t5B t5T qtie (Clos 5) := fun s t h ρ =>
  match h with
  | ⟨w, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of t5F t5B t5T ρ w (xyzp 5) (lp 5) t5_closp

/-- in the model of `Θ_5`, `(xyz)²` and `L` have two permutations -/
theorem t5_clos1 :
    (∀ i, i < 75 → (qcv t5F t5B t5T (xyzp 1)).f i = (qcv t5F t5B t5T (lp 1)).f i) → False := by
  decide +kernel

/-- no derived rule takes the closing at `xyz` at 5 to the closing at `1`, at any word -/
theorem t5_not_clos1 (w : Tm) : Implies (Clos 5) (pre (xyzp 1) w) (pre (lp 1) w) → False :=
  not_implies t5_lines t5_clos (fun _ => t5T)
    (fun h => t5_clos1 (qtie_pre_cancel t5F t5B t5T (fun _ => t5T) w _ _ h))

/-- in the model of `Θ_5`, `((xyz)³)^5` and `(L xyz)^5` are tied, and `(xyz)³` and `L xyz` apart -/
theorem t5_pow : qtie (et5 (wstr (xyzs 15))) (et5 (wstr (lxyzs 5))) ∧
    (qtie (et5 (wstr (xyzs 3))) (et5 (wstr (lxyzs 1))) → False) := by
  decide +kernel

/-- the cancellation of 5 copies is no derived rule: none takes `((xyz)³)^5 ~ (L xyz)^5` to `(xyz)³ ~ L xyz` -/
theorem t5_copies :
    Implies (Pair (wstr (xyzs 15)) (wstr (lxyzs 5))) (wstr (xyzs 3)) (wstr (lxyzs 1)) → False :=
  not_implies t5_lines
    (fun s t h ρ => by
      rw [h.1, h.2, wstr_ev t5F t5B t5T ρ (fun _ => t5T), wstr_ev t5F t5B t5T ρ (fun _ => t5T)]
      exact t5_pow.1)
    (fun _ => t5T) t5_pow.2

/-- the letter `y` of the model of `Θ_7`, by its cycles on the points `0, ..., 20` -/
def t7F : Perm 21 := Perm.ofCycles 21
  [[0, 14], [1, 16, 4, 15, 2, 18], [3, 20, 5, 17, 6, 19], [7, 8, 12], [10, 13, 11]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `z` of the model of `Θ_7`, by its cycles on the points `0, ..., 20` -/
def t7B : Perm 21 := Perm.ofCycles 21
  [[0, 1, 5], [3, 6, 4], [7, 14], [8, 16, 11, 15, 9, 18], [10, 20, 12, 17, 13, 19]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `x` of the model of `Θ_7`, by its cycles on the points `0, ..., 20` -/
def t7T : Perm 21 := Perm.ofCycles 21
  [[0, 7], [1, 9, 4, 8, 2, 11], [3, 13, 5, 10, 6, 12], [14, 15, 19], [17, 20, 18]]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- a word read in the model of `Θ_7`, its word variables at `x` -/
abbrev et7 (t : Tm) : Perm 21 := t.ev qtri t7F t7B t7T (fun _ => t7T)

/-- the model of `Θ_7` holds the eleven lines -/
theorem t7_lines : Lines (@qtri 21) t7F t7B t7T qtie :=
  qperm_lines t7F t7B t7T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- the model of `Θ_7` keeps the three letters apart -/
theorem t7_apart : (qtie t7F t7B → False) ∧ (qtie t7F t7T → False) ∧ (qtie t7B t7T → False) := by
  decide +kernel

/-- in the model of `Θ_7`, `(xyz)^14` and `L^7` have one permutation -/
theorem t7_closp : ∀ i, i < 21 → (qcv t7F t7B t7T (xyzp 7)).f i = (qcv t7F t7B t7T (lp 7)).f i := by
  decide +kernel

/-- in the model of `Θ_7` the closing at `xyz` holds at 7, at every word -/
theorem t7_clos : Holds (@qtri 21) t7F t7B t7T qtie (Clos 7) := fun s t h ρ =>
  match h with
  | ⟨w, hs, ht⟩ => by
    rw [hs, ht]
    exact qtie_pre_of t7F t7B t7T ρ w (xyzp 7) (lp 7) t7_closp

/-- in the model of `Θ_7`, `(xyz)²` and `L` have two permutations -/
theorem t7_clos1 :
    (∀ i, i < 21 → (qcv t7F t7B t7T (xyzp 1)).f i = (qcv t7F t7B t7T (lp 1)).f i) → False := by
  decide +kernel

/-- no derived rule takes the closing at `xyz` at 7 to the closing at `1`, at any word -/
theorem t7_not_clos1 (w : Tm) : Implies (Clos 7) (pre (xyzp 1) w) (pre (lp 1) w) → False :=
  not_implies t7_lines t7_clos (fun _ => t7T)
    (fun h => t7_clos1 (qtie_pre_cancel t7F t7B t7T (fun _ => t7T) w _ _ h))

/-- in the model of `Θ_7`, `((xyz)³)^7` and `(L xyz)^7` are tied, and `(xyz)³` and `L xyz` apart -/
theorem t7_pow : qtie (et7 (wstr (xyzs 21))) (et7 (wstr (lxyzs 7))) ∧
    (qtie (et7 (wstr (xyzs 3))) (et7 (wstr (lxyzs 1))) → False) := by
  decide +kernel

/-- the cancellation of 7 copies is no derived rule: none takes `((xyz)³)^7 ~ (L xyz)^7` to `(xyz)³ ~ L xyz` -/
theorem t7_copies :
    Implies (Pair (wstr (xyzs 21)) (wstr (lxyzs 7))) (wstr (xyzs 3)) (wstr (lxyzs 1)) → False :=
  not_implies t7_lines
    (fun s t h ρ => by
      rw [h.1, h.2, wstr_ev t7F t7B t7T ρ (fun _ => t7T), wstr_ev t7F t7B t7T ρ (fun _ => t7T)]
      exact t7_pow.1)
    (fun _ => t7T) t7_pow.2

#print axioms wstr_ev
#print axioms t5_lines
#print axioms t5_apart
#print axioms t5_closp
#print axioms t5_clos
#print axioms t5_clos1
#print axioms t5_not_clos1
#print axioms t5_pow
#print axioms t5_copies
#print axioms t7_lines
#print axioms t7_apart
#print axioms t7_closp
#print axioms t7_clos
#print axioms t7_clos1
#print axioms t7_not_clos1
#print axioms t7_pow
#print axioms t7_copies

end Tristar3.Meta
