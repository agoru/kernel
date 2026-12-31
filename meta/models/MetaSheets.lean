module

public import MetaChi

/-! # Metatheorems: the cube law read back into the law of `M` through 27 states

**A metatheorem**. Statements about a reading of strings, proved by ordinary mathematics with finite tables, never a
step of a derivation (the header of `MetaLines`).

`M` is the monoid of the letters `x`, `y`, `z` (`T`, `F`, `B`) with the ties `yx ~ xz ~ zy` (`DPair`, `MR`, `MEq`, the
congruence on strings that they generate, `Cong` of `MetaChi`); `d = yx` and the lap `ddd` (`lapM`). The reading has
27 states: at the state `s` and the letter `a` it goes to the state `nxt s a` and writes the string `lab s a` of `M`
(`nxt`, `lab`, the table of `tests/sheets.py`). A string of the cube law is read from a state letter by letter, its
outputs written one after the other (`read`).

1. Each letter moves the 27 states one to one (`nxt_lt`, `nxt_inj`), and each of the 81 outputs has odd length
   (`lab_odd`).
2. Each cube clause `b aaa ~ aaa c`, `c` the third letter, and each tie of sixth powers `a⁶ ~ b⁶` (`CRule`), read from
   each state, ends at one state on both sides, with outputs tied in `M` (`sheets_rules`).
3. The merge `μ(a) = a a ρ(a)`, `ρ : x ↦ z ↦ y ↦ x`, read from the state `0`, returns to `0` and writes `a ddd`
   (`mu_read`); and `zzyyxx`, `xxzzyy`, `yyxxzz` are the lap in `M` (`doubled_lap`).

Each tie in `M` is checked by a path of single replacements of one of `yx`, `xz`, `zy` by another, written as the
place of the pair and the pair put there (`rstep`, `walk`, `walk_sound`): each path is a certificate, written out and
checked here step by step.
-/

@[expose] public section

namespace Tristar3.Meta

/-- the three pairs of letters of `M` tied to `d = yx`: `yx`, `xz`, `zy` -/
def dPair2 : L3 → L3 → Bool
  | .F, .F => false
  | .F, .B => false
  | .F, .T => true
  | .B, .F => true
  | .B, .B => false
  | .B, .T => false
  | .T, .F => false
  | .T, .B => true
  | .T, .T => false

/-- the three strings of `M` tied to `d = yx`: `yx`, `xz`, `zy` -/
def DPair : List L3 → Bool
  | [] => false
  | [_] => false
  | [a, b] => dPair2 a b
  | _ :: _ :: _ :: _ => false

set_option genInjectivity false in
/-- the relations of `M`: any two of `yx`, `xz`, `zy` -/
inductive MR : List L3 → List L3 → Prop where
  | tie (u v : List L3) : DPair u = true → DPair v = true → MR u v

/-- equality in `M` -/
abbrev MEq : List L3 → List L3 → Prop := Cong MR

/-- the lap of `M`, `d d d` with `d = yx` -/
def lapM : List L3 := [.F, .T, .F, .T, .F, .T]

/-- the pair put in by a step: `yx`, `xz` or `zy` -/
def dw : Nat → List L3
  | 0 => [.F, .T]
  | 1 => [.T, .B]
  | _ => [.B, .F]

theorem dw_pair : ∀ j, DPair (dw j) = true
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- one step: the pair at place `i`, one of `yx`, `xz`, `zy`, replaced by `dw j` -/
def rstep : List L3 → Nat → Nat → Option (List L3)
  | [], _, _ => none
  | [_], 0, _ => none
  | a :: b :: u, 0, j => bif DPair [a, b] then some (dw j ++ u) else none
  | a :: u, i + 1, j => (rstep u i j).map (a :: ·)

theorem rstep_sound : ∀ (u : List L3) (i j : Nat) (w : List L3), rstep u i j = some w → MEq u w
  | a :: b :: u, 0, j, w, h => by
    cases hd : DPair [a, b] with
    | false =>
      change (bif DPair [a, b] then some (dw j ++ u) else none) = some w at h
      rw [hd] at h; cases h
    | true =>
      change (bif DPair [a, b] then some (dw j ++ u) else none) = some w at h
      rw [hd] at h
      cases h
      exact Cong.compat [a, b] (dw j) u u (Cong.rel _ _ (MR.tie _ _ hd (dw_pair j))) (Cong.refl u)
  | [a], i + 1, j, w, h => by
    change (rstep [] i j).map (a :: ·) = some w at h
    cases hr : rstep [] i j with
    | none => rw [hr] at h; cases h
    | some w' =>
      rw [hr] at h
      cases h
      exact Cong.compat [a] [a] [] w' (Cong.refl [a]) (rstep_sound [] i j w' hr)
  | a :: b :: u, i + 1, j, w, h => by
    change (rstep (b :: u) i j).map (a :: ·) = some w at h
    cases hr : rstep (b :: u) i j with
    | none => rw [hr] at h; cases h
    | some w' =>
      rw [hr] at h
      cases h
      exact Cong.compat [a] [a] (b :: u) w' (Cong.refl [a]) (rstep_sound (b :: u) i j w' hr)
  | [], _, _, _, h => nomatch h
  | [_], 0, _, _, h => nomatch h

/-- a path of steps from `u` ending at `v` -/
def walk : List L3 → List (Nat × Nat) → List L3 → Bool
  | u, [], v => decide (u = v)
  | u, (i, j) :: st, v =>
    match rstep u i j with
    | some w => walk w st v
    | none => false

theorem walk_sound : ∀ (u : List L3) (st : List (Nat × Nat)) (v : List L3), walk u st v = true → MEq u v
  | u, [], v, h => by
    have e : u = v := of_decide_eq_true h
    cases e
    exact Cong.refl u
  | u, (i, j) :: st, v, h => by
    change (match rstep u i j with | some w => walk w st v | none => false) = true at h
    cases hr : rstep u i j with
    | none => rw [hr] at h; cases h
    | some w =>
      rw [hr] at h
      exact Cong.eucl w u v (Cong.eucl u w u (rstep_sound u i j w hr) (Cong.refl u)) (walk_sound w st v h)

/-- the next state: at the state `s` and the letter `a` -/
def nxt : Nat → L3 → Nat
  | 0, .T => 1
  | 0, .F => 3
  | 0, .B => 5
  | 1, .T => 2
  | 1, .F => 17
  | 1, .B => 9
  | 2, .T => 18
  | 2, .F => 26
  | 2, .B => 0
  | 3, .T => 12
  | 3, .F => 4
  | 3, .B => 22
  | 4, .T => 0
  | 4, .F => 13
  | 4, .B => 10
  | 5, .T => 15
  | 5, .F => 20
  | 5, .B => 6
  | 6, .T => 7
  | 6, .F => 0
  | 6, .B => 21
  | 7, .T => 8
  | 7, .F => 8
  | 7, .B => 8
  | 8, .T => 9
  | 8, .F => 15
  | 8, .B => 4
  | 9, .T => 10
  | 9, .F => 11
  | 9, .B => 18
  | 10, .T => 16
  | 10, .F => 16
  | 10, .B => 16
  | 11, .T => 3
  | 11, .F => 5
  | 11, .B => 1
  | 12, .T => 13
  | 12, .F => 7
  | 12, .B => 11
  | 13, .T => 14
  | 13, .F => 23
  | 13, .B => 19
  | 14, .T => 4
  | 14, .F => 6
  | 14, .B => 2
  | 15, .T => 21
  | 15, .F => 10
  | 15, .B => 24
  | 16, .T => 22
  | 16, .F => 2
  | 16, .B => 20
  | 17, .T => 24
  | 17, .F => 18
  | 17, .B => 7
  | 18, .T => 23
  | 18, .F => 19
  | 18, .B => 14
  | 19, .T => 20
  | 19, .F => 9
  | 19, .B => 12
  | 20, .T => 11
  | 20, .F => 21
  | 20, .B => 26
  | 21, .T => 19
  | 21, .F => 14
  | 21, .B => 23
  | 22, .T => 26
  | 22, .F => 24
  | 22, .B => 13
  | 23, .T => 17
  | 23, .F => 22
  | 23, .B => 15
  | 24, .T => 5
  | 24, .F => 1
  | 24, .B => 3
  | 25, .T => 6
  | 25, .F => 12
  | 25, .B => 17
  | 26, .T => 25
  | 26, .F => 25
  | 26, .B => 25
  | _, _ => 0

/-- the output: at the state `s` and the letter `a`, a string of `M` -/
def lab : Nat → L3 → List L3
  | 0, .T => [.T]
  | 0, .F => [.B]
  | 0, .B => [.B]
  | 1, .T => [.B]
  | 1, .F => [.B]
  | 1, .B => [.T]
  | 2, .T => [.F, .T, .F]
  | 2, .F => [.T]
  | 2, .B => [.F, .T, .F, .T, .T]
  | 3, .T => [.B]
  | 3, .F => [.F]
  | 3, .B => [.F]
  | 4, .T => [.F, .T, .F, .T, .F]
  | 4, .F => [.F, .T, .T]
  | 4, .B => [.F, .T, .T]
  | 5, .T => [.T]
  | 5, .F => [.F]
  | 5, .B => [.T]
  | 6, .T => [.B]
  | 6, .F => [.F, .T, .F, .T, .F]
  | 6, .B => [.B]
  | 7, .T => [.F, .T, .B]
  | 7, .F => [.F, .T, .B]
  | 7, .B => [.F, .T, .B]
  | 8, .T => [.F, .T, .T]
  | 8, .F => [.F, .B, .T]
  | 8, .B => [.F, .T, .B]
  | 9, .T => [.B, .T, .T]
  | 9, .F => [.B, .T, .T]
  | 9, .B => [.B, .T, .F]
  | 10, .T => [.F, .T, .T]
  | 10, .F => [.F, .T, .T]
  | 10, .B => [.F, .T, .T]
  | 11, .T => [.F, .T, .B]
  | 11, .F => [.F, .T, .B]
  | 11, .B => [.F, .T, .T]
  | 12, .T => [.F, .B, .T]
  | 12, .F => [.F]
  | 12, .B => [.F, .T, .B]
  | 13, .T => [.B]
  | 13, .F => [.B]
  | 13, .B => [.B]
  | 14, .T => [.F, .T, .T]
  | 14, .F => [.F, .T, .T]
  | 14, .B => [.F, .T, .B]
  | 15, .T => [.B]
  | 15, .F => [.B, .B, .T]
  | 15, .B => [.B, .B, .B]
  | 16, .T => [.B]
  | 16, .F => [.B]
  | 16, .B => [.B]
  | 17, .T => [.T, .F, .B]
  | 17, .F => [.F, .T, .F]
  | 17, .B => [.T]
  | 18, .T => [.T]
  | 18, .F => [.T]
  | 18, .B => [.T]
  | 19, .T => [.F, .T, .B]
  | 19, .F => [.B, .T, .T]
  | 19, .B => [.F, .T, .B]
  | 20, .T => [.F, .T, .B]
  | 20, .F => [.T]
  | 20, .B => [.T]
  | 21, .T => [.F, .T, .T]
  | 21, .F => [.F, .T, .T]
  | 21, .B => [.F, .T, .T]
  | 22, .T => [.T]
  | 22, .F => [.F, .F, .B]
  | 22, .B => [.F, .T, .T]
  | 23, .T => [.F, .T, .F]
  | 23, .F => [.F, .T, .B]
  | 23, .B => [.B, .B, .T]
  | 24, .T => [.F, .F, .B]
  | 24, .F => [.F, .T, .B]
  | 24, .B => [.F, .F, .B]
  | 25, .T => [.B, .T, .T]
  | 25, .F => [.F, .T, .T]
  | 25, .B => [.B, .T, .F]
  | 26, .T => [.B, .T, .T]
  | 26, .F => [.B, .T, .T]
  | 26, .B => [.B, .T, .T]
  | _, _ => []

/-- a string read from the state `s`: the state it ends at and the outputs written -/
def read : Nat → List L3 → Nat × List L3
  | s, [] => (s, [])
  | s, a :: u => ((read (nxt s a) u).1, lab s a ++ (read (nxt s a) u).2)

/-- each letter moves the states below 27 to states below 27 -/
theorem nxt_lt : ∀ s, s < 27 → nxt s .T < 27 ∧ nxt s .F < 27 ∧ nxt s .B < 27 := by decide

/-- each letter moves the 27 states one to one -/
theorem nxt_inj : ∀ s, s < 27 → ∀ t, t < 27 →
    (nxt s .T = nxt t .T → s = t) ∧ (nxt s .F = nxt t .F → s = t) ∧ (nxt s .B = nxt t .B → s = t) := by decide

/-- each output has odd length -/
theorem lab_odd : ∀ s, s < 27 →
    (lab s .T).length % 2 = 1 ∧ (lab s .F).length % 2 = 1 ∧ (lab s .B).length % 2 = 1 := by decide

set_option genInjectivity false in
/-- the rules of the cube law with no premise: the cube clauses `b aaa ~ aaa c`, `c` the third letter, and the ties
of sixth powers `a⁶ ~ b⁶` -/
inductive CRule : List L3 → List L3 → Prop where
  | cube (a b : L3) : a ≠ b → CRule [b, a, a, a] [a, a, a, L3.tau a b]
  | sixth (a b : L3) : CRule [a, a, a, a, a, a] [b, b, b, b, b, b]

/-- the nine rules checked: the six cube clauses, then the sixth powers of `x` and `y`, `y` and `z`, `x` and `z` -/
def ruleL : Nat → List L3
  | 0 => [.F, .T, .T, .T]
  | 1 => [.B, .T, .T, .T]
  | 2 => [.T, .F, .F, .F]
  | 3 => [.B, .F, .F, .F]
  | 4 => [.T, .B, .B, .B]
  | 5 => [.F, .B, .B, .B]
  | 6 => [.T, .T, .T, .T, .T, .T]
  | 7 => [.F, .F, .F, .F, .F, .F]
  | 8 => [.T, .T, .T, .T, .T, .T]
  | _ => []

/-- the right sides of the nine rules -/
def ruleR : Nat → List L3
  | 0 => [.T, .T, .T, .B]
  | 1 => [.T, .T, .T, .F]
  | 2 => [.F, .F, .F, .B]
  | 3 => [.F, .F, .F, .T]
  | 4 => [.B, .B, .B, .F]
  | 5 => [.B, .B, .B, .T]
  | 6 => [.F, .F, .F, .F, .F, .F]
  | 7 => [.B, .B, .B, .B, .B, .B]
  | 8 => [.B, .B, .B, .B, .B, .B]
  | _ => []

/-- the paths in `M` between the outputs of the two sides of each rule, read from each state -/
def path : Nat → Nat → List (Nat × Nat)
  | 0, 0 => [(1, 0), (0, 1), (2, 0), (4, 0)]
  | 0, 1 => [(1, 0), (0, 1), (3, 2), (2, 0)]
  | 0, 2 => [(0, 2), (4, 1)]
  | 0, 3 => [(3, 2), (2, 0), (4, 1)]
  | 0, 4 => [(1, 2), (0, 2), (2, 1), (1, 1), (3, 0)]
  | 0, 5 => [(2, 1), (1, 1), (4, 0), (3, 0)]
  | 0, 6 => [(0, 2), (4, 1), (8, 2)]
  | 0, 7 => [(2, 1), (1, 1), (4, 0), (3, 0), (6, 2), (8, 1), (7, 2), (9, 1), (8, 1)]
  | 0, 8 => [(0, 2), (2, 1), (1, 1), (3, 0), (6, 2), (8, 1), (7, 2), (9, 1), (8, 1)]
  | 1, 0 => [(3, 1), (2, 2), (1, 0), (4, 1)]
  | 1, 1 => [(0, 2), (4, 2), (3, 0)]
  | 1, 2 => [(1, 0), (5, 2), (4, 2), (3, 0), (6, 1)]
  | 1, 3 => [(0, 2), (4, 2), (3, 0), (6, 1)]
  | 1, 4 => [(0, 1), (5, 0)]
  | 1, 5 => [(2, 2), (1, 0), (0, 1), (4, 1), (6, 0), (5, 0)]
  | 1, 6 => [(5, 2), (7, 1), (6, 1), (8, 0), (7, 1), (10, 1), (11, 0)]
  | 1, 7 => [(0, 1), (7, 2), (6, 0), (5, 0), (8, 2), (7, 2), (9, 1), (10, 0)]
  | 1, 8 => [(0, 1), (7, 2), (10, 1), (9, 1), (11, 0), (10, 0)]
  | 2, 0 => [(0, 0), (3, 2), (2, 0), (6, 0)]
  | 2, 1 => [(5, 2), (4, 0)]
  | 2, 2 => [(0, 1), (2, 1), (6, 2), (5, 0), (4, 0), (3, 1), (7, 2), (6, 2), (5, 0), (4, 0), (8, 1)]
  | 2, 3 => [(0, 1), (2, 1), (4, 0), (3, 1), (7, 1), (6, 2), (5, 0), (4, 0)]
  | 2, 4 => [(4, 1), (6, 1), (9, 2), (8, 0), (7, 0), (10, 2), (9, 0)]
  | 2, 5 => [(0, 0), (3, 2), (2, 0), (4, 1), (6, 1)]
  | 2, 6 => [(0, 1), (2, 1), (3, 1), (6, 2), (5, 0), (4, 0), (9, 1)]
  | 2, 7 => [(0, 0), (4, 2), (3, 2), (2, 0), (5, 1), (4, 1), (6, 1), (10, 1)]
  | 2, 8 => [(4, 1), (6, 1), (9, 1), (10, 1)]
  | 3, 0 => [(1, 1), (0, 2), (3, 1)]
  | 3, 1 => [(0, 2), (4, 2)]
  | 3, 2 => [(0, 0), (2, 2), (1, 0), (4, 1), (3, 1)]
  | 3, 3 => [(3, 1), (2, 1), (5, 0), (4, 0), (3, 1), (6, 2), (5, 0)]
  | 3, 4 => [(0, 0), (2, 2), (1, 0), (4, 1), (3, 1)]
  | 3, 5 => [(4, 2)]
  | 3, 6 => [(0, 0), (1, 0), (8, 2), (7, 2), (10, 2), (12, 1)]
  | 3, 7 => [(10, 1), (9, 1), (12, 0), (11, 0)]
  | 3, 8 => [(0, 0), (1, 0), (8, 2), (7, 2), (10, 1), (9, 1), (11, 0)]
  | 4, 0 => [(2, 0), (7, 2), (6, 2), (9, 1), (8, 1), (10, 0), (9, 0)]
  | 4, 1 => [(3, 2), (2, 0)]
  | 4, 2 => [(2, 1), (5, 1)]
  | 4, 3 => [(3, 2)]
  | 4, 4 => [(2, 1), (3, 0), (6, 0), (5, 1)]
  | 4, 5 => [(3, 0)]
  | 4, 6 => [(2, 1), (9, 2), (8, 0), (11, 1), (10, 2), (9, 2), (12, 1), (11, 1)]
  | 4, 7 => [(3, 0), (9, 1), (8, 1), (7, 1), (11, 0), (10, 0), (9, 1), (12, 2), (11, 0), (10, 1)]
  | 4, 8 => [(2, 1), (3, 0), (7, 1), (9, 1), (10, 1)]
  | 5, 0 => [(1, 1), (0, 1), (3, 0), (2, 0), (5, 0)]
  | 5, 1 => [(4, 1)]
  | 5, 2 => [(0, 0), (4, 2), (3, 0), (2, 0)]
  | 5, 3 => [(1, 2), (0, 0), (3, 1), (4, 1), (6, 0), (5, 0)]
  | 5, 4 => [(3, 0), (2, 0), (6, 1)]
  | 5, 5 => [(0, 1), (4, 2), (3, 0), (2, 0)]
  | 5, 6 => [(0, 0), (7, 1), (9, 0), (8, 0), (11, 2), (10, 0)]
  | 5, 7 => [(0, 1), (5, 2), (6, 2), (8, 1), (7, 1), (10, 2)]
  | 5, 8 => [(5, 2), (7, 1), (6, 2), (9, 0), (8, 1), (7, 1), (11, 2), (10, 2)]
  | 6, 0 => [(0, 2), (2, 1), (6, 1)]
  | 6, 1 => [(4, 2), (3, 2), (6, 1), (5, 1), (8, 0), (7, 0), (6, 1)]
  | 6, 2 => [(0, 0), (2, 0), (6, 0), (7, 0)]
  | 6, 3 => [(0, 0), (4, 2), (3, 2), (2, 0), (5, 2)]
  | 6, 4 => [(3, 1), (5, 2), (7, 1), (6, 1)]
  | 6, 5 => [(0, 2), (2, 1), (3, 1)]
  | 6, 6 => [(0, 0), (2, 0), (6, 2), (5, 2), (10, 2)]
  | 6, 7 => [(0, 2), (2, 1), (3, 1), (7, 1), (6, 1), (9, 2), (12, 2)]
  | 6, 8 => [(3, 1), (6, 2), (5, 2), (7, 1), (6, 1), (10, 2), (9, 2), (12, 2)]
  | 7, 0 => []
  | 7, 1 => []
  | 7, 2 => []
  | 7, 3 => []
  | 7, 4 => []
  | 7, 5 => []
  | 7, 6 => [(5, 2), (4, 2), (6, 1), (5, 1)]
  | 7, 7 => [(5, 0), (4, 1), (6, 0)]
  | 7, 8 => [(5, 2)]
  | 8, 0 => [(2, 0), (1, 1), (4, 2), (3, 0), (2, 1), (5, 1), (6, 0)]
  | 8, 1 => [(2, 1), (5, 1), (6, 0)]
  | 8, 2 => [(2, 2), (1, 2), (3, 1), (2, 1), (8, 1)]
  | 8, 3 => [(1, 2), (3, 1), (2, 1), (6, 0)]
  | 8, 4 => [(2, 2), (5, 1), (6, 0)]
  | 8, 5 => [(2, 0), (1, 1), (3, 0), (5, 1), (6, 0), (8, 1)]
  | 8, 6 => [(2, 2), (1, 2), (3, 1), (2, 1)]
  | 8, 7 => [(2, 0), (1, 1), (3, 0)]
  | 8, 8 => [(2, 2)]
  | 9, 0 => [(6, 0), (5, 1), (7, 0)]
  | 9, 1 => [(2, 1), (3, 0), (6, 2)]
  | 9, 2 => [(5, 2)]
  | 9, 3 => [(2, 1), (6, 2), (5, 0), (4, 0), (3, 0), (7, 2), (6, 2), (5, 2), (8, 1)]
  | 9, 4 => [(3, 2), (2, 0)]
  | 9, 5 => [(3, 2), (2, 0), (6, 2)]
  | 9, 6 => [(5, 2), (10, 2), (9, 0), (8, 0)]
  | 9, 7 => [(3, 2), (2, 0), (5, 1), (8, 2), (7, 0), (11, 1)]
  | 9, 8 => [(3, 2), (2, 0), (7, 0), (10, 2), (9, 0), (11, 1)]
  | 10, 0 => []
  | 10, 1 => []
  | 10, 2 => []
  | 10, 3 => []
  | 10, 4 => []
  | 10, 5 => []
  | 10, 6 => [(10, 2), (9, 0), (8, 0)]
  | 10, 7 => [(8, 2), (9, 1), (10, 0)]
  | 10, 8 => [(10, 0)]
  | 11, 0 => [(3, 2), (5, 2), (6, 1)]
  | 11, 1 => [(2, 2), (4, 1), (3, 2), (6, 1)]
  | 11, 2 => [(4, 1), (6, 0), (5, 0)]
  | 11, 3 => [(2, 2), (4, 1), (5, 0)]
  | 11, 4 => [(2, 1), (3, 1), (6, 0)]
  | 11, 5 => [(3, 0), (2, 1), (5, 2), (4, 0), (3, 1)]
  | 11, 6 => [(3, 0), (6, 0), (5, 0)]
  | 11, 7 => [(2, 1), (5, 2), (4, 0), (3, 1), (11, 2), (10, 2), (13, 1), (12, 1), (14, 0), (13, 0)]
  | 11, 8 => [(3, 0), (2, 1), (4, 0), (3, 1), (6, 0), (11, 2), (10, 2), (13, 1), (12, 1), (14, 0), (13, 0)]
  | 12, 0 => [(1, 2), (3, 1), (2, 1), (6, 2), (5, 0), (4, 0)]
  | 12, 1 => [(1, 2), (3, 1), (2, 1), (6, 0), (5, 0), (4, 0), (7, 0)]
  | 12, 2 => [(2, 0), (1, 0), (4, 2), (3, 2), (6, 1), (5, 2), (7, 1), (6, 1)]
  | 12, 3 => [(1, 0), (3, 2), (6, 1)]
  | 12, 4 => [(2, 0), (1, 1), (4, 2), (3, 0), (6, 1), (5, 1), (8, 0), (7, 0), (6, 1)]
  | 12, 5 => [(1, 1), (3, 0), (6, 1)]
  | 12, 6 => [(2, 0), (1, 0), (4, 2), (3, 2), (5, 2), (7, 1), (6, 1), (9, 1), (10, 0)]
  | 12, 7 => [(1, 1), (3, 0), (6, 0), (5, 1), (7, 0), (6, 1), (10, 2), (9, 0)]
  | 12, 8 => [(2, 0), (1, 1), (4, 2), (3, 0), (5, 1), (6, 1)]
  | 13, 0 => [(3, 1), (4, 0), (6, 0)]
  | 13, 1 => [(3, 1), (5, 0), (4, 0), (7, 2), (6, 0)]
  | 13, 2 => [(4, 2), (3, 2), (6, 2)]
  | 13, 3 => [(3, 2), (2, 0), (1, 0), (4, 2), (3, 2), (7, 2), (6, 2)]
  | 13, 4 => [(6, 2)]
  | 13, 5 => [(3, 0), (2, 0), (1, 0), (4, 2), (3, 2), (6, 1), (5, 1), (7, 0)]
  | 13, 6 => [(4, 2), (3, 2), (6, 2), (8, 1)]
  | 13, 7 => [(6, 1), (5, 1), (8, 0), (7, 0), (10, 1)]
  | 13, 8 => [(4, 2), (3, 2), (6, 1), (5, 1), (7, 0), (10, 1)]
  | 14, 0 => [(3, 0), (5, 0)]
  | 14, 1 => [(2, 1), (5, 2), (4, 0), (3, 0), (7, 1), (6, 2), (5, 0), (8, 1)]
  | 14, 2 => [(5, 0), (8, 2)]
  | 14, 3 => [(3, 0), (2, 1), (7, 2), (6, 2), (5, 2), (4, 0), (3, 0), (8, 1), (7, 1), (6, 2), (5, 0)]
  | 14, 4 => [(3, 2), (2, 2), (4, 1), (5, 0), (8, 2)]
  | 14, 5 => [(2, 2), (4, 1), (6, 0), (5, 0)]
  | 14, 6 => [(8, 2), (12, 1)]
  | 14, 7 => [(3, 2), (2, 2), (5, 1), (4, 1), (6, 0), (5, 0), (10, 1), (9, 1), (12, 0), (11, 0)]
  | 14, 8 => [(3, 2), (2, 2), (5, 1), (4, 1), (6, 0), (5, 0), (8, 2), (10, 1), (9, 1), (11, 0)]
  | 15, 0 => [(3, 2), (2, 0), (1, 0)]
  | 15, 1 => [(2, 0), (1, 0), (6, 0), (5, 1)]
  | 15, 2 => [(1, 2), (2, 1), (3, 0), (7, 2), (6, 2), (9, 1), (8, 1), (10, 0), (9, 0)]
  | 15, 3 => [(2, 1), (4, 0), (3, 0)]
  | 15, 4 => [(1, 2), (2, 2), (6, 0), (5, 0), (4, 0), (7, 2), (6, 2), (5, 2)]
  | 15, 5 => [(3, 2), (2, 2), (5, 2)]
  | 15, 6 => [(1, 2), (2, 1), (3, 0), (7, 1), (9, 1), (11, 0), (10, 1), (12, 0), (11, 0)]
  | 15, 7 => [(3, 2), (2, 2), (5, 2), (7, 0), (11, 2), (10, 2), (12, 1)]
  | 15, 8 => [(1, 2), (2, 2), (5, 2), (9, 1), (11, 0)]
  | 16, 0 => [(1, 1), (3, 1), (4, 1)]
  | 16, 1 => [(1, 1), (3, 1), (5, 0), (4, 1), (6, 0), (5, 0)]
  | 16, 2 => [(3, 1), (2, 1), (1, 1), (5, 0), (4, 0), (3, 1), (6, 2), (5, 0), (4, 1)]
  | 16, 3 => [(2, 2), (3, 1), (4, 1)]
  | 16, 4 => [(1, 1), (4, 1), (6, 0), (5, 0)]
  | 16, 5 => [(1, 1), (3, 1), (5, 0), (4, 1)]
  | 16, 6 => [(7, 2), (6, 0), (5, 0)]
  | 16, 7 => [(5, 2), (6, 1), (7, 0)]
  | 16, 8 => [(7, 0)]
  | 17, 0 => [(0, 1), (1, 0), (4, 2), (3, 2), (2, 2), (6, 1), (5, 2), (7, 1), (6, 1)]
  | 17, 1 => [(2, 2), (6, 2), (5, 2), (7, 1), (6, 1)]
  | 17, 2 => [(2, 1), (1, 2), (0, 0), (4, 0), (3, 1), (6, 1)]
  | 17, 3 => [(1, 2), (0, 0), (3, 1), (6, 0), (5, 1), (7, 0), (6, 1)]
  | 17, 4 => [(2, 1), (5, 1)]
  | 17, 5 => [(0, 1), (1, 0), (4, 2), (3, 2), (6, 1), (5, 1), (9, 2), (8, 0), (7, 0), (10, 2), (9, 0)]
  | 17, 6 => [(2, 1), (1, 2), (0, 0), (3, 1), (6, 0), (5, 1), (8, 2), (7, 0), (6, 1), (9, 1), (10, 0), (12, 2)]
  | 17, 7 => [(0, 1), (1, 0), (3, 2), (6, 2), (12, 1)]
  | 17, 8 => [(2, 1), (6, 0), (5, 1), (8, 2), (7, 0), (9, 1), (10, 0)]
  | 18, 0 => [(3, 0), (5, 0), (7, 2), (6, 2)]
  | 18, 1 => [(4, 2), (3, 0), (6, 2), (8, 1)]
  | 18, 2 => [(1, 2), (3, 1), (2, 1), (4, 0), (3, 1), (6, 1), (8, 0), (7, 0)]
  | 18, 3 => [(1, 2), (2, 1), (3, 1), (6, 1), (7, 0)]
  | 18, 4 => [(3, 0), (2, 0), (1, 0), (4, 2), (3, 2), (6, 1), (5, 1), (7, 0), (6, 0)]
  | 18, 5 => [(6, 0)]
  | 18, 6 => [(1, 2), (3, 1), (2, 1), (4, 0), (3, 1), (6, 1), (7, 0), (10, 0)]
  | 18, 7 => [(3, 2), (2, 0), (1, 0), (4, 2), (3, 2), (5, 1), (6, 0), (10, 1)]
  | 18, 8 => [(3, 2), (6, 1), (5, 1), (7, 0), (6, 0)]
  | 19, 0 => [(2, 2), (1, 0), (0, 0), (3, 2), (2, 2), (4, 1), (8, 2)]
  | 19, 1 => [(5, 0), (4, 1), (7, 2), (6, 0), (8, 2)]
  | 19, 2 => [(0, 2), (4, 2), (3, 0), (2, 1), (1, 1), (5, 2), (4, 0), (3, 0), (2, 1), (7, 1)]
  | 19, 3 => [(0, 2), (2, 1), (1, 1), (3, 0), (2, 1), (6, 0)]
  | 19, 4 => [(3, 0), (6, 2), (5, 2), (7, 1), (8, 1)]
  | 19, 5 => [(2, 2), (1, 0), (0, 0), (3, 2), (2, 2), (5, 1), (4, 1), (6, 0)]
  | 19, 6 => [(0, 2), (2, 1), (1, 1), (4, 0), (3, 0), (2, 1), (9, 0), (12, 0), (11, 0)]
  | 19, 7 => [(2, 2), (1, 0), (0, 0), (3, 2), (2, 2), (4, 1), (8, 1), (11, 2), (10, 0), (9, 1)]
  | 19, 8 => [(9, 0), (8, 1), (10, 0), (9, 1), (12, 0)]
  | 20, 0 => [(1, 2), (0, 0), (2, 2), (4, 1)]
  | 20, 1 => [(0, 0), (3, 2), (2, 2), (4, 1), (6, 2)]
  | 20, 2 => [(0, 1), (2, 0), (1, 0), (4, 0), (6, 1)]
  | 20, 3 => [(4, 2), (3, 2), (2, 0), (1, 0), (5, 1), (6, 1)]
  | 20, 4 => [(0, 1), (2, 1), (6, 2), (5, 2), (4, 0), (3, 1)]
  | 20, 5 => [(1, 2), (2, 1), (6, 0), (5, 0), (4, 0), (3, 1), (7, 2), (6, 0)]
  | 20, 6 => [(0, 1), (2, 0), (1, 0), (4, 0), (6, 1), (9, 0), (8, 0), (7, 0), (11, 2), (10, 2), (9, 0), (12, 2)]
  | 20, 7 => [(1, 2), (2, 1), (3, 1), (7, 2), (6, 0), (9, 1), (12, 1)]
  | 20, 8 => [(0, 1), (2, 1), (4, 0), (3, 1), (6, 0), (9, 0), (8, 0), (11, 2), (10, 2), (12, 1)]
  | 21, 0 => [(6, 2), (5, 2), (8, 1), (7, 1), (9, 0)]
  | 21, 1 => [(5, 2), (8, 1), (7, 1), (9, 0)]
  | 21, 2 => [(5, 2), (4, 0), (3, 0), (9, 2), (8, 0)]
  | 21, 3 => [(5, 1), (6, 0), (8, 0), (10, 0)]
  | 21, 4 => [(3, 2), (5, 1), (4, 2), (7, 0), (6, 1), (5, 1), (9, 2), (8, 2), (10, 1)]
  | 21, 5 => [(3, 2), (5, 1), (4, 2), (8, 2), (7, 0), (6, 1), (5, 1), (9, 2), (8, 2)]
  | 21, 6 => [(5, 1), (7, 0), (6, 0), (9, 2), (8, 0), (12, 0), (13, 0)]
  | 21, 7 => [(3, 2), (4, 2), (6, 1), (5, 1), (8, 2)]
  | 21, 8 => [(3, 2), (5, 1), (4, 2), (7, 0), (6, 1), (5, 1), (9, 2), (8, 2), (12, 0), (13, 0)]
  | 22, 0 => [(2, 1), (1, 1), (0, 1), (3, 0), (2, 1), (4, 0), (3, 1)]
  | 22, 1 => [(0, 1), (3, 1)]
  | 22, 2 => [(0, 0), (4, 2), (3, 2), (2, 2), (1, 0), (5, 1), (4, 1), (3, 2), (2, 2), (6, 0), (5, 1), (4, 1)]
  | 22, 3 => [(2, 2), (1, 0), (4, 1), (3, 2), (2, 2), (6, 0), (5, 1), (4, 1)]
  | 22, 4 => [(0, 0), (3, 2), (6, 2)]
  | 22, 5 => [(2, 1), (1, 1), (3, 0), (2, 1), (4, 0), (7, 1), (6, 2)]
  | 22, 6 => [(0, 0), (3, 2), (2, 2), (1, 0), (4, 1), (3, 2), (2, 2), (6, 0), (5, 1), (4, 1), (8, 2), (7, 0), (10, 1)]
  | 22, 7 => [(2, 1), (1, 1), (4, 0), (3, 0), (2, 1), (5, 2), (4, 0), (7, 1), (6, 2), (8, 1), (10, 0)]
  | 22, 8 => [(0, 0), (3, 2), (6, 2), (8, 1), (10, 0)]
  | 23, 0 => [(3, 0), (2, 0), (6, 2), (5, 2), (4, 0), (7, 1), (6, 2), (5, 2)]
  | 23, 1 => [(2, 0), (1, 0), (0, 0), (4, 2), (3, 2), (2, 0), (5, 2), (8, 2)]
  | 23, 2 => [(3, 1), (2, 2), (4, 0), (6, 2), (5, 2), (7, 1)]
  | 23, 3 => [(2, 0), (1, 0), (0, 0), (3, 2), (2, 2), (6, 2), (5, 2), (7, 1)]
  | 23, 4 => [(0, 2), (2, 1), (1, 2), (3, 1), (2, 1), (5, 2), (8, 2)]
  | 23, 5 => [(0, 2), (2, 1), (1, 2), (5, 2), (4, 0), (3, 1), (2, 1), (7, 1), (6, 2), (5, 2)]
  | 23, 6 => [(2, 2), (9, 0), (8, 1), (7, 1), (11, 2), (10, 0)]
  | 23, 7 => [(0, 2), (2, 1), (1, 2), (3, 1), (2, 1), (7, 0), (8, 2), (12, 1)]
  | 23, 8 => [(0, 2), (2, 1), (1, 2), (3, 1), (2, 1), (9, 0), (11, 2), (10, 0), (12, 1)]
  | 24, 0 => [(1, 0), (2, 2), (4, 1), (3, 1), (5, 0)]
  | 24, 1 => [(3, 1), (6, 0), (5, 0)]
  | 24, 2 => [(2, 1), (1, 1), (5, 2), (4, 0)]
  | 24, 3 => [(2, 1), (1, 1), (6, 0)]
  | 24, 4 => [(3, 0), (5, 2), (4, 0), (6, 1)]
  | 24, 5 => [(1, 0), (3, 2), (2, 2), (6, 1)]
  | 24, 6 => [(3, 0), (2, 1), (1, 1), (5, 2), (4, 0), (8, 2), (10, 1), (9, 1), (12, 0), (11, 0), (10, 1)]
  | 24, 7 => [(1, 0), (2, 2), (6, 1), (10, 2), (9, 0), (8, 0), (11, 2), (10, 2), (12, 1)]
  | 24, 8 => [(3, 0), (5, 2), (4, 0), (6, 1)]
  | 25, 0 => [(0, 2), (1, 1), (2, 1), (5, 0), (4, 0), (7, 2), (6, 2), (8, 1)]
  | 25, 1 => [(2, 1), (5, 1)]
  | 25, 2 => [(3, 2), (2, 2), (1, 0), (0, 0), (5, 1), (8, 1)]
  | 25, 3 => [(3, 1), (2, 2), (1, 0), (0, 0), (4, 0), (6, 2)]
  | 25, 4 => [(2, 0), (6, 2)]
  | 25, 5 => [(0, 2), (1, 1), (2, 0), (4, 0), (6, 2)]
  | 25, 6 => [(2, 2), (1, 0), (0, 0), (9, 2), (8, 2), (10, 1), (9, 1)]
  | 25, 7 => [(0, 2), (1, 1), (2, 0), (9, 0), (8, 1), (10, 0)]
  | 25, 8 => [(2, 0), (9, 2)]
  | 26, 0 => []
  | 26, 1 => []
  | 26, 2 => []
  | 26, 3 => []
  | 26, 4 => []
  | 26, 5 => []
  | 26, 6 => [(5, 2), (4, 0), (3, 0), (12, 2), (11, 2), (13, 1), (12, 1)]
  | 26, 7 => [(3, 2), (4, 1), (5, 0), (12, 0), (11, 1), (13, 0)]
  | 26, 8 => [(5, 0), (12, 2)]
  | _, _ => []

/-- the check at the state `s` and the rule `k` -/
def chk (s k : Nat) : Bool :=
  decide ((read s (ruleL k)).1 = (read s (ruleR k)).1) && walk (read s (ruleL k)).2 (path s k) (read s (ruleR k)).2

theorem chk_all : ∀ k, k < 9 → ∀ s, s < 27 → chk s k = true := by decide

theorem chk_sound (s k : Nat) (h : chk s k = true) :
    (read s (ruleL k)).1 = (read s (ruleR k)).1 ∧ MEq (read s (ruleL k)).2 (read s (ruleR k)).2 := by
  unfold chk at h
  cases h1 : decide ((read s (ruleL k)).1 = (read s (ruleR k)).1) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    exact ⟨of_decide_eq_true h1, walk_sound _ _ _ h⟩

theorem ok_rule (k : Nat) (hk : k < 9) (s : Nat) (hs : s < 27) :
    (read s (ruleL k)).1 = (read s (ruleR k)).1 ∧ MEq (read s (ruleL k)).2 (read s (ruleR k)).2 :=
  chk_sound s k (chk_all k hk s hs)

theorem ok_symm {s : Nat} {l r : List L3} (h : (read s l).1 = (read s r).1 ∧ MEq (read s l).2 (read s r).2) :
    (read s r).1 = (read s l).1 ∧ MEq (read s r).2 (read s l).2 :=
  ⟨h.1.symm, Cong.eucl _ _ _ h.2 (Cong.refl _)⟩

/-- each cube clause and each tie of sixth powers, read from each state, ends at one state on both sides, with
outputs tied in `M` -/
theorem sheets_rules (s : Nat) (hs : s < 27) {l r : List L3} (h : CRule l r) :
    (read s l).1 = (read s r).1 ∧ MEq (read s l).2 (read s r).2 := by
  cases h with
  | cube a b hab =>
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact ok_rule 3 (by decide) s hs
    · exact ok_rule 2 (by decide) s hs
    · exact ok_rule 5 (by decide) s hs
    · exact (hab rfl).elim
    · exact ok_rule 4 (by decide) s hs
    · exact ok_rule 0 (by decide) s hs
    · exact ok_rule 1 (by decide) s hs
    · exact (hab rfl).elim
  | sixth a b =>
    cases a <;> cases b
    · exact ⟨rfl, Cong.refl _⟩
    · exact ok_rule 7 (by decide) s hs
    · exact ok_symm (ok_rule 6 (by decide) s hs)
    · exact ok_symm (ok_rule 7 (by decide) s hs)
    · exact ⟨rfl, Cong.refl _⟩
    · exact ok_symm (ok_rule 8 (by decide) s hs)
    · exact ok_rule 6 (by decide) s hs
    · exact ok_rule 8 (by decide) s hs
    · exact ⟨rfl, Cong.refl _⟩

/-- the merge's third letter: `x ↦ z ↦ y ↦ x` -/
def rho : L3 → L3
  | .T => .B
  | .B => .F
  | .F => .T

/-- the paths in `M` from the outputs of `μ(a)` to `a ddd` -/
def muPath : L3 → List (Nat × Nat)
  | .T => [(1, 0), (4, 2), (3, 0)]
  | .F => [(0, 0), (2, 2), (1, 0), (4, 1), (5, 0)]
  | .B => [(2, 2), (1, 0), (4, 1), (5, 0)]

/-- the check of `μ(a)` -/
def muChk (a : L3) : Bool :=
  decide ((read 0 [a, a, rho a]).1 = 0) && walk (read 0 [a, a, rho a]).2 (muPath a) (a :: lapM)

theorem mu_chk : muChk .T = true ∧ muChk .F = true ∧ muChk .B = true := by decide

/-- the merge `μ(a) = a a ρ(a)`, read from the state `0`, returns to `0` and writes `a ddd` -/
theorem mu_read (a : L3) : (read 0 [a, a, rho a]).1 = 0 ∧ MEq (read 0 [a, a, rho a]).2 (a :: lapM) := by
  have h : muChk a = true := by
    cases a
    · exact mu_chk.2.1
    · exact mu_chk.2.2
    · exact mu_chk.1
  unfold muChk at h
  cases h1 : decide ((read 0 [a, a, rho a]).1 = 0) with
  | false => rw [h1] at h; cases h
  | true =>
    rw [h1] at h
    exact ⟨of_decide_eq_true h1, walk_sound _ _ _ h⟩

/-- `zzyyxx`, `xxzzyy`, `yyxxzz` are the lap in `M` -/
theorem doubled_lap :
    MEq [.B, .B, .F, .F, .T, .T] lapM ∧ MEq [.T, .T, .B, .B, .F, .F] lapM ∧ MEq [.F, .F, .T, .T, .B, .B] lapM :=
  ⟨walk_sound _ [(1, 0), (0, 0), (3, 2), (2, 0)] _ (by decide), walk_sound _ [(1, 2), (0, 0), (3, 1), (4, 0)] _ (by decide),
    walk_sound _ [(1, 1), (3, 0), (2, 0), (4, 0)] _ (by decide)⟩

#print axioms dw_pair
#print axioms rstep_sound
#print axioms walk_sound
#print axioms nxt_lt
#print axioms nxt_inj
#print axioms lab_odd
#print axioms chk_all
#print axioms chk_sound
#print axioms ok_rule
#print axioms ok_symm
#print axioms sheets_rules
#print axioms mu_chk
#print axioms mu_read
#print axioms doubled_lap

end Tristar3.Meta
