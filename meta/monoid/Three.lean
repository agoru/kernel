module

public import Scales

/-!
# Bridge: what a tie of two words of three letters derives

**A bridge**: this file is not a kernel file. `Least11P [(u, v)]` ties the words that the eleven rules (the prelude's
laws in an eleven-law form, `Least11`) derive from the one premise `u ~ v` (`Premise`). This file takes every pair of
words of three letters.

* `Collapse u v`: the eleven rules and the premise tie every two letters; two different ones are enough
  (`collapse_two`).
* `three_iff`: **at two words of three letters the premise ties the letters exactly when their permutations of the
  letters differ and the pair is not `a b a ~ d b d`, with `a`, `b`, `d` the three letters**.
* `three_pairs`, `three_count`: so, of the 351 pairs of distinct words of three letters, 243 have two permutations; the
  letters collapse at 240 of them and stay apart at three, and the other 108 pairs, with one permutation, keep them
  apart.

The collapse is a derivation at each pair, read on strings (`TS` of `Quandle`). A tie of strings goes over to the
strings with the letters exchanged by any letter (`ts_tS`: the cube of that letter passes), so the pairs are taken up to
the permutations of the letters and the exchange of the two words, and a common first or last letter is cancelled. That
leaves the two pairs of two letters and the nineteen of three letters below. For each, a theorem writes a chain of
strings. Each string comes from the one before it by the premise, its letters permuted, or by a clause `b aaa = aaa c`,
at one place; `chainB` checks the chain, and what the two ends share is cancelled.

The other pairs hold in a model of the eleven rules with the letters apart: at one permutation the permutations of the
letters themselves, and at `a b a ~ d b d` three permutations of eight points, in the group `PGL(2, 7)` on its
projective line (`mx`, `my`, `mz`). These three pairs stay so behind any words (`exc_front`).
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
namespace Qn

/-! ## Cancellation on strings, and the letters exchanged -/

section
variable {X : Type} {q : Qd X} {j : Nat} {P : List (Wd X × Wd X)}

/-- a string has a left inverse beside laps -/
theorem inv_l (z : X) : ∀ l : List X, ∃ r n, TS q j P (r ++ l) (lp j z n)
  | [] => ⟨[], 0, ts_refl _⟩
  | a :: l => by
    obtain ⟨r, n, h⟩ := inv_l z l
    refine ⟨r ++ rp a (j + j + kk j), n + 1, ?_⟩
    have e : (r ++ rp a (j + j + kk j)) ++ (a :: l) = r ++ (rp a (kk j + kk j) ++ l) := by
      rw [ap_as, ← lap_eq', ap_as]
      rfl
    rw [e]
    refine ts_trans (ts_l r (ts_trans (ts_r l (ts_lap a z)) (lap_str z l))) ?_
    rw [← ap_as]
    exact ts_trans (ts_r _ h) (ts_symm (lap_str z _))

/-- a common front is cancelled -/
theorem ts_cl {l s t : List X} (h : TS q j P (l ++ s) (l ++ t)) : TS q j P s t := by
  cases l with
  | nil => exact h
  | cons z l =>
    obtain ⟨r, n, k⟩ := inv_l (q := q) (j := j) (P := P) z (z :: l)
    have g := ts_l r h
    rw [← ap_as, ← ap_as] at g
    exact lp_cancel z n (ts_trans (ts_symm (ts_r s k)) (ts_trans g (ts_r t k)))

/-- a string has a right inverse beside laps -/
theorem inv_r (z : X) : ∀ l : List X, ∃ r n, TS q j P (l ++ r) (lp j z n)
  | [] => ⟨[], 0, ts_refl _⟩
  | a :: l => by
    obtain ⟨r, n, h⟩ := inv_r z l
    refine ⟨r ++ rp a (j + j + kk j), n + 1, ?_⟩
    have k := ts_ctx [a] (rp a (j + j + kk j)) h
    have e : (a :: l) ++ (r ++ rp a (j + j + kk j)) = [a] ++ ((l ++ r) ++ rp a (j + j + kk j)) := by
      rw [ap_as]
      rfl
    rw [e]
    refine ts_trans k (ts_trans (ts_l [a] (lp_str z _ n)) ?_)
    rw [← ap_as]
    have e' : [a] ++ rp a (j + j + kk j) = rp a (kk j + kk j) := lap_eq a
    rw [e']
    exact ts_r _ (ts_lap a z)

/-- a common back is cancelled -/
theorem ts_cr {r s t : List X} (h : TS q j P (s ++ r) (t ++ r)) : TS q j P s t := by
  cases r with
  | nil =>
    rw [ap_nil, ap_nil] at h
    exact h
  | cons z l =>
    obtain ⟨r, n, k⟩ := inv_r (q := q) (j := j) (P := P) z (z :: l)
    have g := ts_r r h
    rw [ap_as, ap_as] at g
    exact lp_cancel z n (ts_trans (lp_str z s n) (ts_trans (ts_symm (ts_l s k)) (ts_trans g
      (ts_trans (ts_l t k) (ts_symm (lp_str z t n))))))

/-- the letters of a string exchanged by a letter -/
def tS (q : Qd X) (a : X) : List X → List X
  | [] => []
  | b :: s => q.tw a b :: tS q a s

theorem pass_str (a : X) : ∀ s : List X, TS q j P (rp a (kk j) ++ s) (tS q a s ++ rp a (kk j))
  | [] => ts_of_eq (ap_nil _)
  | b :: s => by
    have k := ts_r s (ts_pass (q := q) (j := j) (P := P) a b)
    rw [ap_as] at k
    exact ts_trans k (ts_l [q.tw a b] (pass_str a s))

/-- **a tie of strings holds with the letters exchanged by any letter** -/
theorem ts_tS (a : X) {s t : List X} (h : TS q j P s t) : TS q j P (tS q a s) (tS q a t) :=
  ts_cr (ts_trans (ts_symm (pass_str a s)) (ts_trans (ts_l _ h) (pass_str a t)))

end

#print axioms inv_l
#print axioms ts_cl
#print axioms inv_r
#print axioms ts_cr
#print axioms pass_str
#print axioms ts_tS

end Qn

open Tristar3 Qn

/-! ## The check of a chain of strings -/

/-- two strings are the same -/
def leq : List G → List G → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: s, b :: t => G.same a b && leq s t

theorem and_t {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h <;> exact ⟨rfl, rfl⟩

theorem or_t {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact .inr h
  · exact .inl rfl

theorem leq_eq : ∀ {s t : List G}, leq s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: s, b :: t, h => by
    rw [G.eq_of_same (and_t h).1, leq_eq (and_t h).2]

/-- `t` is `B` in front of `s` -/
def hdR : List G → List G → List G → Bool
  | [], s, t => leq s t
  | _ :: _, _, [] => false
  | b :: B, s, c :: t => G.same b c && hdR B s t

/-- `s` is `A` in front of a string, `t` is `B` in front of the same string -/
def hdB : List G → List G → List G → List G → Bool
  | [], B, s, t => hdR B s t
  | _ :: _, _, [], _ => false
  | a :: A, B, c :: s, t => G.same a c && hdB A B s t

theorem hdR_eq : ∀ {B s t : List G}, hdR B s t = true → t = B ++ s
  | [], _, _, h => (leq_eq h).symm
  | _ :: _, _, [], h => Bool.noConfusion h
  | _ :: _, _, _ :: _, h => by
    rw [G.eq_of_same (and_t h).1, hdR_eq (and_t h).2]
    rfl

theorem hdB_eq : ∀ {A B s t : List G}, hdB A B s t = true → ∃ r, s = A ++ r ∧ t = B ++ r
  | [], _, s, _, h => ⟨s, rfl, hdR_eq h⟩
  | _ :: _, _, [], _, h => Bool.noConfusion h
  | _ :: _, _, _ :: _, _, h => by
    obtain ⟨r, e, f⟩ := hdB_eq (and_t h).2
    exact ⟨r, by rw [G.eq_of_same (and_t h).1, e]; rfl, f⟩

/-- the letters of a string permuted: exchanged by the letters of `w`, one after another -/
def twn : List G → List G → List G
  | [], s => s
  | a :: w, s => tS qd3 a (twn w s)

/-- six strings, one for each permutation of the letters -/
def six : List (List G) := [[], [.x], [.y], [.z], [.x, .y], [.y, .x]]

/-- a test that holds at some member of a list -/
def anyB {A : Type} (f : A → Bool) : List A → Bool
  | [] => false
  | a :: l => f a || anyB f l

theorem anyB_ex {A : Type} {f : A → Bool} : ∀ {l : List A}, anyB f l = true → ∃ a, f a = true
  | [], h => Bool.noConfusion h
  | a :: _, h => match or_t h with
    | .inl k => ⟨a, k⟩
    | .inr k => anyB_ex k

/-- one step at the front: the premise `u ~ v`, its letters permuted, or a clause, either way -/
def rulB (u v s t : List G) : Bool :=
  anyB (fun w => hdB (twn w u) (twn w v) s t || hdB (twn w v) (twn w u) s t) six ||
    anyB (fun a => anyB (fun b =>
      hdB [b, a, a, a] [a, a, a, G.tws a b] s t || hdB [a, a, a, G.tws a b] [b, a, a, a] s t)
      [G.x, .y, .z]) [G.x, .y, .z]

/-- one step at one place -/
def stepB (u v : List G) : List G → List G → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: s, b :: t => rulB u v (a :: s) (b :: t) || (G.same a b && stepB u v s t)

/-- each string of a chain comes from the one before it by one step -/
def chainB (u v : List G) : List G → List (List G) → Bool
  | _, [] => true
  | s, t :: c => stepB u v s t && chainB u v t c

/-- the last string of a chain -/
def last : List G → List (List G) → List G
  | s, [] => s
  | _, t :: c => last t c

section
variable {P : List (Wd G × Wd G)}

theorem twn_ts {s t : List G} (h : TS qd3 1 P s t) : ∀ w : List G, TS qd3 1 P (twn w s) (twn w t)
  | [] => h
  | a :: w => ts_tS a (twn_ts h w)

theorem hdB_ts {A B s t : List G} (h : TS qd3 1 P A B) (k : hdB A B s t = true) : TS qd3 1 P s t := by
  obtain ⟨r, e, f⟩ := hdB_eq k
  rw [e, f]
  exact ts_r r h

theorem rulB_ts {u v s t : List G} (h : TS qd3 1 P u v) (k : rulB u v s t = true) : TS qd3 1 P s t := by
  cases or_t k with
  | inl k =>
    obtain ⟨w, k⟩ := anyB_ex k
    cases or_t k with
    | inl k => exact hdB_ts (twn_ts h w) k
    | inr k => exact hdB_ts (ts_symm (twn_ts h w)) k
  | inr k =>
    obtain ⟨a, k⟩ := anyB_ex k
    obtain ⟨b, k⟩ := anyB_ex k
    cases or_t k with
    | inl k => exact hdB_ts (ts_tab (q := qd3) (j := 1) a b) k
    | inr k => exact hdB_ts (ts_symm (ts_tab (q := qd3) (j := 1) a b)) k

theorem stepB_ts {u v : List G} (h : TS qd3 1 P u v) : ∀ {s t : List G}, stepB u v s t = true → TS qd3 1 P s t
  | [], _, k => Bool.noConfusion k
  | _ :: _, [], k => Bool.noConfusion k
  | a :: s, b :: t, k => by
    cases or_t k with
    | inl k => exact rulB_ts h k
    | inr k =>
      rw [G.eq_of_same (and_t k).1]
      exact ts_l [b] (stepB_ts h (and_t k).2)

theorem chainB_ts {u v : List G} (h : TS qd3 1 P u v) : ∀ {c : List (List G)} {s : List G},
    chainB u v s c = true → TS qd3 1 P s (last s c)
  | [], _, _ => ts_refl _
  | _ :: _, _, k => ts_trans (stepB_ts h (and_t k).1) (chainB_ts h (and_t k).2)

/-- a chain of strings that the check accepts ties its two ends -/
theorem chain {u v : List G} (h : TS qd3 1 P u v) (s : List G) (c : List (List G)) (k : chainB u v s c = true) :
    TS qd3 1 P s (last s c) := chainB_ts h k

/-! ## The letters tied -/

/-- the three letters are tied -/
def Col (P : List (Wd G × Wd G)) : Prop := TS qd3 1 P [.x] [.y] ∧ TS qd3 1 P [.y] [.z]

/-- two letters tied tie the third -/
theorem col_one {a b : G} (n : a ≠ b) (h : TS qd3 1 P [a] [b]) : Col P := by
  have k : TS qd3 1 P [G.tws a a] [G.tws a b] := ts_tS a h
  cases a <;> cases b
  · exact absurd rfl n
  · exact ⟨h, ts_trans (ts_symm h) k⟩
  · exact ⟨k, ts_trans (ts_symm k) h⟩
  · exact ⟨ts_symm h, k⟩
  · exact absurd rfl n
  · exact ⟨ts_symm k, h⟩
  · exact ⟨ts_trans (ts_symm h) k, ts_symm k⟩
  · exact ⟨ts_trans (ts_symm k) h, ts_symm h⟩
  · exact absurd rfl n

/-- each pair of a list, tied, ties the letters -/
def AllC (P : List (Wd G × Wd G)) : List (List G × List G) → Prop
  | [] => True
  | p :: l => (TS qd3 1 P p.1 p.2 → Col P) ∧ AllC P l

/-- a pair is in a list -/
def memB (u v : List G) : List (List G × List G) → Bool
  | [] => false
  | p :: l => (leq p.1 u && leq p.2 v) || memB u v l

/-- a pair is in a list, its letters permuted and its two strings perhaps exchanged -/
def fndB (l : List (List G × List G)) (u v : List G) : Bool :=
  anyB (fun w => memB (twn w u) (twn w v) l || memB (twn w v) (twn w u) l) six

theorem memB_col {u v : List G} : ∀ {l : List (List G × List G)}, AllC P l → memB u v l = true →
    TS qd3 1 P u v → Col P
  | [], _, k, _ => Bool.noConfusion k
  | _ :: _, c, k, h => by
    cases or_t k with
    | inl k =>
      rw [← leq_eq (and_t k).1, ← leq_eq (and_t k).2] at h
      exact c.1 h
    | inr k => exact memB_col c.2 k h

theorem fndB_col {u v : List G} {l : List (List G × List G)} (c : AllC P l) (k : fndB l u v = true)
    (h : TS qd3 1 P u v) : Col P := by
  obtain ⟨w, k⟩ := anyB_ex k
  cases or_t k with
  | inl k => exact memB_col c k (twn_ts h w)
  | inr k => exact memB_col c k (ts_symm (twn_ts h w))

/-- the value of a test decides it -/
instance (priority := high) decB : ∀ b : Bool, Decidable (b = true)
  | true => isTrue rfl
  | false => isFalse fun h => Bool.noConfusion h

/-- a test holds at every letter -/
def allG (f : G → Bool) : Bool := f .x && (f .y && f .z)

theorem allG_at {f : G → Bool} (h : allG f = true) : ∀ a, f a = true
  | .x => (and_t h).1
  | .y => (and_t (and_t h).2).1
  | .z => (and_t (and_t h).2).2

/-- a permutation is the identity -/
def pmE : Pm → Bool
  | .e => true
  | .tx => false
  | .ty => false
  | .tz => false
  | .tn => false
  | .tm => false

/-- two permutations are the same -/
def pmB (p q : Pm) : Bool := pmE (S3.mul p (S3.inv q))

theorem pmB_iff (p q : Pm) : pmB p q = true ↔ p = q := by
  cases p <;> cases q <;> constructor <;> intro h <;> cases h <;> rfl

/-! ### Two letters -/

/-- `xx = yz`: `xxxy = zxxx = yyxx = yyzy = yxxy` -/
theorem col_xx_yz (h : TS qd3 1 P [G.x, .x] [G.y, .z]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cr (s := [G.x]) (t := [G.y]) (r := [G.x, .x, .y]) (chain h [G.x, .x,
    .x, .y] [[G.z, .x, .x, .x], [G.y, .y, .x, .x], [G.y, .y, .z, .y], [G.y, .x, .x, .y]] rfl))

/-- `xy = yx`: `xxxy = zxxx = xzxx = xxzx = xxxz` -/
theorem col_xy_yx (h : TS qd3 1 P [G.x, .y] [G.y, .x]) : Col P :=
  col_one (a := .y) (b := .z) (nomatch ·) (ts_cl (l := [G.x, .x, .x]) (chain h [G.x, .x, .x, .y] [[G.z, .x, .x, .x],
    [G.x, .z, .x, .x], [G.x, .x, .z, .x], [G.x, .x, .x, .z]] rfl))

/-- the pairs of two letters, up to a permutation of the letters and the exchange of the two words -/
def reps2 : List (List G × List G) :=
  [([G.x, .x], [G.y, .z]),
   ([G.x, .y], [G.y, .x])]

theorem reps2_all : AllC P reps2 :=
  ⟨col_xx_yz, col_xy_yx, trivial⟩

/-- the pairs of two letters: one permutation, a common end, or in the list -/
theorem all2 : (allG fun b => allG fun c => allG fun e => allG fun f =>
    pmB (hp [b, c]) (hp [e, f]) || (G.same b e || (G.same c f || fndB reps2 [b, c] [e, f]))) = true := by
  decide +kernel

/-- two strings of two letters with two permutations, tied, tie the letters -/
theorem two_col {b c e f : G} (n : hp [b, c] ≠ hp [e, f]) (h : TS qd3 1 P [b, c] [e, f]) : Col P := by
  cases or_t (allG_at (allG_at (allG_at (allG_at all2 b) c) e) f) with
  | inl k => exact absurd ((pmB_iff _ _).1 k) n
  | inr k =>
  cases or_t k with
  | inl k =>
    have k := G.eq_of_same k
    rw [k] at h n
    exact col_one (fun i => n (by rw [i])) (ts_cl (l := [e]) h)
  | inr k =>
    cases or_t k with
    | inl k =>
      have k := G.eq_of_same k
      rw [k] at h n
      exact col_one (fun i => n (by rw [i])) (ts_cr (s := [b]) (t := [e]) (r := [f]) h)
    | inr k => exact fndB_col reps2_all k h

/-! ### Three letters -/

/-- `xxx = yxy`: `xxxy = zxxx = zyxy` -/
theorem col_xxx_yxy (h : TS qd3 1 P [G.x, .x, .x] [G.y, .x, .y]) : Col P :=
  two_col (b := .x) (c := .x) (e := .z) (f := .y) (nomatch ·) (ts_cr (s := [G.x, .x]) (t := [G.z, .y]) (r := [G.x,
    .y]) (chain h [G.x, .x, .x, .y] [[G.z, .x, .x, .x], [G.z, .y, .x, .y]] rfl))

/-- `xxx = yyy`: `xxxx = yyyx = zyyy = zxxx` -/
theorem col_xxx_yyy (h : TS qd3 1 P [G.x, .x, .x] [G.y, .y, .y]) : Col P :=
  col_one (a := .x) (b := .z) (nomatch ·) (ts_cr (s := [G.x]) (t := [G.z]) (r := [G.x, .x, .x]) (chain h [G.x, .x,
    .x, .x] [[G.y, .y, .y, .x], [G.z, .y, .y, .y], [G.z, .x, .x, .x]] rfl))

/-- `xxx = yyz`: `xxxy = zxxx = zzzy = xxyy` -/
theorem col_xxx_yyz (h : TS qd3 1 P [G.x, .x, .x] [G.y, .y, .z]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cl (l := [G.x, .x]) (ts_cr (s := [G.x, .x, .x]) (t := [G.x, .x, .y]) (r
    := [G.y]) (chain h [G.x, .x, .x, .y] [[G.z, .x, .x, .x], [G.z, .z, .z, .y], [G.x, .x, .y, .y]] rfl)))

/-- `xxx = yzz`: `xxyy = xzzz = zzzy = xyyy` -/
theorem col_xxx_yzz (h : TS qd3 1 P [G.x, .x, .x] [G.y, .z, .z]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cl (l := [G.x]) (ts_cr (s := [G.x, .x]) (t := [G.x, .y]) (r := [G.y,
    .y]) (chain h [G.x, .x, .y, .y] [[G.x, .z, .z, .z], [G.z, .z, .z, .y], [G.x, .y, .y, .y]] rfl)))

/-- `xxy = yxz`: `xxyzz = yxzzz = yzzzy = zzzxy = zzxxz = xzyxz = xyyzz` -/
theorem col_xxy_yxz (h : TS qd3 1 P [G.x, .x, .y] [G.y, .x, .z]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cl (l := [G.x]) (ts_cr (s := [G.x, .x]) (t := [G.x, .y]) (r := [G.y,
    .z, .z]) (chain h [G.x, .x, .y, .z, .z] [[G.y, .x, .z, .z, .z], [G.y, .z, .z, .z, .y], [G.z, .z, .z, .x, .y],
      [G.z, .z, .x, .x, .z], [G.x, .z, .y, .x, .z], [G.x, .y, .y, .z, .z]] rfl)))

/-- `xxy = yyx`: `xyyyzx = xxyyyx = yyxyyx = yyxxxy = yyzxxx = zzyxxx = zzxxxz = xxzxxz = xxzzzx = xzzzyx = xzyyzx` -/
theorem col_xxy_yyx (h : TS qd3 1 P [G.x, .x, .y] [G.y, .y, .x]) : Col P :=
  col_one (a := .y) (b := .z) (nomatch ·) (ts_cl (l := [G.x]) (ts_cr (s := [G.x, .y]) (t := [G.x, .z]) (r := [G.y,
    .y, .z, .x]) (chain h [G.x, .y, .y, .y, .z, .x] [[G.x, .x, .y, .y, .y, .x], [G.y, .y, .x, .y, .y, .x], [G.y, .y,
      .x, .x, .x, .y], [G.y, .y, .z, .x, .x, .x], [G.z, .z, .y, .x, .x, .x], [G.z, .z, .x, .x, .x, .z], [G.x, .x, .z,
        .x, .x, .z], [G.x, .x, .z, .z, .z, .x], [G.x, .z, .z, .z, .y, .x], [G.x, .z, .y, .y, .z, .x]] rfl)))

/-- `xxy = yyz`: `xyyxzx = xxxzzx = xxxyyz = zxxxyz = zzxxxz = xxyxxz = xxyyyx = xyyyzx` -/
theorem col_xxy_yyz (h : TS qd3 1 P [G.x, .x, .y] [G.y, .y, .z]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cl (l := [G.x, .y, .y]) (ts_cr (s := [G.x, .y, .y, .x]) (t := [G.x, .y,
    .y, .y]) (r := [G.z, .x]) (chain h [G.x, .y, .y, .x, .z, .x] [[G.x, .x, .x, .z, .z, .x], [G.x, .x, .x, .y, .y,
      .z], [G.z, .x, .x, .x, .y, .z], [G.z, .z, .x, .x, .x, .z], [G.x, .x, .y, .x, .x, .z], [G.x, .x, .y, .y, .y,
        .x], [G.x, .y, .y, .y, .z, .x]] rfl)))

/-- `xxy = yzx`: `xxyy = yzxy = yyyz = xyyy` -/
theorem col_xxy_yzx (h : TS qd3 1 P [G.x, .x, .y] [G.y, .z, .x]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cl (l := [G.x]) (ts_cr (s := [G.x, .x]) (t := [G.x, .y]) (r := [G.y,
    .y]) (chain h [G.x, .x, .y, .y] [[G.y, .z, .x, .y], [G.y, .y, .y, .z], [G.x, .y, .y, .y]] rfl)))

/-- `xxy = zxx`: `xxxy = zxxx = xxyx` -/
theorem col_xxy_zxx (h : TS qd3 1 P [G.x, .x, .y] [G.z, .x, .x]) : Col P :=
  two_col (b := .x) (c := .y) (e := .y) (f := .x) (nomatch ·) (ts_cl (l := [G.x, .x]) (chain h [G.x, .x, .x, .y]
    [[G.z, .x, .x, .x], [G.x, .x, .y, .x]] rfl))

/-- `xxy = zyz`: `xxxyy = xzyzy = xzxxz = yyzxz = yyyyx = yzyyy = xxzyy` -/
theorem col_xxy_zyz (h : TS qd3 1 P [G.x, .x, .y] [G.z, .y, .z]) : Col P :=
  col_one (a := .x) (b := .z) (nomatch ·) (ts_cl (l := [G.x, .x]) (ts_cr (s := [G.x, .x, .x]) (t := [G.x, .x, .z]) (r
    := [G.y, .y]) (chain h [G.x, .x, .x, .y, .y] [[G.x, .z, .y, .z, .y], [G.x, .z, .x, .x, .z], [G.y, .y, .z, .x,
      .z], [G.y, .y, .y, .y, .x], [G.y, .z, .y, .y, .y], [G.x, .x, .z, .y, .y]] rfl)))

/-- `xyx = yxz`: `xxxxy = xzxxx = zxyxx = zyxzx = zyzxy = yzxxy` -/
theorem col_xyx_yxz (h : TS qd3 1 P [G.x, .y, .x] [G.y, .x, .z]) : Col P :=
  two_col (b := .x) (c := .x) (e := .y) (f := .z) (nomatch ·) (ts_cr (s := [G.x, .x]) (t := [G.y, .z]) (r := [G.x,
    .x, .y]) (chain h [G.x, .x, .x, .x, .y] [[G.x, .z, .x, .x, .x], [G.z, .x, .y, .x, .x], [G.z, .y, .x, .z, .x],
      [G.z, .y, .z, .x, .y], [G.y, .z, .x, .x, .y]] rfl))

/-- `xyx = yzy`: `xxxxy = xzxxx = yxyxx = yzxzx = yzyxy = xyxxy` -/
theorem col_xyx_yzy (h : TS qd3 1 P [G.x, .y, .x] [G.y, .z, .y]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cl (l := [G.x]) (ts_cr (s := [G.x, .x]) (t := [G.x, .y]) (r := [G.x,
    .x, .y]) (chain h [G.x, .x, .x, .x, .y] [[G.x, .z, .x, .x, .x], [G.y, .x, .y, .x, .x], [G.y, .z, .x, .z, .x],
      [G.y, .z, .y, .x, .y], [G.x, .y, .x, .x, .y]] rfl)))

/-- `xyx = yzz`: `xxyyy = xzxzy = zyyzy = zyzxx = yxxxx = xxxzx = xxzyy` -/
theorem col_xyx_yzz (h : TS qd3 1 P [G.x, .y, .x] [G.y, .z, .z]) : Col P :=
  col_one (a := .y) (b := .z) (nomatch ·) (ts_cl (l := [G.x, .x]) (ts_cr (s := [G.x, .x, .y]) (t := [G.x, .x, .z]) (r
    := [G.y, .y]) (chain h [G.x, .x, .y, .y, .y] [[G.x, .z, .x, .z, .y], [G.z, .y, .y, .z, .y], [G.z, .y, .z, .x,
      .x], [G.y, .x, .x, .x, .x], [G.x, .x, .x, .z, .x], [G.x, .x, .z, .y, .y]] rfl)))

/-- `xyx = zxy`: `xyyyy = yyyzy = yyxyz = yzyxz = xyzxz = xyyzx` -/
theorem col_xyx_zxy (h : TS qd3 1 P [G.x, .y, .x] [G.z, .x, .y]) : Col P :=
  two_col (b := .y) (c := .y) (e := .z) (f := .x) (nomatch ·) (ts_cl (l := [G.x, .y, .y]) (chain h [G.x, .y, .y, .y,
    .y] [[G.y, .y, .y, .z, .y], [G.y, .y, .x, .y, .z], [G.y, .z, .y, .x, .z], [G.x, .y, .z, .x, .z], [G.x, .y, .y,
      .z, .x]] rfl))

/-- `xyy = yxx`: `xyzzyx = xzyyyx = xyyyxx = yxxyxx = yxxxyy = xxxzyy = xxxyzz = zxxxzz = xzzxzz = xzzzxx = xyzzzx` -/
theorem col_xyy_yxx (h : TS qd3 1 P [G.x, .y, .y] [G.y, .x, .x]) : Col P :=
  col_one (a := .y) (b := .z) (nomatch ·) (ts_cl (l := [G.x, .y, .z, .z]) (ts_cr (s := [G.x, .y, .z, .z, .y]) (t :=
    [G.x, .y, .z, .z, .z]) (r := [G.x]) (chain h [G.x, .y, .z, .z, .y, .x] [[G.x, .z, .y, .y, .y, .x], [G.x, .y, .y,
      .y, .x, .x], [G.y, .x, .x, .y, .x, .x], [G.y, .x, .x, .x, .y, .y], [G.x, .x, .x, .z, .y, .y], [G.x, .x, .x, .y,
        .z, .z], [G.z, .x, .x, .x, .z, .z], [G.x, .z, .z, .x, .z, .z], [G.x, .z, .z, .z, .x, .x], [G.x, .y, .z, .z,
          .z, .x]] rfl)))

/-- `xyy = yzx`: `xxxy = zxxx = xyzx = xxyy` -/
theorem col_xyy_yzx (h : TS qd3 1 P [G.x, .y, .y] [G.y, .z, .x]) : Col P :=
  col_one (a := .x) (b := .y) (nomatch ·) (ts_cl (l := [G.x, .x]) (ts_cr (s := [G.x, .x, .x]) (t := [G.x, .x, .y]) (r
    := [G.y]) (chain h [G.x, .x, .x, .y] [[G.z, .x, .x, .x], [G.x, .y, .z, .x], [G.x, .x, .y, .y]] rfl)))

/-- `xyy = yzz`: `xyxzzx = xyyxxx = yzzxxx = yzxxxy = yxxxyy = xzzxyy = xzzzxx = xyzzzx` -/
theorem col_xyy_yzz (h : TS qd3 1 P [G.x, .y, .y] [G.y, .z, .z]) : Col P :=
  col_one (a := .x) (b := .z) (nomatch ·) (ts_cl (l := [G.x, .y]) (ts_cr (s := [G.x, .y, .x]) (t := [G.x, .y, .z]) (r
    := [G.z, .z, .x]) (chain h [G.x, .y, .x, .z, .z, .x] [[G.x, .y, .y, .x, .x, .x], [G.y, .z, .z, .x, .x, .x], [G.y,
      .z, .x, .x, .x, .y], [G.y, .x, .x, .x, .y, .y], [G.x, .z, .z, .x, .y, .y], [G.x, .z, .z, .z, .x, .x], [G.x, .y,
        .z, .z, .z, .x]] rfl)))

/-- `xyy = zyx`: `xxyyz = xzyxz = xzzxx = yzxxx = yxxxy = xxxzy = xxyzz` -/
theorem col_xyy_zyx (h : TS qd3 1 P [G.x, .y, .y] [G.z, .y, .x]) : Col P :=
  col_one (a := .y) (b := .z) (nomatch ·) (ts_cl (l := [G.x, .x, .y]) (ts_cr (s := [G.x, .x, .y, .y]) (t := [G.x, .x,
    .y, .z]) (r := [G.z]) (chain h [G.x, .x, .y, .y, .z] [[G.x, .z, .y, .x, .z], [G.x, .z, .z, .x, .x], [G.y, .z, .x,
      .x, .x], [G.y, .x, .x, .x, .y], [G.x, .x, .x, .z, .y], [G.x, .x, .y, .z, .z]] rfl)))

/-- `xyz = yzx`: `xxxyz = zxxxz = zyxxx = xzyxx = xxzyx = xxxzy` -/
theorem col_xyz_yzx (h : TS qd3 1 P [G.x, .y, .z] [G.y, .z, .x]) : Col P :=
  two_col (b := .y) (c := .z) (e := .z) (f := .y) (nomatch ·) (ts_cl (l := [G.x, .x, .x]) (chain h [G.x, .x, .x, .y,
    .z] [[G.z, .x, .x, .x, .z], [G.z, .y, .x, .x, .x], [G.x, .z, .y, .x, .x], [G.x, .x, .z, .y, .x], [G.x, .x, .x,
      .z, .y]] rfl))

/-- the pairs of three letters with two permutations and no letter in common at either end, but for `a b a ~ d b d`,
up to a permutation of the letters and the exchange of the two words -/
def reps3 : List (List G × List G) :=
  [([G.x, .x, .x], [G.y, .x, .y]),
   ([G.x, .x, .x], [G.y, .y, .y]),
   ([G.x, .x, .x], [G.y, .y, .z]),
   ([G.x, .x, .x], [G.y, .z, .z]),
   ([G.x, .x, .y], [G.y, .x, .z]),
   ([G.x, .x, .y], [G.y, .y, .x]),
   ([G.x, .x, .y], [G.y, .y, .z]),
   ([G.x, .x, .y], [G.y, .z, .x]),
   ([G.x, .x, .y], [G.z, .x, .x]),
   ([G.x, .x, .y], [G.z, .y, .z]),
   ([G.x, .y, .x], [G.y, .x, .z]),
   ([G.x, .y, .x], [G.y, .z, .y]),
   ([G.x, .y, .x], [G.y, .z, .z]),
   ([G.x, .y, .x], [G.z, .x, .y]),
   ([G.x, .y, .y], [G.y, .x, .x]),
   ([G.x, .y, .y], [G.y, .z, .x]),
   ([G.x, .y, .y], [G.y, .z, .z]),
   ([G.x, .y, .y], [G.z, .y, .x]),
   ([G.x, .y, .z], [G.y, .z, .x])]

theorem reps3_all : AllC P reps3 :=
  ⟨col_xxx_yxy, col_xxx_yyy, col_xxx_yyz, col_xxx_yzz, col_xxy_yxz, col_xxy_yyx, col_xxy_yyz, col_xxy_yzx,
    col_xxy_zxx, col_xxy_zyz, col_xyx_yxz, col_xyx_yzy, col_xyx_yzz, col_xyx_zxy, col_xyy_yxx, col_xyy_yzx,
      col_xyy_yzz, col_xyy_zyx, col_xyz_yzx, trivial⟩

/-- the pair `a b a ~ d b d` at three letters `a`, `b`, `d` -/
def Exc (a b c d e f : G) : Prop := a = c ∧ d = f ∧ b = e ∧ a ≠ b ∧ b ≠ d ∧ a ≠ d

/-- the test of `Exc` -/
def excB (a b c d e f : G) : Bool :=
  G.same a c && (G.same d f && (G.same b e && (!G.same a b && (!G.same b d && !G.same a d))))

theorem excB_iff (a b c d e f : G) : excB a b c d e f = true ↔ Exc a b c d e f := by
  have n : ∀ {a b : G}, (!G.same a b) = true ↔ a ≠ b := by
    intro a b
    constructor
    · intro h k
      subst k
      rw [G.same_self] at h
      cases h
    · intro h
      cases e : G.same a b
      · rfl
      · exact absurd (G.eq_of_same e) h
  constructor
  · intro h
    exact ⟨G.eq_of_same (and_t h).1, G.eq_of_same (and_t (and_t h).2).1, G.eq_of_same (and_t (and_t (and_t h).2).2).1,
      n.1 (and_t (and_t (and_t (and_t h).2).2).2).1, n.1 (and_t (and_t (and_t (and_t (and_t h).2).2).2).2).1,
      n.1 (and_t (and_t (and_t (and_t (and_t h).2).2).2).2).2⟩
  · intro ⟨e1, e2, e3, n1, n2, n3⟩
    show (G.same a c && (G.same d f && (G.same b e && (!G.same a b && (!G.same b d && !G.same a d))))) = true
    rw [← e1, ← e2, ← e3, G.same_self, G.same_self, G.same_self, n.2 n1, n.2 n2, n.2 n3]
    rfl

/-- the pairs of three letters: one permutation, `a b a` and `d b d`, a common end, or in the list -/
theorem all3 : (allG fun a => allG fun b => allG fun c => allG fun d => allG fun e => allG fun f =>
    pmB (hp [a, b, c]) (hp [d, e, f]) || (excB a b c d e f ||
      (G.same a d || (G.same c f || fndB reps3 [a, b, c] [d, e, f])))) = true := by
  decide +kernel

/-- **two strings of three letters with two permutations, tied, tie the letters**, but for `a b a ~ d b d` -/
theorem three_col {a b c d e f : G} (n : hp [a, b, c] ≠ hp [d, e, f]) (x : ¬ Exc a b c d e f)
    (h : TS qd3 1 P [a, b, c] [d, e, f]) : Col P := by
  cases or_t (allG_at (allG_at (allG_at (allG_at (allG_at (allG_at all3 a) b) c) d) e) f) with
  | inl k => exact absurd ((pmB_iff _ _).1 k) n
  | inr k =>
  cases or_t k with
  | inl k => exact absurd ((excB_iff a b c d e f).1 k) x
  | inr k =>
  cases or_t k with
  | inl k =>
    have k := G.eq_of_same k
    rw [k] at h n
    exact two_col (fun i => n (congrArg (Pm.comp (tau d)) i)) (ts_cl (l := [d]) h)
  | inr k =>
    cases or_t k with
    | inl k =>
      have k := G.eq_of_same k
      rw [k] at h n
      refine two_col (fun i => n ?_) (ts_cr (s := [a, b]) (t := [d, e]) (r := [f]) h)
      exact (hp_app [a, b] [f]).trans ((congrArg (Pm.comp · (hp [f])) i).trans (hp_app [d, e] [f]).symm)
    | inr k => exact fndB_col reps3_all k h

end

/-! ## The models with the letters apart -/

set_option genInjectivity false in
/-- eight points: the projective line over the field of seven elements -/
inductive P8 : Type where
  | a | b | c | d | e | f | g | h

/-- three permutations of the eight points -/
def mx : P8 → P8
  | .a => .a
  | .b => .b
  | .c => .e
  | .d => .h
  | .e => .d
  | .f => .g
  | .g => .c
  | .h => .f

def my : P8 → P8
  | .a => .c
  | .b => .e
  | .c => .f
  | .d => .b
  | .e => .a
  | .f => .d
  | .g => .g
  | .h => .h

def mz : P8 → P8
  | .a => .h
  | .b => .f
  | .c => .c
  | .d => .d
  | .e => .g
  | .f => .a
  | .g => .b
  | .h => .e

/-- the permutation of a letter -/
def mg : G → P8 → P8
  | .x => mx
  | .y => my
  | .z => mz

/-- the permutation of a string -/
def ms : List G → P8 → P8
  | [], i => i
  | a :: s, i => mg a (ms s i)

theorem ms_app : ∀ (s t : List G) (i : P8), ms (s ++ t) i = ms s (ms t i)
  | [], _, _ => rfl
  | a :: s, t, i => congrArg (mg a) (ms_app s t i)

theorem mg_six : ∀ (a : G) (i : P8), ms [a, a, a, a, a, a] i = i := by
  intro a i
  cases a <;> cases i <;> rfl

theorem mg_inj {a : G} {i k : P8} (h : mg a i = mg a k) : i = k := by
  have e := congrArg (ms [a, a, a, a, a]) h
  have c : ∀ (a : G) (i : P8), ms [a, a, a, a, a] (mg a i) = i := by
    intro a i
    cases a <;> cases i <;> rfl
  rw [c, c] at e
  exact e

theorem ms_inj : ∀ (s : List G) {i k : P8}, ms s i = ms s k → i = k
  | [], _, _, h => h
  | _ :: s, _, _, h => ms_inj s (mg_inj h)

theorem ms_sur : ∀ (s : List G) (i : P8), ∃ k, ms s k = i
  | [], i => ⟨i, rfl⟩
  | a :: s, i => by
    obtain ⟨k, h⟩ := ms_sur s (ms [a, a, a, a, a] i)
    exact ⟨k, (congrArg (mg a) h).trans (mg_six a i)⟩

/-- `a b a ~ d b d` holds at them -/
theorem mg_exc : ∀ (a b d : G), a ≠ b → b ≠ d → a ≠ d → ∀ i : P8, ms [a, b, a] i = ms [d, b, d] i := by
  intro a b d n m k i
  have hn : G.same a b = false := by
    cases e : G.same a b
    · rfl
    · exact absurd (G.eq_of_same e) n
  have hm : G.same b d = false := by
    cases e : G.same b d
    · rfl
    · exact absurd (G.eq_of_same e) m
  have hk : G.same a d = false := by
    cases e : G.same a d
    · rfl
    · exact absurd (G.eq_of_same e) k
  cases a <;> cases b <;> cases d <;> cases hn <;> cases hm <;> cases hk <;> cases i <;> rfl

/-- a letter as a word -/
def ltr : G → Word := G.sel .A .C .B

/-- the word `[a b c]` -/
def w3 (a b c : G) : Word := .tri (ltr a) (ltr b) (ltr c)

theorem str_ltr : ∀ a : G, str (ltr a) = [a]
  | .x => rfl
  | .y => rfl
  | .z => rfl

theorem str_w3 (a b c : G) : str (w3 a b c) = [a, b, c] := by
  show (str (ltr a) ++ str (ltr b)) ++ str (ltr c) = _
  rw [str_ltr, str_ltr, str_ltr]
  rfl

/-- the eleven rules, with the tie of `u` and `v` as a premise, tie every two letters -/
def Collapse (u v : Word) : Prop := ∀ a b : G, Least11P [(u, v)] .C .B .A (ltr a) (ltr b)

/-- a pair of one permutation: the permutations of the letters hold it, with the letters apart -/
theorem heap_apart {u v : Word} (h : hp (str u) = hp (str v)) : ¬ Collapse u v := fun k => by
  have g := k .x .y (fun u v => hp (str u) = hp (str v))
    (fun u v a c h => by
      show hp ((str a ++ str u) ++ str c) = hp ((str a ++ str v) ++ str c)
      rw [hp_app, hp_app, hp_app, hp_app, h])
    (fun a b u v h => by
      change hp ((str a ++ str b) ++ str u) = hp ((str a ++ str b) ++ str v) at h
      exact S3.cancel_l ((hp_app _ _).symm.trans (h.trans (hp_app _ _))))
    (fun a b u v h => by
      change hp ((str u ++ str a) ++ str b) = hp ((str v ++ str a) ++ str b) at h
      rw [app_assoc, app_assoc] at h
      exact S3.cancel_r ((hp_app _ _).symm.trans (h.trans (hp_app _ _))))
    rfl rfl rfl rfl rfl rfl (fun _ _ _ h k => h.trans k.symm)
    (fun a b l d e => by
      show hp (((str a ++ str b) ++ str l) ++ str d ++ str e) = hp ((str a ++ ((str b ++ str l) ++ str d)) ++ str e)
      rw [app_assoc (str a), app_assoc (str a)])
    (fun p m => by
      cases m with
      | head => exact h
      | tail _ m => cases m)
  exact Pm.noConfusion g

/-- a pair with one permutation of the eight points: the three permutations hold it, with the letters apart -/
theorem ms_apart {u v : Word} (h : ∀ i, ms (str u) i = ms (str v) i) : ¬ Collapse u v := fun q => by
  have g := q .x .y (fun u v => ∀ i : P8, ms (str u) i = ms (str v) i)
    (fun u v a c h i => by
      show ms ((str a ++ str u) ++ str c) i = ms ((str a ++ str v) ++ str c) i
      rw [ms_app, ms_app, ms_app, ms_app, h])
    (fun a b u v h i => by
      have h := h i
      change ms ((str a ++ str b) ++ str u) i = ms ((str a ++ str b) ++ str v) i at h
      rw [ms_app, ms_app _ (str v)] at h
      exact ms_inj _ h)
    (fun a b u v h i => by
      obtain ⟨l, e⟩ := ms_sur (str a ++ str b) i
      have h := h l
      change ms ((str u ++ str a) ++ str b) l = ms ((str v ++ str a) ++ str b) l at h
      rw [app_assoc, app_assoc, ms_app, ms_app (str v), e] at h
      exact h)
    (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)
    (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl) (fun i => by cases i <;> rfl)
    (fun _ _ _ h k i => (h i).trans (k i).symm)
    (fun a b l d e i => by
      show ms (((str a ++ str b) ++ str l) ++ str d ++ str e) i = ms ((str a ++ ((str b ++ str l) ++ str d)) ++ str e) i
      rw [app_assoc (str a), app_assoc (str a)])
    (fun p r => by
      cases r with
      | head => exact h
      | tail _ r => cases r)
  exact nomatch g .a

/-- a word with pairs of words in front: `[a b [c d [... w]]]` -/
def fw : List (Word × Word) → Word → Word
  | [], w => w
  | p :: l, w => .tri p.1 p.2 (fw l w)

/-- **the pair `a b a ~ d b d`**: the three permutations of eight points hold it, and hold it behind any pairs of words,
with the letters apart -/
theorem exc_front {a b d : G} (n : a ≠ b) (m : b ≠ d) (k : a ≠ d) (l : List (Word × Word)) :
    ¬ Collapse (fw l (w3 a b a)) (fw l (w3 d b d)) := by
  have h : ∀ (l : List (Word × Word)) (i : P8), ms (str (fw l (w3 a b a))) i = ms (str (fw l (w3 d b d))) i := by
    intro l
    induction l with
    | nil =>
      intro i
      show ms (str (w3 a b a)) i = ms (str (w3 d b d)) i
      rw [str_w3, str_w3]
      exact mg_exc a b d n m k i
    | cons p l ih =>
      intro i
      show ms ((str p.1 ++ str p.2) ++ str (fw l (w3 a b a))) i = ms ((str p.1 ++ str p.2) ++ str (fw l (w3 d b d))) i
      rw [ms_app, ms_app _ (str (fw l (w3 d b d))), ih]
  exact ms_apart (h l)

theorem exc_apart {a b d : G} (n : a ≠ b) (m : b ≠ d) (k : a ≠ d) : ¬ Collapse (w3 a b a) (w3 d b d) :=
  exc_front n m k []

/-! ## The theorem -/

theorem st_w3 (a b c : G) : Qn.st (toW (w3 a b c)) = [a, b, c] := (st_to _).trans (str_w3 a b c)

/-- the letters tied, as strings, are the letters tied -/
theorem col_collapse {u v : Word} (g : Col (toP [(u, v)])) : Collapse u v := by
  intro l r
  refine prem_iff.2 (kd_of_ts ?_)
  rw [st_to, st_to, str_ltr, str_ltr]
  cases l <;> cases r
  · exact ts_refl _
  · exact g.1
  · exact ts_trans g.1 g.2
  · exact ts_symm g.1
  · exact ts_refl _
  · exact g.2
  · exact ts_symm (ts_trans g.1 g.2)
  · exact ts_symm g.2
  · exact ts_refl _

/-- a premise that ties two letters ties them all -/
theorem collapse_two {u v : Word} :
    Collapse u v ↔ ∃ a b : G, a ≠ b ∧ Least11P [(u, v)] .C .B .A (ltr a) (ltr b) := by
  constructor
  · intro h
    exact ⟨.x, .y, fun e => G.noConfusion e, h .x .y⟩
  · intro ⟨a, b, n, h⟩
    have k := ts_word (prem_iff.1 h)
    rw [st_to, st_to, str_ltr, str_ltr] at k
    exact col_collapse (col_one n k)

/-- **the premises of three letters**: the eleven rules and the tie of two words of three letters tie the letters
exactly when the words have two permutations of the letters and are not `a b a` and `d b d` at three letters -/
theorem three_iff (a b c d e f : G) :
    Collapse (w3 a b c) (w3 d e f) ↔ hp [a, b, c] ≠ hp [d, e, f] ∧ ¬ Exc a b c d e f := by
  constructor
  · intro h
    refine ⟨fun k => heap_apart ?_ h, fun x => ?_⟩
    · rw [str_w3, str_w3]
      exact k
    · obtain ⟨e1, e2, e3, n1, n2, n3⟩ := x
      rw [← e1, ← e2, ← e3] at h
      exact exc_apart n1 n2 n3 h
  · intro ⟨n, x⟩
    have p : TS qd3 1 (toP [(w3 a b c, w3 d e f)]) [a, b, c] [d, e, f] := by
      have k := ts_word (q := qd3) (j := 1) (.prem (mem_toP (P := [(w3 a b c, w3 d e f)]) (.head _)))
      rw [st_w3, st_w3] at k
      exact k
    exact col_collapse (three_col n x p)

/-! ## The number of pairs -/

/-- three letters -/
abbrev T3 : Type := G × G × G

/-- the word of a triple -/
def wt (u : T3) : Word := w3 u.1 u.2.1 u.2.2

/-- two triples are the same -/
def tsB (u v : T3) : Bool := G.same u.1 v.1 && (G.same u.2.1 v.2.1 && G.same u.2.2 v.2.2)

theorem tsB_eq : ∀ {u v : T3}, tsB u v = true → u = v
  | (a, b, c), (d, e, f), h => by
    have h1 : a = d := G.eq_of_same (and_t h).1
    have h2 : b = e := G.eq_of_same (and_t (and_t h).2).1
    have h3 : c = f := G.eq_of_same (and_t (and_t h).2).2
    rw [h1, h2, h3]

theorem tsB_self (u : T3) : tsB u u = true := by
  show (G.same _ _ && (G.same _ _ && G.same _ _)) = true
  rw [G.same_self, G.same_self, G.same_self]
  rfl

/-- a triple is in a list -/
def mtB (u : T3) : List T3 → Bool
  | [] => false
  | p :: l => tsB u p || mtB u l

theorem mtB_iff {u : T3} : ∀ {l : List T3}, mtB u l = true ↔ u ∈ l
  | [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | p :: l => by
    constructor
    · intro h
      cases or_t h with
      | inl k =>
        rw [tsB_eq k]
        exact .head _
      | inr k => exact .tail _ (mtB_iff.1 k)
    · intro h
      show (tsB u p || mtB u l) = true
      cases h with
      | head =>
        rw [tsB_self]
        rfl
      | tail _ h =>
        rw [mtB_iff.2 h]
        cases tsB u p <;> rfl

/-- no triple twice in a list -/
def ndB : List T3 → Bool
  | [] => true
  | p :: l => !(mtB p l) && ndB l

theorem ndB_nd : ∀ {l : List T3}, ndB l = true → l.Nodup
  | [], _ => .nil
  | p :: l, h => by
    refine .cons (fun q m e => ?_) (ndB_nd (and_t h).2)
    have k : mtB p l = true := mtB_iff.2 (by rw [e]; exact m)
    have k' := (and_t h).1
    rw [k] at k'
    exact Bool.noConfusion k'

/-- the 27 triples -/
def wd3 : List T3 :=
  let l : List G := [.x, .y, .z]
  l.flatMap fun a => l.flatMap fun b => l.map fun c => (a, b, c)

theorem wd3_all : ∀ u : T3, u ∈ wd3 := by
  have h : (allG fun a => allG fun b => allG fun c => mtB (a, b, c) wd3) = true := by decide +kernel
  intro (a, b, c)
  exact mtB_iff.1 (allG_at (allG_at (allG_at h a) b) c)

theorem wd3_nd : wd3.Nodup := ndB_nd (by decide +kernel)

section
variable {A : Type}

/-- the pairs of two members of a list, the first before the second -/
def prs : List A → List (A × A)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ prs l

/-- the members of a list that pass a test -/
def flt (f : A → Bool) : List A → List A
  | [] => []
  | a :: l => cond (f a) (a :: flt f l) (flt f l)

theorem flt_mem {f : A → Bool} {a : A} : ∀ {l : List A}, a ∈ flt f l ↔ a ∈ l ∧ f a = true
  | [] => ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩
  | b :: l => by
    show a ∈ cond (f b) (b :: flt f l) (flt f l) ↔ _
    cases e : f b with
    | true =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨.head _, e⟩
        | tail _ h => exact ⟨.tail _ (flt_mem.1 h).1, (flt_mem.1 h).2⟩
      · intro ⟨h, k⟩
        cases h with
        | head => exact .head _
        | tail _ h => exact .tail _ (flt_mem.2 ⟨h, k⟩)
    | false =>
      constructor
      · intro h
        exact ⟨.tail _ (flt_mem.1 h).1, (flt_mem.1 h).2⟩
      · intro ⟨h, k⟩
        cases h with
        | head =>
          rw [e] at k
          exact Bool.noConfusion k
        | tail _ h => exact flt_mem.2 ⟨h, k⟩

theorem flt_nd {f : A → Bool} : ∀ {l : List A}, l.Nodup → (flt f l).Nodup
  | [], _ => .nil
  | b :: l, .cons h n => by
    show (cond (f b) (b :: flt f l) (flt f l)).Nodup
    cases f b with
    | true => exact .cons (fun c m => h c (flt_mem.1 m).1) (flt_nd n)
    | false => exact flt_nd n

theorem prs_mem {u v : A} : ∀ {l : List A}, (u, v) ∈ prs l → u ∈ l ∧ v ∈ l
  | a :: l, h => by
    cases mem_app_inv h with
    | inl h =>
      obtain ⟨b, m, e⟩ := mem_map_inv h
      cases e
      exact ⟨.head _, .tail _ m⟩
    | inr h => exact ⟨.tail _ (prs_mem h).1, .tail _ (prs_mem h).2⟩

theorem prs_tot {u v : A} (n : u ≠ v) : ∀ {l : List A}, u ∈ l → v ∈ l → (u, v) ∈ prs l ∨ (v, u) ∈ prs l
  | a :: l, h, k => by
    cases h with
    | head =>
      cases k with
      | head => exact absurd rfl n
      | tail _ k => exact .inl (mem_app_l _ (mem_map k))
    | tail _ h =>
      cases k with
      | head => exact .inr (mem_app_l _ (mem_map h))
      | tail _ k =>
        cases prs_tot n h k with
        | inl i => exact .inl (mem_app_r _ i)
        | inr i => exact .inr (mem_app_r _ i)

theorem prs_anti {u v : A} : ∀ {l : List A}, l.Nodup → (u, v) ∈ prs l → (v, u) ∈ prs l → False
  | a :: l, .cons h n, i, k => by
    cases mem_app_inv i with
    | inl i =>
      obtain ⟨b, m, e⟩ := mem_map_inv i
      cases e
      cases mem_app_inv k with
      | inl k =>
        obtain ⟨c, m', e⟩ := mem_map_inv k
        cases e
        exact h _ m rfl
      | inr k => exact h _ (prs_mem k).2 rfl
    | inr i' =>
      cases mem_app_inv k with
      | inl k' =>
        obtain ⟨c, m', e⟩ := mem_map_inv k'
        cases e
        exact h _ (prs_mem i').2 rfl
      | inr k' => exact prs_anti n i' k'

theorem prs_nd : ∀ {l : List A}, l.Nodup → (prs l).Nodup
  | [], _ => .nil
  | a :: l, .cons h n => by
    have g : ∀ {m : List A}, m.Nodup → (∀ b, b ∈ m → a ≠ b) → (m.map (fun b => (a, b)) ++ prs l).Nodup := by
      intro m
      induction m with
      | nil => exact fun _ _ => prs_nd n
      | cons b m ih =>
        intro k o
        cases k with
        | cons k k' =>
          refine .cons (fun c i e => ?_) (ih k' (fun b i => o b (.tail _ i)))
          cases mem_app_inv i with
          | inl i =>
            obtain ⟨d, i, e'⟩ := mem_map_inv i
            rw [← e'] at e
            exact k d i (congrArg Prod.snd e)
          | inr i =>
            rw [← e] at i
            exact h a (prs_mem i).1 rfl
    exact g n h

/-- the pairs of a list without repeats that pass a test, each in one order -/
theorem flt_prs {f : A → A → Bool} (i : ∀ u, f u u = false) (y : ∀ u v, f u v = f v u) {l : List A} (n : l.Nodup)
    (t : ∀ u, u ∈ l) : (flt (fun p : A × A => f p.1 p.2) (prs l)).Nodup ∧
      (∀ u v, (u, v) ∈ flt (fun p : A × A => f p.1 p.2) (prs l) →
        (v, u) ∈ flt (fun p : A × A => f p.1 p.2) (prs l) → False) ∧
      ∀ u v, f u v = true ↔ (u, v) ∈ flt (fun p : A × A => f p.1 p.2) (prs l) ∨
        (v, u) ∈ flt (fun p : A × A => f p.1 p.2) (prs l) := by
  refine ⟨flt_nd (prs_nd n), fun u v h k => prs_anti n (flt_mem.1 h).1 (flt_mem.1 k).1, fun u v => ?_⟩
  constructor
  · intro h
    have d : u ≠ v := fun e => by
      rw [e, i] at h
      exact Bool.noConfusion h
    cases prs_tot d (t u) (t v) with
    | inl k => exact .inl (flt_mem.2 ⟨k, h⟩)
    | inr k => exact .inr (flt_mem.2 ⟨k, (y v u).trans h⟩)
  · intro h
    cases h with
    | inl h => exact (flt_mem.1 h).2
    | inr h => exact (y u v).trans (flt_mem.1 h).2

end

/-- two permutations -/
def sepB (u v : T3) : Bool := !(pmB (hp [u.1, u.2.1, u.2.2]) (hp [v.1, v.2.1, v.2.2]))

/-- the two conditions of `three_iff` -/
def colB (u v : T3) : Bool := sepB u v && !(excB u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2)

theorem t_not {b : Bool} (h : b = true → False) : (!b) = true := by
  cases b with
  | true => exact (h rfl).elim
  | false => rfl

theorem sepB_iff (u v : T3) : sepB u v = true ↔ hp [u.1, u.2.1, u.2.2] ≠ hp [v.1, v.2.1, v.2.2] :=
  ⟨fun h e => Bool.noConfusion ((not_t h).symm.trans ((pmB_iff _ _).2 e)), fun h => t_not fun e => h ((pmB_iff _ _).1 e)⟩

theorem colB_iff (u v : T3) : colB u v = true ↔ Collapse (wt u) (wt v) := by
  refine Iff.trans ?_ (three_iff _ _ _ _ _ _).symm
  constructor
  · intro h
    exact ⟨(sepB_iff u v).1 (and_t h).1, fun e =>
      Bool.noConfusion ((not_t (and_t h).2).symm.trans ((excB_iff _ _ _ _ _ _).2 e))⟩
  · intro ⟨h, k⟩
    show (sepB u v && !(excB _ _ _ _ _ _)) = true
    rw [(sepB_iff u v).2 h, t_not fun e => k ((excB_iff _ _ _ _ _ _).1 e)]
    rfl

theorem bool_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (h.2 rfl).symm ▸ rfl
  · exact (h.1 rfl).symm ▸ rfl
  · rfl

theorem sepB_self (u : T3) : sepB u u = false := by
  cases h : sepB u u with
  | false => rfl
  | true => exact absurd rfl ((sepB_iff u u).1 h)

theorem sepB_comm (u v : T3) : sepB u v = sepB v u :=
  bool_eq ⟨fun h => (sepB_iff v u).2 fun e => (sepB_iff u v).1 h e.symm,
    fun h => (sepB_iff u v).2 fun e => (sepB_iff v u).1 h e.symm⟩

theorem colB_self (u : T3) : colB u u = false := by
  show (sepB u u && _) = false
  rw [sepB_self]
  rfl

theorem exc_comm {a b c d e f : G} (h : Exc a b c d e f) : Exc d e f a b c := by
  obtain ⟨h1, h2, h3, n1, n2, n3⟩ := h
  exact ⟨h2, h1, h3.symm, fun k => n2 (h3.trans k.symm), fun k => n1 (k.symm.trans h3.symm), fun k => n3 k.symm⟩

theorem excB_comm (a b c d e f : G) : excB a b c d e f = excB d e f a b c :=
  bool_eq ⟨fun h => (excB_iff _ _ _ _ _ _).2 (exc_comm ((excB_iff _ _ _ _ _ _).1 h)),
    fun h => (excB_iff _ _ _ _ _ _).2 (exc_comm ((excB_iff _ _ _ _ _ _).1 h))⟩

theorem colB_comm (u v : T3) : colB u v = colB v u := by
  show (sepB u v && !(excB _ _ _ _ _ _)) = (sepB v u && !(excB _ _ _ _ _ _))
  rw [sepB_comm, excB_comm]

/-- **243 pairs of words of three letters have two permutations**: a list of them, each in one order -/
theorem three_pairs : ∃ l : List (T3 × T3), l.length = 243 ∧ l.Nodup ∧ (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
    ∀ u v : T3, hp [u.1, u.2.1, u.2.2] ≠ hp [v.1, v.2.1, v.2.2] ↔ (u, v) ∈ l ∨ (v, u) ∈ l := by
  have h := flt_prs sepB_self sepB_comm wd3_nd wd3_all
  exact ⟨_, Nat.eq_of_beq_eq_true (by decide +kernel), h.1, h.2.1, fun u v => (sepB_iff u v).symm.trans (h.2.2 u v)⟩

/-- **the letters collapse at 240 pairs of words of three letters**: a list of them, each in one order -/
theorem three_count : ∃ l : List (T3 × T3), l.length = 240 ∧ l.Nodup ∧ (∀ u v, (u, v) ∈ l → (v, u) ∈ l → False) ∧
    ∀ u v : T3, Collapse (wt u) (wt v) ↔ (u, v) ∈ l ∨ (v, u) ∈ l := by
  have h := flt_prs colB_self colB_comm wd3_nd wd3_all
  exact ⟨_, Nat.eq_of_beq_eq_true (by decide +kernel), h.1, h.2.1, fun u v => (colB_iff u v).symm.trans (h.2.2 u v)⟩

#print axioms and_t
#print axioms or_t
#print axioms leq_eq
#print axioms hdR_eq
#print axioms hdB_eq
#print axioms anyB_ex
#print axioms twn_ts
#print axioms hdB_ts
#print axioms rulB_ts
#print axioms stepB_ts
#print axioms chainB_ts
#print axioms chain
#print axioms col_one
#print axioms memB_col
#print axioms fndB_col
#print axioms allG_at
#print axioms pmB_iff
#print axioms col_xx_yz
#print axioms col_xy_yx
#print axioms reps2_all
#print axioms all2
#print axioms two_col
#print axioms col_xxx_yxy
#print axioms col_xxx_yyy
#print axioms col_xxx_yyz
#print axioms col_xxx_yzz
#print axioms col_xxy_yxz
#print axioms col_xxy_yyx
#print axioms col_xxy_yyz
#print axioms col_xxy_yzx
#print axioms col_xxy_zxx
#print axioms col_xxy_zyz
#print axioms col_xyx_yxz
#print axioms col_xyx_yzy
#print axioms col_xyx_yzz
#print axioms col_xyx_zxy
#print axioms col_xyy_yxx
#print axioms col_xyy_yzx
#print axioms col_xyy_yzz
#print axioms col_xyy_zyx
#print axioms col_xyz_yzx
#print axioms reps3_all
#print axioms excB_iff
#print axioms all3
#print axioms three_col
#print axioms ms_app
#print axioms mg_six
#print axioms mg_inj
#print axioms ms_inj
#print axioms ms_sur
#print axioms mg_exc
#print axioms str_ltr
#print axioms str_w3
#print axioms heap_apart
#print axioms ms_apart
#print axioms exc_front
#print axioms exc_apart
#print axioms st_w3
#print axioms col_collapse
#print axioms collapse_two
#print axioms three_iff
#print axioms tsB_eq
#print axioms tsB_self
#print axioms mtB_iff
#print axioms ndB_nd
#print axioms wd3_all
#print axioms wd3_nd
#print axioms flt_mem
#print axioms flt_nd
#print axioms prs_mem
#print axioms prs_tot
#print axioms prs_anti
#print axioms prs_nd
#print axioms flt_prs
#print axioms t_not
#print axioms sepB_iff
#print axioms colB_iff
#print axioms bool_eq
#print axioms sepB_self
#print axioms sepB_comm
#print axioms colB_self
#print axioms exc_comm
#print axioms excB_comm
#print axioms colB_comm
#print axioms three_pairs
#print axioms three_count

end Tristar3.Bridge
