module

public import MetaAffine

/-! # Metatheorems: ties that no chain derives, each with no collapse rule either

**A metatheorem**. Each theorem here says that the eleven lines derive no chain of a tie, at every word put in place of
its word variable, and that no collapse rule takes the tie's whole family (the tie at every relabelling of the letters
and at every word) to a tie of two letters; or that no derived rule takes one such family to a tie. Both are read on the
models of `MetaAffine`: `Mod (1, 0, 0)`, `Mod (1, 2, 0)` and `Mod (1, 1, 1)` (`m162`, `m54`, `m18`, named by their
orders once the length is read mod 6), each a model of the eleven lines (`mod_lines`) that also holds the join
(`mod_join`).

For each tie here a second model of the lines holds the tie's whole family with its three letters pairwise apart, so
no collapse rule takes any members of the family to a tie of two letters (`not_implies`). The family of the residue
(`sd_off3_no_chain`) is indexed by a count, and each of its members is a separation.

The ties, with `x y z` any relabelling of the letters and `w` any word (each read two letters at a time before `w`,
`pre`):
- (P18), `x²x³y³ w ~ x³y³x² w` (with `R = x³y³`, `x² R w ~ R x² w`): no chain (it fails in `m54`); it holds in
  `m18`;
- (P54), the hexagon, `x²y²z² w ~ x⁶ w`: no chain (it fails in `m162`); it holds in `m54`;
- (G*), `x²y² w ~ y²x² w`: no chain (it fails in `m162`); it holds in `m54`;
- the exchange at a pivot off residue 3, `b a^k w ~ a^k c w` with `k` odd and `k ≡ 1` or `5 mod 6`: no chain (it
  fails in `m54`); it holds in `m18` at every odd `k`. At `k = 3` it is the exchange at every word (`Base6.exch_of`);
  at `k = 9, 15, …`, the rest of residue 3, it reads as a composite of such exchanges, one `a³` at a time;
- two distinct letters: no chain (`letters_apart`).

The ties are named by the models: (P18) holds in `m18` and fails in `m54`, (P54) holds in `m54` and fails in `m162`,
and (P162) holds in all three.

And the non-implications, each a statement over every derived rule (`Implies`, `not_implies`): with the whole family
of (P162), `R x² R x⁴ w ~ x² R x⁴ R w` (`R = x³y³`), the lines give neither (G*) nor (P54) nor (P18) (they fail in
`m162`, where (P162) holds at every relabelling and every word); with the whole family of (P54) or of (G*), they do not
give (P18) (it fails in `m54`, where both hold).
-/

@[expose] public section

namespace Tristar3.Meta

set_option genInjectivity false in
/-- the three letters -/
inductive L3 : Type where
  | F : L3
  | B : L3
  | T : L3
deriving DecidableEq

/-- a letter as a word -/
def L3.tm : L3 → Tm
  | .F => .F
  | .B => .B
  | .T => .T

/-- the triple of a letter in `Mod e` -/
def L3.vec (e : V) : L3 → V
  | .F => e
  | .B => e.neg
  | .T => V.o

/-- letters two at a time before a word: `[(p₁, q₁), (p₂, q₂), …]` and `w` give `[p₁ q₁ [p₂ q₂ […w]]]` -/
def pre : List (L3 × L3) → Tm → Tm
  | [], w => w
  | (p, q) :: l, w => .tri p.tm q.tm (pre l w)

/-- the triple of the letters of `pre l` in `Mod e` -/
def cv (e : V) : List (L3 × L3) → V
  | [] => V.o
  | (p, q) :: l => ((p.vec e).add (q.vec e).A).add (cv e l).A.A

/-- `A^(2n)` -/
def bp : Nat → V → V
  | 0, v => v
  | n + 1, v => (bp n v).A.A

/-- the three models -/
def m162 : V := ⟨.c1, .c0, .c0⟩
def m54 : V := ⟨.c1, .c2, .c0⟩
def m18 : V := ⟨.c1, .c1, .c1⟩

/-- a word read in `Mod e` at a value of each word variable -/
abbrev evr (e : V) (ρ : Nat → El) (t : Tm) : El := t.ev tr (lt e) (lt e.neg) (lt V.o) ρ

/-- a word read in `Mod e`, every word variable read as the letter `T` -/
abbrev ev (e : V) (t : Tm) : El := evr e (fun _ => lt V.o) t

theorem ev_letter (e : V) (ρ : Nat → El) (p : L3) : evr e ρ p.tm = lt (p.vec e) := by
  cases p <;> rfl

theorem ev_pre (e : V) (ρ : Nat → El) (w : Tm) : ∀ l : List (L3 × L3),
    evr e ρ (pre l w) = ⟨(cv e l).add (bp l.length (evr e ρ w).vec), (evr e ρ w).h + l.length⟩
  | [] => El.ext' (V.o_add _).symm rfl
  | (p, q) :: l => by
    show tr (evr e ρ p.tm) (evr e ρ q.tm) (evr e ρ (pre l w)) = _
    rw [ev_letter, ev_letter, ev_pre e ρ w l]
    apply El.ext'
    · show ((p.vec e).add (q.vec e).A).add ((cv e l).add (bp l.length (evr e ρ w).vec)).A.A =
        (((p.vec e).add (q.vec e).A).add (cv e l).A.A).add (bp l.length (evr e ρ w).vec).A.A
      rw [V.A_add, V.A_add, ← V.add_assoc]
    · show 0 + 0 + ((evr e ρ w).h + l.length) + 1 = (evr e ρ w).h + (l.length + 1)
      rw [Nat.zero_add]; rfl

/-- in `Mod e`, a tie of two such words of one length ties the triples of their letters -/
theorem cv_of_tie (e : V) (ρ : Nat → El) (w : Tm) (l₁ l₂ : List (L3 × L3)) (hl : l₁.length = l₂.length)
    (h : evr e ρ (pre l₁ w) = evr e ρ (pre l₂ w)) : cv e l₁ = cv e l₂ := by
  rw [ev_pre, ev_pre, hl] at h
  exact V.add_rcancel _ (congrArg El.vec h)

/-- in `Mod e`, two such words of one length whose letters have one triple are tied, at every reading -/
theorem tie_of_cv (e : V) (ρ : Nat → El) (w : Tm) (l₁ l₂ : List (L3 × L3)) (hl : l₁.length = l₂.length)
    (h : cv e l₁ = cv e l₂) : evr e ρ (pre l₁ w) = evr e ρ (pre l₂ w) := by
  rw [ev_pre, ev_pre, hl, h]

/-- in `Mod e`, distinct letters are apart, at `e = m54` and `e = m18` -/
theorem apart54 (a b : L3) (hab : a ≠ b) : ev m54 a.tm = ev m54 b.tm → False := fun h => by
  have h1 := congrArg El.vec h
  revert h1
  cases a <;> cases b <;> first | exact absurd rfl hab | decide

theorem apart18 (a b : L3) (hab : a ≠ b) : ev m18 a.tm = ev m18 b.tm → False := fun h => by
  have h1 := congrArg El.vec h
  revert h1
  cases a <;> cases b <;> first | exact absurd rfl hab | decide

/-- no collapse rule takes the family of ties `P` to a tie of two distinct letters -/
def NoCollapse (P : Tm → Tm → Prop) : Prop := ∀ a b : L3, a ≠ b → Implies P a.tm b.tm → False

/-- two distinct letters: no chain ties them -/
theorem letters_apart (a b : L3) (hab : a ≠ b) : Chain a.tm b.tm → False :=
  not_chain (mod_lines m18) (fun _ => lt V.o) (apart18 a b hab)

/-- (P18): `x²x³y³ w` and `x³y³x² w`, that is `x² R w` and `R x² w` with `R = x³y³` -/
def p18l (x y : L3) : List (L3 × L3) := [(x, x), (x, x), (x, y), (y, y)]
def p18r (x y : L3) : List (L3 × L3) := [(x, x), (x, y), (y, y), (x, x)]

/-- (P18) as a family: at every relabelling `x y` and every word `w` -/
def P18 (s t : Tm) : Prop := ∃ (x y : L3) (w : Tm), s = pre (p18l x y) w ∧ t = pre (p18r x y) w

/-- (P54), the hexagon: `x²y²z² w` and `x⁶ w` -/
def p54l (x y z : L3) : List (L3 × L3) := [(x, x), (y, y), (z, z)]
def p54r (x : L3) : List (L3 × L3) := [(x, x), (x, x), (x, x)]

/-- (P54) as a family: at every relabelling `x y z` of the three letters and every word `w` -/
def P54 (s t : Tm) : Prop :=
  ∃ (x y z : L3) (w : Tm), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ s = pre (p54l x y z) w ∧ t = pre (p54r x) w

/-- (G*): `x²y² w` and `y²x² w` -/
def gsl (x y : L3) : List (L3 × L3) := [(x, x), (y, y)]
def gsr (x y : L3) : List (L3 × L3) := [(y, y), (x, x)]

/-- (G*) as a family: at every relabelling `x y` and every word `w` -/
def Gstar (s t : Tm) : Prop := ∃ (x y : L3) (w : Tm), s = pre (gsl x y) w ∧ t = pre (gsr x y) w

/-- (P162): `R x² R x⁴ w` and `x² R x⁴ R w`, with `R = x³y³` -/
def p162l (x y : L3) : List (L3 × L3) := [(x, x), (x, y), (y, y), (x, x), (x, x), (x, y), (y, y), (x, x), (x, x)]
def p162r (x y : L3) : List (L3 × L3) := [(x, x), (x, x), (x, y), (y, y), (x, x), (x, x), (x, x), (x, y), (y, y)]

/-- (P162) as a family: at every relabelling `x y` and every word `w` -/
def P162 (s t : Tm) : Prop := ∃ (x y : L3) (w : Tm), s = pre (p162l x y) w ∧ t = pre (p162r x y) w

/-- the family holds in the model, at every member and every reading -/
theorem p18_m18 : Holds tr (lt m18) (lt m18.neg) (lt V.o) (fun p q => p = q) P18 := by
  intro s t hP ρ
  obtain ⟨x, y, w, rfl, rfl⟩ := hP
  exact tie_of_cv m18 ρ w _ _ rfl (by cases x <;> cases y <;> decide)

theorem p54_m54 : Holds tr (lt m54) (lt m54.neg) (lt V.o) (fun p q => p = q) P54 := by
  intro s t hP ρ
  obtain ⟨x, y, z, w, hxy, hxz, hyz, rfl, rfl⟩ := hP
  exact tie_of_cv m54 ρ w _ _ rfl (by
    cases x <;> cases y <;> cases z <;>
      first
        | exact absurd rfl hxy
        | exact absurd rfl hxz
        | exact absurd rfl hyz
        | decide)

theorem gstar_m54 : Holds tr (lt m54) (lt m54.neg) (lt V.o) (fun p q => p = q) Gstar := by
  intro s t hP ρ
  obtain ⟨x, y, w, rfl, rfl⟩ := hP
  exact tie_of_cv m54 ρ w _ _ rfl (by cases x <;> cases y <;> decide)

theorem p162_m162 : Holds tr (lt m162) (lt m162.neg) (lt V.o) (fun p q => p = q) P162 := by
  intro s t hP ρ
  obtain ⟨x, y, w, rfl, rfl⟩ := hP
  exact tie_of_cv m162 ρ w _ _ rfl (by cases x <;> cases y <;> decide)

/-- (P162) holds in the other two models as well, so none of the three separates it -/
theorem p162_m54 : Holds tr (lt m54) (lt m54.neg) (lt V.o) (fun p q => p = q) P162 := by
  intro s t hP ρ
  obtain ⟨x, y, w, rfl, rfl⟩ := hP
  exact tie_of_cv m54 ρ w _ _ rfl (by cases x <;> cases y <;> decide)

theorem p162_m18 : Holds tr (lt m18) (lt m18.neg) (lt V.o) (fun p q => p = q) P162 := by
  intro s t hP ρ
  obtain ⟨x, y, w, rfl, rfl⟩ := hP
  exact tie_of_cv m18 ρ w _ _ rfl (by cases x <;> cases y <;> decide)

/-- no chain of a member of the family: it fails in a model -/
theorem tower_P18_no_chain (x y : L3) (hxy : x ≠ y) (w : Tm) : Chain (pre (p18l x y) w) (pre (p18r x y) w) → False :=
  not_chain (mod_lines m54) (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m54 (fun _ => lt V.o) w (p18l x y) (p18r x y) rfl h
    revert h1
    cases x <;> cases y <;> first | exact absurd rfl hxy | decide)

theorem tower_P54_no_chain (x y z : L3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : Tm) :
    Chain (pre (p54l x y z) w) (pre (p54r x) w) → False :=
  not_chain (mod_lines m162) (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m162 (fun _ => lt V.o) w (p54l x y z) (p54r x) rfl h
    revert h1
    cases x <;> cases y <;> cases z <;>
      first
        | exact absurd rfl hxy
        | exact absurd rfl hxz
        | exact absurd rfl hyz
        | decide)

theorem tower_Gstar_no_chain (x y : L3) (hxy : x ≠ y) (w : Tm) : Chain (pre (gsl x y) w) (pre (gsr x y) w) → False :=
  not_chain (mod_lines m162) (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m162 (fun _ => lt V.o) w (gsl x y) (gsr x y) rfl h
    revert h1
    cases x <;> cases y <;> first | exact absurd rfl hxy | decide)

/-- no collapse rule from the whole family: it holds in a model with the letters apart -/
theorem tower_P18_no_collapse : NoCollapse P18 :=
  fun a b hab => not_implies (mod_lines m18) p18_m18 (fun _ => lt V.o) (apart18 a b hab)

theorem tower_P54_no_collapse : NoCollapse P54 :=
  fun a b hab => not_implies (mod_lines m54) p54_m54 (fun _ => lt V.o) (apart54 a b hab)

theorem tower_Gstar_no_collapse : NoCollapse Gstar :=
  fun a b hab => not_implies (mod_lines m54) gstar_m54 (fun _ => lt V.o) (apart54 a b hab)

/-- the non-implications of the tower, over the eleven lines, from the whole family of the premise (every relabelling,
every word) to the conclusion at any relabelling `x' y'` (`x' y' z'`) and any word `w`: (P162) gives neither (G*) nor
(P54) nor (P18) (all three fail in `m162`, where (P162) holds); (P54) and (G*) do not give (P18) (it fails in `m54`,
where both hold) -/
theorem p162_not_gstar (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies P162 (pre (gsl x' y') w) (pre (gsr x' y') w) → False :=
  not_implies (mod_lines m162) p162_m162 (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m162 (fun _ => lt V.o) w (gsl x' y') (gsr x' y') rfl h
    revert h1
    cases x' <;> cases y' <;> first | exact absurd rfl h' | decide)

theorem p162_not_p54 (x' y' z' : L3) (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z') (w : Tm) :
    Implies P162 (pre (p54l x' y' z') w) (pre (p54r x') w) → False :=
  not_implies (mod_lines m162) p162_m162 (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m162 (fun _ => lt V.o) w (p54l x' y' z') (p54r x') rfl h
    revert h1
    cases x' <;> cases y' <;> cases z' <;>
      first
        | exact absurd rfl hxy
        | exact absurd rfl hxz
        | exact absurd rfl hyz
        | decide)

theorem p162_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies P162 (pre (p18l x' y') w) (pre (p18r x' y') w) → False :=
  not_implies (mod_lines m162) p162_m162 (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m162 (fun _ => lt V.o) w (p18l x' y') (p18r x' y') rfl h
    revert h1
    cases x' <;> cases y' <;> first | exact absurd rfl h' | decide)

theorem p54_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies P54 (pre (p18l x' y') w) (pre (p18r x' y') w) → False :=
  not_implies (mod_lines m54) p54_m54 (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m54 (fun _ => lt V.o) w (p18l x' y') (p18r x' y') rfl h
    revert h1
    cases x' <;> cases y' <;> first | exact absurd rfl h' | decide)

theorem gstar_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies Gstar (pre (p18l x' y') w) (pre (p18r x' y') w) → False :=
  not_implies (mod_lines m54) gstar_m54 (fun _ => lt V.o) (fun h => by
    have h1 := cv_of_tie m54 (fun _ => lt V.o) w (p18l x' y') (p18r x' y') rfl h
    revert h1
    cases x' <;> cases y' <;> first | exact absurd rfl h' | decide)

/-- `(a a)^n` -/
def rep (a : L3) : Nat → List (L3 × L3)
  | 0 => []
  | n + 1 => (a, a) :: rep a n

/-- `b a^(2n+1)`, two letters at a time -/
def sdl (a b : L3) (n : Nat) : List (L3 × L3) := (b, a) :: rep a n

/-- `a^(2n+1) c`, two letters at a time -/
def sdr (a c : L3) : Nat → List (L3 × L3)
  | 0 => [(a, c)]
  | n + 1 => (a, a) :: sdr a c n

theorem len_rep (a : L3) : ∀ n : Nat, (rep a n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_rep a n)

theorem len_sdr (a c : L3) : ∀ n : Nat, (sdr a c n).length = n + 1
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_sdr a c n)

theorem len_sd (a b c : L3) (n : Nat) : (sdl a b n).length = (sdr a c n).length := by
  rw [len_sdr]; exact congrArg (· + 1) (len_rep a n)

/-- a residue as the count `0`, `1` or `2` -/
def Z3.nat : Z3 → Nat
  | .c0 => 0
  | .c1 => 1
  | .c2 => 2

/-- three more pairs `(a a)` leave the triple of the letters as it is -/
theorem rep3 (e : V) (a : L3) : cv e (rep a 3) = cv e (rep a 0) := by
  cases e with
  | mk p q s => cases a <;> cases p <;> cases q <;> cases s <;> rfl

theorem sdr3 (e : V) (a c : L3) : cv e (sdr a c 3) = cv e (sdr a c 0) := by
  cases e with
  | mk p q s => cases a <;> cases c <;> cases p <;> cases q <;> cases s <;> rfl

theorem rep_step (e : V) (a : L3) : ∀ i : Z3,
    ((a.vec e).add (a.vec e).A).add (cv e (rep a i.nat)).A.A = cv e (rep a (i.add .c1).nat)
  | .c0 => rfl
  | .c1 => rfl
  | .c2 => rep3 e a

theorem sdr_step (e : V) (a c : L3) : ∀ i : Z3,
    ((a.vec e).add (a.vec e).A).add (cv e (sdr a c i.nat)).A.A = cv e (sdr a c (i.add .c1).nat)
  | .c0 => rfl
  | .c1 => rfl
  | .c2 => sdr3 e a c

theorem cv_rep (e : V) (a : L3) : ∀ n : Nat, cv e (rep a n) = cv e (rep a (r n).nat)
  | 0 => rfl
  | n + 1 => by
    show ((a.vec e).add (a.vec e).A).add (cv e (rep a n)).A.A = cv e (rep a ((r n).add .c1).nat)
    rw [cv_rep e a n]; exact rep_step e a (r n)

theorem cv_sdr (e : V) (a c : L3) : ∀ n : Nat, cv e (sdr a c n) = cv e (sdr a c (r n).nat)
  | 0 => rfl
  | n + 1 => by
    show ((a.vec e).add (a.vec e).A).add (cv e (sdr a c n)).A.A = cv e (sdr a c ((r n).add .c1).nat)
    rw [cv_sdr e a c n]; exact sdr_step e a c (r n)

/-- the tie `b a^(2n+1) w ~ a^(2n+1) c w` in `Mod e`, read at the residue of `n` mod 3 -/
theorem sd_res (e : V) (a b c : L3) (n : Nat) :
    cv e (sdl a b n) = cv e (sdr a c n) ↔
      ((b.vec e).add (a.vec e).A).add (cv e (rep a (r n).nat)).A.A = cv e (sdr a c (r n).nat) := by
  show ((b.vec e).add (a.vec e).A).add (cv e (rep a n)).A.A = cv e (sdr a c n) ↔ _
  rw [cv_rep, cv_sdr]

/-- the exchange at the pivot `a` off residue 3: for `a b c` any relabelling of the letters and `k = 2n + 1` with
`k ≡ 1` or `5 mod 6` (`r n`, the residue of `n` mod 3, is not `c1`), no chain gives `b a^k w ~ a^k c w`, at any word
`w` -/
theorem sd_off3_no_chain (a b c : L3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (n : Nat) (hn : r n ≠ .c1)
    (w : Tm) : Chain (pre (sdl a b n) w) (pre (sdr a c n) w) → False :=
  not_chain (mod_lines m54) (fun _ => lt V.o) (fun h => by
    have h1 := (sd_res m54 a b c n).mp (cv_of_tie m54 (fun _ => lt V.o) w _ _ (len_sd a b c n) h)
    revert h1 hn
    generalize r n = i
    cases i <;> cases a <;> cases b <;> cases c <;>
      first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (intro hn; exact absurd rfl hn)
        | decide)

/-- the exchange at a pivot as a family: at every relabelling `a b c` of the three letters, every odd `k = 2n + 1` and
every word `w` -/
def SD (s t : Tm) : Prop :=
  ∃ (a b c : L3) (n : Nat) (w : Tm), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = pre (sdl a b n) w ∧ t = pre (sdr a c n) w

/-- the family holds in `m18`, at every odd `k` -/
theorem sd_m18 : Holds tr (lt m18) (lt m18.neg) (lt V.o) (fun p q => p = q) SD := by
  intro s t hP ρ
  obtain ⟨a, b, c, n, w, hab, hac, hbc, rfl, rfl⟩ := hP
  exact tie_of_cv m18 ρ w _ _ (len_sd a b c n) ((sd_res m18 a b c n).mpr (by
    generalize r n = i
    cases i <;> cases a <;> cases b <;> cases c <;>
      first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | decide))

/-- no collapse rule from the whole family, every odd `k` among it: it holds in `m18` with its letters apart -/
theorem sd_no_collapse : NoCollapse SD :=
  fun x y hxy => not_implies (mod_lines m18) sd_m18 (fun _ => lt V.o) (apart18 x y hxy)

#print axioms ev_letter
#print axioms ev_pre
#print axioms cv_of_tie
#print axioms tie_of_cv
#print axioms apart54
#print axioms apart18
#print axioms letters_apart
#print axioms p18_m18
#print axioms p54_m54
#print axioms gstar_m54
#print axioms p162_m162
#print axioms p162_m54
#print axioms p162_m18
#print axioms tower_P18_no_chain
#print axioms tower_P54_no_chain
#print axioms tower_Gstar_no_chain
#print axioms tower_P18_no_collapse
#print axioms tower_P54_no_collapse
#print axioms tower_Gstar_no_collapse
#print axioms p162_not_gstar
#print axioms p162_not_p54
#print axioms p162_not_p18
#print axioms p54_not_p18
#print axioms gstar_not_p18
#print axioms len_rep
#print axioms len_sdr
#print axioms len_sd
#print axioms rep3
#print axioms sdr3
#print axioms rep_step
#print axioms sdr_step
#print axioms cv_rep
#print axioms cv_sdr
#print axioms sd_res
#print axioms sd_off3_no_chain
#print axioms sd_m18
#print axioms sd_no_collapse

end Tristar3.Meta
