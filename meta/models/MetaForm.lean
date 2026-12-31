module

public import MetaQuat

/-! # Metatheorems: the least tie of the eleven lines on closed words is one length and one quaternion

**A metatheorem**. A statement about every derivation over the lines, read with Lean's core library, never a step of a
derivation (the header of `MetaLines`).

`Tie` is the least relation on the closed words that holds the eleven lines, an inductive relation with the lines as
its rules (the six exchanges as one, `ex`, at a letter and a pivot). `tie_iff`: two closed words are in it exactly when
they have one length and one quaternion. More (`tie_of_pr`): one length and quaternions with a common multiple by
integers other than 0 are enough.

The proof. A tie of two strings in front of every string (`St`) is a congruence with cancellation in front, where a
cube passes a letter (`st_move`), the sixth powers agree (`st_lap`) and pass every letter (`st_lap1`). So a string is
tied to a normal form (`st_nf`): runs of one or two equal letters, neighbouring runs of two letters (`Ru`), then laps,
then one of six ends (`En`). A normal form is read off its quaternion modulo 2: there a letter is carried to 0 by the
first letter of the normal form alone (`hd_q`), so the runs are read one after another from the front (`nf_one`).

These are the normal forms of the amalgam of `S3` and `Z6` over `Z2` (standard, not in Lean). What Lean proves is about
the words: every string is tied to a normal form, and two normal forms whose quaternions are proportional are one up to
their laps (`nf_one`). That is the content, read on the words, of a theorem of Radin and Sadun (Subgroups of SO(3)
associated with tilings, Corollary 2, at 6 and 3): a sixth and a third of a turn about two perpendicular axes generate
that amalgam.
-/

@[expose] public section

namespace Tristar3.Meta.Rank

/-! ## The least tie on the closed words -/

/-- the least relation on the closed words that holds the eleven lines -/
inductive Tie : Wd → Wd → Prop where
  | carry (u v a c : Wd) : Tie u v → Tie (.tri a u c) (.tri a v c)
  | pullF (a b u v : Wd) : Tie (.tri a b u) (.tri a b v) → Tie u v
  | pullB (a b u v : Wd) : Tie (.tri u a b) (.tri v a b) → Tie u v
  | ex (p q : Lt) : Tie (.tri (.l p) (.l q) (.tri (.l q) (.l q) (.l q)))
      (.tri (.l q) (.l q) (.tri (.l q) (.l (sw q p)) (.l q)))
  | meet (a b c : Wd) : Tie a c → Tie b c → Tie a b
  | nest (a b l d e : Wd) : Tie (.tri (.tri a b l) d e) (.tri a (.tri b l d) e)

namespace Tie
theorem refl (u : Wd) : Tie u u :=
  .pullF (.tri u u u) u u u (.meet _ _ _ (.nest u u u u u) (.nest u u u u u))
theorem symm {a b : Wd} (h : Tie a b) : Tie b a := .meet b a b (refl b) h
theorem trans {a b c : Wd} (h1 : Tie a b) (h2 : Tie b c) : Tie a c := .meet a c b h1 h2.symm
theorem n23 (a b c d e : Wd) : Tie (.tri a (.tri b c d) e) (.tri a b (.tri c d e)) :=
  .pullB a a _ _ (trans (trans (.nest a (.tri b c d) e a a) (.carry _ _ a a (.nest b c d e a)))
    (symm (.nest a b (.tri c d e) a a)))
theorem glue (a b c d e : Wd) : Tie (.tri (.tri a b c) d e) (.tri a b (.tri c d e)) :=
  trans (.nest a b c d e) (n23 a b c d e)
theorem c3 {u v : Wd} (a b : Wd) (h : Tie u v) : Tie (.tri a b u) (.tri a b v) :=
  .pullB a a _ _ (trans (.nest a b u a a)
    (trans (.carry _ _ a a (.carry _ _ b a h)) (symm (.nest a b v a a))))
theorem c1 {u v : Wd} (b c : Wd) (h : Tie u v) : Tie (.tri u b c) (.tri v b c) :=
  .pullF b b _ _ (trans (symm (n23 b b u b c))
    (trans (.carry _ _ b c (.carry _ _ b b h)) (n23 b b v b c)))
theorem cong {u u' c c' v v' : Wd} (h1 : Tie u u') (h2 : Tie c c') (h3 : Tie v v') :
    Tie (.tri u c v) (.tri u' c' v') :=
  trans (c1 c v h1) (trans (.carry _ _ u' v h2) (c3 u' c' h3))
end Tie

/-! ## Strings of letters -/

theorem app_assoc {α : Type} : ∀ s t u : List α, s ++ t ++ u = s ++ (t ++ u)
  | [], _, _ => rfl
  | x :: s, t, u => congrArg (x :: ·) (app_assoc s t u)
theorem app_nil {α : Type} : ∀ s : List α, s ++ [] = s
  | [] => rfl
  | x :: s => congrArg (x :: ·) (app_nil s)

/-- a string has an odd number of letters -/
def ol : List Lt → Bool
  | [] => false
  | _ :: s => !ol s
theorem ol_app : ∀ s t : List Lt, ol (s ++ t) = (ol s ^^ ol t)
  | [], t => by show ol t = (false ^^ ol t); cases ol t <;> rfl
  | _ :: s, t => by
      show (!ol (s ++ t)) = (!ol s ^^ ol t)
      rw [ol_app s t]; cases ol s <;> cases ol t <;> rfl

/-- a string of odd length as a word, its letters in order: `[x y [z t [...]]]` -/
def cb : List Lt → Wd
  | [] => .l .T
  | [x] => .l x
  | x :: y :: r => .tri (.l x) (.l y) (cb r)
/-- the letters of a word -/
def fl : Wd → List Lt
  | .l x => [x]
  | .tri a b c => fl a ++ fl b ++ fl c

theorem not_not {b : Bool} (h : (!!b) = true) : b = true := by revert h; cases b <;> exact id
theorem ol_fl : ∀ u : Wd, ol (fl u) = true
  | .l _ => rfl
  | .tri a b c => by
      show ol (fl a ++ fl b ++ fl c) = true
      rw [ol_app, ol_app, ol_fl a, ol_fl b, ol_fl c]; rfl

theorem flat1 (x : Wd) (C : List Lt) : ∀ M : List Lt, ol M = true →
    ∀ y : Lt, x = .l y → Tie (.tri x (cb M) (cb C)) (cb (y :: M ++ C))
  | [], h, _, _ => Bool.noConfusion h
  | [_], _, _, e => by rw [e]; exact .refl _
  | m :: n :: M, h, y, e => by
      rw [e]
      exact .trans (.n23 (.l y) (.l m) (.l n) (cb M) (cb C)) (.c3 (.l y) (.l m) (flat1 (.l n) C M (not_not h) n rfl))

/-- the act of three strings is the string of their letters -/
theorem flat3 (M C : List Lt) (hM : ol M = true) : ∀ A : List Lt, ol A = true →
    Tie (.tri (cb A) (cb M) (cb C)) (cb (A ++ M ++ C))
  | [], h => Bool.noConfusion h
  | [y], _ => flat1 (.l y) C M hM y rfl
  | x :: y :: A, h => .trans (.glue (.l x) (.l y) (cb A) (cb M) (cb C)) (.c3 (.l x) (.l y) (flat3 M C hM A (not_not h)))

theorem tie_fl : ∀ u : Wd, Tie u (cb (fl u))
  | .l _ => .refl _
  | .tri a b c => .trans (.cong (tie_fl a) (tie_fl b) (tie_fl c)) (flat3 (fl b) (fl c) (ol_fl b) (fl a) (ol_fl a))

/-- two letters behind, put and pulled -/
theorem behind {u v : List Lt} (hu : ol u = true) (hv : ol v = true) (x y : Lt) (r : List Lt)
    (h : Tie (cb u) (cb v)) : Tie (cb (u ++ x :: y :: r)) (cb (v ++ x :: y :: r)) := by
  have a := flat3 [x] (y :: r) rfl u hu
  have b := flat3 [x] (y :: r) rfl v hv
  rw [app_assoc] at a b
  exact .trans a.symm (.trans (.c1 _ _ h) b)
theorem unbehind {u v : List Lt} (hu : ol u = true) (hv : ol v = true) (x y : Lt)
    (h : Tie (cb (u ++ [x, y])) (cb (v ++ [x, y]))) : Tie (cb u) (cb v) := by
  have a := flat3 [x] [y] rfl u hu
  have b := flat3 [x] [y] rfl v hv
  rw [app_assoc] at a b
  exact .pullB _ _ _ _ (.trans a (.trans h b.symm))

/-- the tie of two strings: in front of every string that makes the whole a word -/
def St (s t : List Lt) : Prop := ol s = ol t ∧ ∀ b : List Lt, ol (s ++ b) = true → Tie (cb (s ++ b)) (cb (t ++ b))

namespace St
theorem refl (s : List Lt) : St s s := ⟨rfl, fun _ _ => .refl _⟩
theorem symm {s t : List Lt} (h : St s t) : St t s :=
  ⟨h.1.symm, fun b hb => (h.2 b (by rw [ol_app, h.1, ← ol_app]; exact hb)).symm⟩
theorem trans {s t u : List Lt} (h1 : St s t) (h2 : St t u) : St s u :=
  ⟨h1.1.trans h2.1, fun b hb => .trans (h1.2 b hb) (h2.2 b (by rw [ol_app, ← h1.1, ← ol_app]; exact hb))⟩
theorem right {s t : List Lt} (c : List Lt) (h : St s t) : St (s ++ c) (t ++ c) :=
  ⟨by rw [ol_app, ol_app, h.1], fun b hb => by
    rw [app_assoc] at hb ⊢; rw [app_assoc]; exact h.2 (c ++ b) hb⟩

theorem snoc : ∀ l : List Lt, l = [] ∨ ∃ (m : List Lt) (z : Lt), l = m ++ [z]
  | [] => .inl rfl
  | x :: l => (snoc l).elim (fun e => .inr ⟨[], x, by rw [e]; rfl⟩)
      (fun ⟨m, z, e⟩ => .inr ⟨x :: m, z, by rw [e]; rfl⟩)

theorem cons {s t : List Lt} (y : Lt) (h : St s t) : St (y :: s) (y :: t) := by
  have main : ∀ (m : List Lt) (z : Lt), ol (s ++ m) = true →
      Tie (cb (y :: s ++ (m ++ [z]))) (cb (y :: t ++ (m ++ [z]))) := by
    intro m z hm
    have hm' : ol (t ++ m) = true := by rw [ol_app, ← h.1, ← ol_app]; exact hm
    have a := flat3 (s ++ m) [z] hm [y] rfl
    have b := flat3 (t ++ m) [z] hm' [y] rfl
    have ea : [y] ++ (s ++ m) ++ [z] = y :: s ++ (m ++ [z]) := congrArg (y :: ·) (app_assoc s m [z])
    have eb : [y] ++ (t ++ m) ++ [z] = y :: t ++ (m ++ [z]) := congrArg (y :: ·) (app_assoc t m [z])
    rw [ea] at a; rw [eb] at b
    exact .trans a.symm (.trans (.carry _ _ _ _ (h.2 m hm)) b)
  refine ⟨by show (!ol s) = !ol t; rw [h.1], fun b hb => ?_⟩
  rcases snoc b with e | ⟨m, z, e⟩
  · subst e
    rw [app_nil] at hb ⊢; rw [app_nil]
    have ht : ol (y :: t) = true := by show (!ol t) = true; rw [← h.1]; exact hb
    exact unbehind hb ht y y (main [y] y (by
      rw [ol_app]
      have : (!ol s) = true := hb
      revert this; cases ol s
      · exact fun _ => rfl
      · exact fun e => Bool.noConfusion e))
  · subst e
    apply main m z
    have : (!ol (s ++ (m ++ [z]))) = true := hb
    rw [ol_app, ol_app] at this
    rw [ol_app]
    revert this; cases ol s <;> cases ol m <;> exact id
theorem left {s t : List Lt} (h : St s t) : ∀ c : List Lt, St (c ++ s) (c ++ t)
  | [] => h
  | y :: c => cons y (left h c)
theorem mid {s t : List Lt} (h : St s t) (c d : List Lt) : St (c ++ (s ++ d)) (c ++ (t ++ d)) := left (right d h) c
theorem cancel {s t : List Lt} (x : Lt) (h : St (x :: s) (x :: t)) : St s t := by
  have h2 := cons x h
  have ho : ol s = ol t := by
    have := h.1
    have e : (!ol s) = !ol t := this
    revert e; cases ol s <;> cases ol t
    · exact fun _ => rfl
    · exact fun e => Bool.noConfusion e
    · exact fun e => Bool.noConfusion e
    · exact fun _ => rfl
  refine ⟨ho, fun b hb => ?_⟩
  exact .pullF _ _ _ _ (h2.2 b (by show (!!ol (s ++ b)) = true; rw [hb]; rfl))
/-- a tie of two words with one last letter `p` is a tie of the strings before it -/
theorem of_end (s t : List Lt) (p : Lt) (hs : ol s = false) (ht : ol t = false)
    (h : Tie (cb (s ++ [p])) (cb (t ++ [p]))) : St s t := by
  have os : ∀ (a : List Lt), ol a = true → ol (s ++ a) = true := fun a ha => by rw [ol_app, hs, ha]; rfl
  have ot : ∀ (a : List Lt), ol a = true → ol (t ++ a) = true := fun a ha => by rw [ol_app, ht, ha]; rfl
  -- the end letter may be any other one
  have one : ∀ x : Lt, Tie (cb (s ++ [x])) (cb (t ++ [x])) := by
    intro x
    have fr : ∀ (a : List Lt), ol a = false → Tie (cb (a ++ [p, x, x, x, x])) (cb (a ++ [x, x, x, sw x p, x])) := by
      intro a ha
      cases a with
      | nil => exact .ex p x
      | cons y a =>
        have oa : ol a = true := by
          have e : (!ol a) = false := ha
          revert e; cases ol a
          · exact fun e => Bool.noConfusion e
          · exact fun _ => rfl
        have u := flat3 a [p, x, x, x, x] oa [y] rfl
        have v := flat3 a [x, x, x, sw x p, x] oa [y] rfl
        exact .trans u.symm (.trans (.c3 _ _ (.ex p x)) v)
    have a := behind (os [p] rfl) (ot [p] rfl) x x [x, x] h
    rw [app_assoc, app_assoc] at a
    have b := Tie.trans (fr s hs).symm (.trans a (fr t ht))
    have c : Tie (cb ((s ++ [x, x, x]) ++ [sw x p, x])) (cb ((t ++ [x, x, x]) ++ [sw x p, x])) := by
      rw [app_assoc, app_assoc]; exact b
    have d := unbehind (os [x, x, x] rfl) (ot [x, x, x] rfl) _ _ c
    have e : Tie (cb ((s ++ [x]) ++ [x, x])) (cb ((t ++ [x]) ++ [x, x])) := by
      rw [app_assoc, app_assoc]; exact d
    exact unbehind (os [x] rfl) (ot [x] rfl) _ _ e
  refine ⟨hs.trans ht.symm, fun b hb => ?_⟩
  match b, hb with
  | [], hb => rw [app_nil, hs] at hb; exact Bool.noConfusion hb
  | [x], _ => exact one x
  | x :: y :: r, hb =>
      cases r with
      | nil =>
        rw [ol_app, hs] at hb; exact Bool.noConfusion hb
      | cons z r =>
        have := behind (os [x] rfl) (ot [x] rfl) y z r (one x)
        rw [app_assoc, app_assoc] at this
        exact this
end St

/-! ## The cubes at strings -/

/-- the cube of a letter -/
abbrev cu (q : Lt) : List Lt := [q, q, q]

theorem st_ex (p q : Lt) : St [p, q, q, q] [q, q, q, sw q p] := St.of_end _ _ q rfl rfl (.ex p q)
theorem sw_sw (q p : Lt) : sw q (sw q p) = p := by cases q <;> cases p <;> rfl
theorem st_move (q r : Lt) : St (cu q ++ [r]) (sw q r :: cu q) := by
  have := st_ex (sw q r) q
  rw [sw_sw] at this
  exact this.symm
theorem st_cc (q r : Lt) : St (cu q ++ cu r) (cu (sw q r) ++ cu q) :=
  ((st_move q r).right [r, r]).trans ((((st_move q r).right [r]).cons _).trans (((st_move q r).cons _).cons _))
theorem st_lap_aux (a b c : Lt) (h1 : sw c b = a) (h2 : sw a c = b) (h3 : sw a b = c) :
    St (cu b ++ cu b) (cu a ++ cu a) := by
  have e1 := st_cc c b; rw [h1] at e1
  have e2 := st_cc a c; rw [h2] at e2
  have e3 := st_cc a b; rw [h3] at e3
  exact St.cancel c (St.cancel c (St.cancel c
    ((e1.right (cu b)).trans ((e1.left (cu a)).trans ((e2.left (cu a)).trans (e3.right (cu a)))))))
/-- the lap -/
abbrev lap : List Lt := cu .T ++ cu .T
theorem st_lap (q : Lt) : St (cu q ++ cu q) lap := by
  cases q
  · exact st_lap_aux .T .F .B rfl rfl rfl
  · exact st_lap_aux .T .B .F rfl rfl rfl
  · exact .refl _
/-- the lap passes a letter -/
theorem st_lap1 (q : Lt) : St (lap ++ [q]) (q :: lap) := by
  have a := (st_move .T q).left (cu .T)
  have b := (st_move .T (sw .T q)).right (cu .T)
  rw [sw_sw] at b
  exact a.trans b
/-- `n` laps -/
def lp : Nat → List Lt
  | 0 => []
  | n + 1 => lap ++ lp n
theorem st_lpq : ∀ (n : Nat) (q : Lt), St (lp n ++ [q]) (q :: lp n)
  | 0, q => .refl _
  | n + 1, q => by
      have a := (st_lpq n q).left lap
      have b := (st_lap1 q).right (lp n)
      show St (lap ++ lp n ++ [q]) (q :: (lap ++ lp n))
      rw [app_assoc]
      exact a.trans b
theorem st_lps (n : Nat) : ∀ s : List Lt, St (lp n ++ s) (s ++ lp n)
  | [] => by rw [app_nil]; exact .refl _
  | q :: s => by
      have a := (st_lpq n q).right s
      rw [app_assoc] at a
      exact a.trans ((st_lps n s).cons q)

set_option genInjectivity false in
/-- the six ends of a normal form: no cube, one cube, two cubes that are not one -/
inductive En : Type where
  | e : En
  | o : Lt → En
  | r : En
  | s : En
def En.str : En → List Lt
  | .e => []
  | .o q => cu q
  | .r => cu .T ++ cu .F
  | .s => cu .T ++ cu .B
/-- a cube in front of an end: the end it gives -/
def En.mu : Lt → En → En
  | q, .e => .o q
  | .T, .o .T => .e | .T, .o .F => .r | .T, .o .B => .s | .T, .r => .o .F | .T, .s => .o .B
  | .F, .o .T => .s | .F, .o .F => .e | .F, .o .B => .r | .F, .r => .o .B | .F, .s => .o .T
  | .B, .o .T => .r | .B, .o .F => .s | .B, .o .B => .e | .B, .r => .o .T | .B, .s => .o .F
/-- and the laps it leaves -/
def En.la : Lt → En → Nat
  | _, .e => 0
  | .F, .o .F => 1 | .F, .o .B => 0 | .F, .o .T => 0
  | .B, .o .F => 0 | .B, .o .B => 1 | .B, .o .T => 0
  | .T, .o .F => 0 | .T, .o .B => 0 | .T, .o .T => 1
  | _, .r => 1
  | _, .s => 1

theorem st_en (q : Lt) (x : En) : St (cu q ++ x.str) (lp (En.la q x) ++ (En.mu q x).str) := by
  have T3 : ∀ x : Lt, St (lap ++ cu x) (cu x ++ lap) := fun x => st_lps 1 (cu x)
  cases x with
  | e => exact .refl _
  | o p =>
    cases q <;> cases p
    · exact st_lap .F
    · exact st_cc .F .B
    · exact (st_cc .F .T).trans (st_cc .B .F)
    · exact st_cc .B .F
    · exact st_lap .B
    · exact (st_cc .B .T).trans (st_cc .F .B)
    · exact .refl _
    · exact .refl _
    · exact .refl _
  | r =>
    cases q
    · exact ((((st_cc .F .T).trans (st_cc .B .F)).right (cu .F))).trans ((st_cc .B .F).left (cu .T))
    · exact (((st_cc .B .T).trans (st_cc .F .B)).right (cu .F)).trans
        (((st_lap .F).left (cu .T)).trans (.refl _))
    · exact .refl _
  | s =>
    cases q
    · exact (((st_cc .F .T).trans (st_cc .B .F)).right (cu .B)).trans
        (((st_lap .B).left (cu .T)).trans (.refl _))
    · exact (((st_cc .B .T).trans (st_cc .F .B)).right (cu .B)).trans ((st_cc .F .B).left (cu .T))
    · exact .refl _

/-! ## Normal forms -/

set_option genInjectivity false in
/-- a string with no cube, as its runs: the letter of a run, whether it is written twice, and the rest -/
inductive Ru : Type where
  | n : Ru
  | s : Lt → Bool → Ru → Ru
def Ru.str : Ru → List Lt
  | .n => []
  | .s p d r => (bif d then [p, p] else [p]) ++ r.str
def Ru.hd : Ru → Option Lt
  | .n => none
  | .s p _ _ => some p
/-- the letter `p` is the first of the option -/
def isl : Option Lt → Lt → Bool
  | none, _ => false
  | some .F, .F => true | some .F, .B => false | some .F, .T => false
  | some .B, .F => false | some .B, .B => true | some .B, .T => false
  | some .T, .F => false | some .T, .B => false | some .T, .T => true
/-- neighbouring runs have two letters -/
def Ru.ok : Ru → Bool
  | .n => true
  | .s p _ r => (!isl r.hd p) && r.ok
/-- the string carried through the cube of `q` -/
def Ru.sw (q : Lt) : Ru → Ru
  | .n => .n
  | .s p d r => .s (Rank.sw q p) d (r.sw q)

set_option genInjectivity false in
/-- a normal form: the runs, the end, the laps -/
structure Nf : Type where
  w : Ru
  e : En
  n : Nat
def Nf.str (f : Nf) : List Lt := f.w.str ++ (lp f.n ++ f.e.str)
/-- a letter read in front of a normal form -/
def Nf.put (q : Lt) (f : Nf) : Nf :=
  match f.w with
  | .n => ⟨.s q false .n, f.e, f.n⟩
  | .s p d r =>
    bif isl (some p) q then
      bif d then ⟨r.sw q, En.mu q f.e, f.n + En.la q f.e⟩ else ⟨.s q true r, f.e, f.n⟩
    else ⟨.s q false (.s p d r), f.e, f.n⟩
/-- the normal form of a string -/
def nf : List Lt → Nf
  | [] => ⟨.n, .e, 0⟩
  | q :: s => (nf s).put q

theorem isl_eq : ∀ {p q : Lt}, isl (some p) q = true → p = q := by
  intro p q; cases p <;> cases q
  all_goals (intro h <;> cases h <;> rfl)

theorem st_ru (q : Lt) : ∀ r : Ru, St (cu q ++ r.str) ((r.sw q).str ++ cu q)
  | .n => .refl _
  | .s p false r => ((st_move q p).right r.str).trans ((st_ru q r).cons _)
  | .s p true r => ((st_move q p).right (p :: r.str)).trans
      ((((st_move q p).right r.str).trans ((st_ru q r).cons _)).cons _)

theorem lp_add : ∀ n m : Nat, lp (n + m) = lp m ++ lp n
  | _, 0 => rfl
  | n, m + 1 => by
      show lap ++ lp (n + m) = lap ++ lp m ++ lp n
      rw [lp_add n m]
      exact (app_assoc lap (lp m) (lp n)).symm

theorem st_put (q : Lt) (f : Nf) : St (q :: f.str) (f.put q).str := by
  obtain ⟨w, x, n⟩ := f
  cases w with
  | n => exact .refl _
  | s p d r =>
    show St _ (Nf.str (bif isl (some p) q then _ else _))
    cases h : isl (some p) q with
    | false => exact .refl _
    | true =>
      cases isl_eq h
      cases d with
      | false => exact .refl _
      | true =>
        show St (cu q ++ r.str ++ (lp n ++ x.str)) ((r.sw q).str ++ (lp (n + En.la q x) ++ (En.mu q x).str))
        have a := (st_ru q r).right (lp n ++ x.str)
        rw [app_assoc (r.sw q).str] at a
        refine a.trans (St.left ?_ _)
        have b := ((st_lps n (cu q)).symm).right x.str
        rw [app_assoc, app_assoc] at b
        refine b.trans ?_
        have c := (st_en q x).left (lp n)
        refine c.trans ?_
        have d := (st_lps n (lp (En.la q x))).right (En.mu q x).str
        rw [app_assoc] at d
        rw [lp_add]
        exact d

/-- a string is tied to its normal form -/
theorem st_nf : ∀ s : List Lt, St s (nf s).str
  | [] => .refl _
  | q :: s => ((st_nf s).cons q).trans (st_put q (nf s))

theorem hd_sw (q : Lt) : ∀ (r : Ru) (p : Lt), isl (r.sw q).hd (sw q p) = isl r.hd p
  | .n, p => by cases q <;> cases p <;> rfl
  | .s x _ _, p => by cases q <;> cases x <;> cases p <;> rfl
theorem ok_sw (q : Lt) : ∀ r : Ru, r.ok = true → (r.sw q).ok = true
  | .n, _ => rfl
  | .s p d r, h => by
      have h' := Qn.and_split (show (!isl r.hd p && r.ok) = true from h)
      show (!isl (r.sw q).hd (sw q p) && (r.sw q).ok) = true
      rw [hd_sw, h'.1, ok_sw q r h'.2]; rfl
theorem ok_put (q : Lt) (f : Nf) (h : f.w.ok = true) : (f.put q).w.ok = true := by
  obtain ⟨w, x, n⟩ := f
  cases w with
  | n => rfl
  | s p d r =>
    have h' := Qn.and_split (show (!isl r.hd p && r.ok) = true from h)
    show (Nf.w (bif isl (some p) q then _ else _)).ok = true
    cases i : isl (some p) q with
    | false =>
      show (!isl (some p) q && (!isl r.hd p && r.ok)) = true
      rw [i, h'.1, h'.2]; rfl
    | true =>
      cases isl_eq i
      cases d with
      | false => exact h
      | true => exact ok_sw q r h'.2
theorem ok_nf : ∀ s : List Lt, (nf s).w.ok = true
  | [] => rfl
  | q :: s => ok_put q _ (ok_nf s)

/-! ## The quaternion of a string, up to an integer -/

/-- the quaternion of a string of letters -/
def rq : List Lt → Qn Int
  | [] => Qn.k 1
  | p :: s => lq p * rq s
theorem rq_app : ∀ s t : List Lt, rq (s ++ t) = rq s * rq t
  | [], t => (Qn.one_mul _).symm
  | p :: s, t => by show lq p * rq (s ++ t) = lq p * rq s * rq t; rw [rq_app s t, Qn.mul_assoc]
theorem rq_fl : ∀ u : Wd, rq (fl u) = u.q
  | .l p => Qn.mul_one _
  | .tri a b c => by
      show rq (fl a ++ fl b ++ fl c) = a.q * b.q * c.q
      rw [rq_app, rq_app, rq_fl a, rq_fl b, rq_fl c]
theorem rq_cb : ∀ s : List Lt, ol s = true → (cb s).q = rq s
  | [], h => Bool.noConfusion h
  | [_], _ => (Qn.mul_one _).symm
  | x :: y :: r, h => by
      show lq x * lq y * (cb r).q = lq x * (lq y * rq r)
      rw [rq_cb r (not_not h), Qn.mul_assoc]
theorem ln_app {α : Type} : ∀ s t : List α, (s ++ t).length = s.length + t.length
  | [], t => (Nat.zero_add _).symm
  | _ :: s, t => by show (s ++ t).length + 1 = s.length + 1 + t.length; rw [ln_app s t, Nat.succ_add]
theorem ln_fl : ∀ u : Wd, (fl u).length = u.len
  | .l _ => rfl
  | .tri a b c => by
      show (fl a ++ fl b ++ fl c).length = a.len + b.len + c.len
      rw [ln_app, ln_app, ln_fl a, ln_fl b, ln_fl c]
theorem ln_cb : ∀ s : List Lt, ol s = true → (cb s).len = s.length
  | [], h => Bool.noConfusion h
  | [_], _ => rfl
  | _ :: _ :: r, h => by
      show 1 + 1 + (cb r).len = r.length + 1 + 1
      rw [ln_cb r (not_not h), Nat.add_comm]

/-- the least tie keeps the length and the quaternion -/
theorem kq_of_tie {u v : Wd} (t : Tie u v) : Kq u v := by
  induction t with
  | carry u v a c _ ih => exact kq_lines.carry _ _ _ _ ih
  | pullF a b u v _ ih => exact kq_lines.pullF _ _ _ _ ih
  | pullB a b u v _ ih => exact kq_lines.pullB _ _ _ _ ih
  | ex p q => exact ⟨rfl, by cases p <;> cases q <;> rfl⟩
  | meet a b c _ _ i1 i2 => exact kq_lines.meet _ _ _ i1 i2
  | nest a b l d e => exact kq_lines.nest _ _ _ _ _

theorem st_rq {s t : List Lt} (h : St s t) : rq s = rq t ∧ s.length = t.length := by
  have go : ∀ b : List Lt, ol (s ++ b) = true → rq s = rq t ∧ s.length = t.length := by
    intro b hb
    have hb' : ol (t ++ b) = true := by rw [ol_app, ← h.1, ← ol_app]; exact hb
    have k := kq_of_tie (h.2 b hb)
    have k1 := k.1; have k2 := k.2
    rw [ln_cb _ hb, ln_cb _ hb', ln_app, ln_app] at k1
    rw [rq_cb _ hb, rq_cb _ hb', rq_app, rq_app] at k2
    have ib : ∀ r : List Lt, Inv (rq r) := by
      intro r
      induction r with
      | nil => exact ⟨Qn.k 1, 1, nz _, rfl, rfl⟩
      | cons p r ih => exact inv_mul (inv_lq p) ih
    exact ⟨rcancel (ib b) k2, addCancel k1⟩
  cases o : ol s with
  | true => exact go [] (by rw [app_nil]; exact o)
  | false => exact go [.T] (by rw [ol_app, o]; rfl)

/-- two quaternions with a common multiple by integers other than 0 -/
def Pr (x y : Qn Int) : Prop := ∃ c e : Int, c ≠ 0 ∧ e ≠ 0 ∧ Qn.k c * x = Qn.k e * y
namespace Pr
theorem one0 : (1 : Int) ≠ 0 := nz _
theorem of_eq {x y : Qn Int} (h : x = y) : Pr x y := ⟨1, 1, one0, one0, by rw [h]⟩
theorem symm {x y : Qn Int} : Pr x y → Pr y x
  | ⟨c, e, hc, he, h⟩ => ⟨e, c, he, hc, h.symm⟩
theorem trans {x y z : Qn Int} : Pr x y → Pr y z → Pr x z
  | ⟨c, e, hc, he, h⟩, ⟨c', e', hc', he', h'⟩ => ⟨c' * c, e * e', mul_ne hc' hc, mul_ne he he', by
      rw [← Qn.k_mul, ← Qn.k_mul, Qn.mul_assoc, h, ← Qn.mul_assoc, Qn.k_mul, Z.mul_comm, ← Qn.k_mul, Qn.mul_assoc, h',
        Qn.mul_assoc]⟩
theorem mul {x x' y y' : Qn Int} : Pr x x' → Pr y y' → Pr (x * y) (x' * y')
  | ⟨c, e, hc, he, h⟩, ⟨c', e', hc', he', h'⟩ => ⟨c * c', e * e', mul_ne hc hc', mul_ne he he', by
      have g : ∀ (m n : Int) (p q : Qn Int), Qn.k (m * n) * (p * q) = Qn.k m * p * (Qn.k n * q) := by
        intro m n p q
        rw [← Qn.k_mul, Qn.mul_assoc, ← Qn.mul_assoc (Qn.k n), Qn.k_comm n p, Qn.mul_assoc p, Qn.mul_assoc]
      rw [g, g, h, h']⟩
theorem int {c : Int} (hc : c ≠ 0) (x : Qn Int) : Pr (Qn.k c * x) x :=
  ⟨1, c, one0, hc, Qn.one_mul _⟩
theorem cancel {g x y : Qn Int} : Inv g → Pr (g * x) (g * y) → Pr x y
  | ⟨g', n, hn, h1, _⟩, h => by
      have a := mul (of_eq (rfl : g' = g')) h
      rw [← Qn.mul_assoc, ← Qn.mul_assoc, h1] at a
      exact (int hn x).symm.trans (a.trans (int hn y))
end Pr

/-- `1` and its square root of -3 -/
def oq : Lt → Qn Int
  | .F => ⟨1, 0, -2, -1⟩
  | .B => ⟨1, 0, 1, -1⟩
  | .T => ⟨1, 0, 1, 2⟩
/-- a run up to an integer -/
def gq (p : Lt) : Bool → Qn Int
  | false => lq p
  | true => oq p
/-- the runs up to an integer -/
def Ru.q : Ru → Qn Int
  | .n => Qn.k 1
  | .s p d r => gq p d * r.q
/-- the ends up to an integer -/
def En.q : En → Qn Int
  | .e => Qn.k 1
  | .o p => vq p
  | .r => vq .T * vq .F
  | .s => vq .T * vq .B

theorem pr_ru : ∀ r : Ru, Pr (rq r.str) r.q
  | .n => .of_eq rfl
  | .s p false r => .mul (.of_eq rfl) (pr_ru r)
  | .s p true r => by
      show Pr (lq p * (lq p * rq r.str)) (oq p * r.q)
      rw [← Qn.mul_assoc, show lq p * lq p = Qn.k 6 * oq p by cases p <;> rfl]
      exact .mul (.int (nz 5) _) (pr_ru r)
theorem pr_en (x : En) : Pr (rq x.str) x.q := by
  have h24 : (24 : Int) ≠ 0 := nz _
  have h576 : (576 : Int) ≠ 0 := nz _
  cases x with
  | e => exact .of_eq rfl
  | o p => exact ⟨1, 24, Pr.one0, h24, by cases p <;> rfl⟩
  | r => exact ⟨1, 576, Pr.one0, h576, rfl⟩
  | s => exact ⟨1, 576, Pr.one0, h576, rfl⟩
theorem pr_lp : ∀ n : Nat, Pr (rq (lp n)) (Qn.k 1)
  | 0 => .of_eq rfl
  | n + 1 => by
      show Pr (rq (lap ++ lp n)) (Qn.k 1)
      rw [rq_app, show rq lap = Qn.k (-1728) from rfl]
      exact (Pr.int (fun h => Int.noConfusion h) _).trans (pr_lp n)
theorem pr_nf (f : Nf) : Pr (rq f.str) (f.w.q * f.e.q) := by
  show Pr (rq (f.w.str ++ (lp f.n ++ f.e.str))) _
  rw [rq_app, rq_app]
  have a := Pr.mul (pr_lp f.n) (pr_en f.e)
  rw [Qn.one_mul] at a
  exact .mul (pr_ru f.w) a

/-! ## The quaternions modulo 2: the first letter of a normal form is read there -/

/-- the parities of the coordinates -/
def r2 (x : Qn Int) : Qn Bool := ⟨Z.par x.a, Z.par x.b, Z.par x.c, Z.par x.d⟩
def mul2 (x y : Qn Bool) : Qn Bool :=
  ⟨((x.a && y.a) ^^ (x.b && y.b)) ^^ ((x.c && y.c) ^^ ((x.c && y.d) ^^ (x.d && y.d))),
   (((x.a && y.b) ^^ (x.b && y.a)) ^^ (x.b && y.b)) ^^ ((x.d && y.c) ^^ (x.c && y.d)),
   ((x.a && y.c) ^^ (x.b && y.d)) ^^ (((x.c && y.a) ^^ (x.c && y.b)) ^^ (x.d && y.b)),
   (((x.a && y.d) ^^ (x.b && y.c)) ^^ (x.b && y.d)) ^^ ((x.d && y.a) ^^ (x.c && y.b))⟩
theorem r2_mul (x y : Qn Int) : r2 (x * y) = mul2 (r2 x) (r2 y) := by
  apply Qn.ext'
  · show Z.par (x.a * y.a + -(x.b * y.b) + (-(x.c * y.c) + (x.c * y.d + -(x.d * y.d)))) = _
    rw [Z.par_add, Z.par_add, Z.par_add, Z.par_add, Z.par_neg, Z.par_neg, Z.par_neg, Z.par_mul, Z.par_mul, Z.par_mul,
      Z.par_mul, Z.par_mul]; rfl
  · show Z.par (x.a * y.b + x.b * y.a + -(x.b * y.b) + (-(x.d * y.c) + x.c * y.d)) = _
    rw [Z.par_add, Z.par_add, Z.par_add, Z.par_add, Z.par_neg, Z.par_neg, Z.par_mul, Z.par_mul, Z.par_mul,
      Z.par_mul, Z.par_mul]; rfl
  · show Z.par (x.a * y.c + -(x.b * y.d) + (x.c * y.a + -(x.c * y.b) + x.d * y.b)) = _
    rw [Z.par_add, Z.par_add, Z.par_add, Z.par_add, Z.par_neg, Z.par_neg, Z.par_mul, Z.par_mul, Z.par_mul,
      Z.par_mul, Z.par_mul]; rfl
  · show Z.par (x.a * y.d + x.b * y.c + -(x.b * y.d) + (x.d * y.a + -(x.c * y.b))) = _
    rw [Z.par_add, Z.par_add, Z.par_add, Z.par_add, Z.par_neg, Z.par_neg, Z.par_mul, Z.par_mul, Z.par_mul,
      Z.par_mul, Z.par_mul]; rfl

/-- every coordinate is even -/
def zz (x : Qn Bool) : Bool := (!x.a && !x.b) && (!x.c && !x.d)
theorem r2_k (c : Int) (x : Qn Int) : (Z.par c = true → r2 (Qn.k c * x) = r2 x) ∧
    (Z.par c = false → zz (r2 (Qn.k c * x)) = true) := by
  have e : r2 (Qn.k c * x) = mul2 ⟨Z.par c, false, false, false⟩ (r2 x) := r2_mul (Qn.k c) x
  rw [e]
  generalize r2 x = y
  obtain ⟨p, q, r, s⟩ := y
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> cases p <;> cases q <;> cases r <;> cases s <;> rfl

/-- two quaternions with a common multiple, neither even, have one reading modulo 2 -/
theorem pr_r2 {x y : Qn Int} (hx : zz (r2 x) = false) (hy : zz (r2 y) = false) (h : Pr x y) : r2 x = r2 y := by
  obtain ⟨c, e, hc, he, h⟩ := h
  have go : ∀ (n : Nat) (c e : Int), c.natAbs < n → c ≠ 0 → e ≠ 0 → Qn.k c * x = Qn.k e * y → r2 x = r2 y := by
    intro n
    induction n with
    | zero => exact fun c e h _ _ _ => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro c e hn hc he h
      have r := congrArg r2 h
      cases pc : Z.par c with
      | true =>
        rw [(r2_k c x).1 pc] at r
        cases pe : Z.par e with
        | true => rw [(r2_k e y).1 pe] at r; exact r
        | false =>
          have := (r2_k e y).2 pe
          rw [← r, hx] at this; exact Bool.noConfusion this
      | false =>
        have zc := (r2_k c x).2 pc
        cases pe : Z.par e with
        | true => rw [r, (r2_k e y).1 pe, hy] at zc; exact Bool.noConfusion zc
        | false =>
          obtain ⟨c', ec, lc⟩ := Z.half c pc hc
          obtain ⟨e', ee, _⟩ := Z.half e pe he
          have h2 : (2 : Int) ≠ 0 := nz _
          apply ih c' e' (Nat.lt_of_lt_of_le lc (Nat.le_of_lt_succ hn))
          · intro z; apply hc; rw [ec, z]; rfl
          · intro z; apply he; rw [ee, z]; rfl
          · apply Qn.k_cancel h2
            rw [← Qn.mul_assoc, ← Qn.mul_assoc, Qn.k_mul, Qn.k_mul, ← ec, ← ee]; exact h
  exact go _ c e (Nat.lt_succ_of_le (Nat.le_refl _)) hc he h

/-- a letter modulo 2 -/
def m2 : Lt → Qn Bool
  | .F => ⟨true, false, false, true⟩
  | .B => ⟨true, false, true, true⟩
  | .T => ⟨true, false, true, false⟩
theorem r2_gq (p : Lt) (d : Bool) : r2 (gq p d) = m2 p := by cases p <;> cases d <;> rfl

/-- what is read modulo 2: not even, and carried to 0 by the first letter alone -/
def Hd (o : Option Lt) (x : Qn Bool) : Prop := zz x = false ∧ ∀ p : Lt, zz (mul2 (m2 p) x) = isl o p
theorem hd_put {o : Option Lt} {x : Qn Bool} (h : Hd o x) (p : Lt) (hp : isl o p = false) :
    Hd (some p) (mul2 (m2 p) x) := by
  have z := h.2 p
  rw [hp] at z
  refine ⟨z, fun q => ?_⟩
  revert z
  obtain ⟨a, b, c, d⟩ := x
  cases p <;> cases q <;> cases a <;> cases b <;> cases c <;> cases d <;>
    intro h <;> cases h <;> rfl
theorem not_eq {b : Bool} (h : (!b) = true) : b = false := by
  revert h; cases b
  · exact fun _ => rfl
  · exact fun h => Bool.noConfusion h
theorem hd_q (x : En) : ∀ r : Ru, r.ok = true → Hd r.hd (r2 (r.q * x.q))
  | .n, _ => by
      show Hd none (r2 (Qn.k 1 * x.q))
      rw [Qn.one_mul]
      cases x with
      | o p => cases p <;> exact ⟨rfl, fun p => by cases p <;> rfl⟩
      | e => exact ⟨rfl, fun p => by cases p <;> rfl⟩
      | r => exact ⟨rfl, fun p => by cases p <;> rfl⟩
      | s => exact ⟨rfl, fun p => by cases p <;> rfl⟩
  | .s p d r, h => by
      have h' := Qn.and_split (show (!isl r.hd p && r.ok) = true from h)
      show Hd (some p) (r2 (gq p d * r.q * x.q))
      rw [Qn.mul_assoc, r2_mul, r2_gq]
      exact hd_put (hd_q x r h'.2) p (not_eq h'.1)

/-- the end read modulo 2 -/
def en2 (x : Qn Bool) : En :=
  bif x.c then (bif x.d then .o .B else .o .T) else bif x.d then .o .F else bif x.b then (bif x.a then .r else .s) else .e
theorem en2_q (x : En) : en2 (r2 x.q) = x := by
  cases x with
  | o p => cases p <;> rfl
  | e => rfl
  | r => rfl
  | s => rfl

theorem inv_gq (p : Lt) (d : Bool) : Inv (gq p d) :=
  inv_of_norm (by cases p <;> cases d <;> exact nz _)
/-- a letter once and a letter twice do not begin two normal forms of one quaternion -/
theorem no_mix (p : Lt) {X Y : Qn Int} {o o' : Option Lt} (hX : Hd o (r2 X)) (hY : Hd o' (r2 Y)) (h1 : isl o p = false)
    (h2 : isl o' p = false) (h : Pr (lq p * X) (oq p * Y)) : False := by
  have a := Pr.mul (.of_eq (rfl : Qn.conj (lq p) = Qn.conj (lq p))) h
  rw [← Qn.mul_assoc, ← Qn.mul_assoc, show Qn.conj (lq p) * lq p = Qn.k 12 by cases p <;> rfl,
    show Qn.conj (lq p) * oq p = Qn.k 2 * lq p by cases p <;> rfl, Qn.mul_assoc (Qn.k 2)] at a
  have b : Pr X (lq p * Y) := ((Pr.int (nz 11) X).symm.trans a).trans (Pr.int (nz 1) _)
  have e : r2 (lq p * Y) = mul2 (m2 p) (r2 Y) := by rw [r2_mul]; exact congrArg (mul2 · _) (r2_gq p false)
  have hp := hd_put hY p h2
  rw [← e] at hp
  have c := pr_r2 hX.1 hp.1 b
  have z := hp.2 p
  rw [← c, hX.2 p, h1] at z
  revert z; cases p <;> exact fun h => Bool.noConfusion h

/-- two normal forms whose quaternions have a common multiple have one string and one end -/
theorem nf_one (x y : En) : ∀ r s : Ru, r.ok = true → s.ok = true → Pr (r.q * x.q) (s.q * y.q) → r = s ∧ x = y
  | .n, .n, _, _, h => by
      refine ⟨rfl, ?_⟩
      have a := pr_r2 (hd_q x .n rfl).1 (hd_q y .n rfl).1 h
      have a' : r2 (Qn.k 1 * x.q) = r2 (Qn.k 1 * y.q) := a
      rw [Qn.one_mul, Qn.one_mul] at a'
      rw [← en2_q x, ← en2_q y, a']
  | .n, .s p d s, h1, h2, h => by
      have a := pr_r2 (hd_q x _ h1).1 (hd_q y _ h2).1 h
      have b := (hd_q x _ h1).2 p
      rw [a, (hd_q y _ h2).2 p] at b
      revert b; cases p <;> exact fun h => Bool.noConfusion h
  | .s p d r, .n, h1, h2, h => by
      have a := pr_r2 (hd_q x _ h1).1 (hd_q y _ h2).1 h
      have b := (hd_q x _ h1).2 p
      rw [a, (hd_q y _ h2).2 p] at b
      revert b; cases p <;> exact fun h => Bool.noConfusion h
  | .s p d r, .s q e s, h1, h2, h => by
      have a := pr_r2 (hd_q x _ h1).1 (hd_q y _ h2).1 h
      have b := (hd_q x _ h1).2 q
      rw [a, (hd_q y _ h2).2 q] at b
      have pq : p = q := isl_eq (b.symm.trans (by cases q <;> rfl))
      subst pq
      have h1' := Qn.and_split (show (!isl r.hd p && r.ok) = true from h1)
      have h2' := Qn.and_split (show (!isl s.hd p && s.ok) = true from h2)
      have h' : Pr (gq p d * r.q * x.q) (gq p e * s.q * y.q) := h
      rw [Qn.mul_assoc, Qn.mul_assoc] at h'
      cases d <;> cases e
      · have ih := nf_one x y r s h1'.2 h2'.2 (h'.cancel (inv_gq p false))
        exact ⟨congrArg (Ru.s p false) ih.1, ih.2⟩
      · exact (no_mix p (hd_q x r h1'.2) (hd_q y s h2'.2) (not_eq h1'.1) (not_eq h2'.1) h').elim
      · exact (no_mix p (hd_q y s h2'.2) (hd_q x r h1'.2) (not_eq h2'.1) (not_eq h1'.1) h'.symm).elim
      · have ih := nf_one x y r s h1'.2 h2'.2 (h'.cancel (inv_gq p true))
        exact ⟨congrArg (Ru.s p true) ih.1, ih.2⟩

theorem lp_one : ∀ n m : Nat, (lp n).length = (lp m).length → n = m
  | 0, 0, _ => rfl
  | 0, m + 1, h => Nat.noConfusion (show 0 = (lp m).length + 1 + 1 + 1 + 1 + 1 + 1 from h)
  | n + 1, 0, h => Nat.noConfusion (show (lp n).length + 1 + 1 + 1 + 1 + 1 + 1 = 0 from h)
  | n + 1, m + 1, h => congrArg (· + 1) (lp_one n m
      (addCancel (k := 6) (show (lp n).length + 6 = (lp m).length + 6 from h)))

/-- **A metatheorem.** Two closed words of one length whose quaternions have a common multiple by integers other than 0
are tied by the eleven lines. -/
theorem tie_of_pr {u v : Wd} (hl : u.len = v.len) (h : Pr u.q v.q) : Tie u v := by
  have su := st_nf (fl u)
  have sv := st_nf (fl v)
  have ru := st_rq su
  have rv := st_rq sv
  have ou := ok_nf (fl u)
  have ov := ok_nf (fl v)
  have p : Pr (rq (nf (fl u)).str) (rq (nf (fl v)).str) := by rw [← ru.1, ← rv.1, rq_fl, rq_fl]; exact h
  have q := ((pr_nf _).symm.trans p).trans (pr_nf _)
  have o := nf_one _ _ _ _ ou ov q
  have l : (nf (fl u)).str.length = (nf (fl v)).str.length := by rw [← ru.2, ← rv.2, ln_fl, ln_fl]; exact hl
  generalize nf (fl u) = f at su o l
  generalize nf (fl v) = g at sv o l
  obtain ⟨w, x, n⟩ := f
  obtain ⟨w', x', n'⟩ := g
  obtain ⟨o1, o2⟩ := o
  cases (show w = w' from o1)
  cases (show x = x' from o2)
  have l' : (w.str ++ (lp n ++ x.str)).length = (w.str ++ (lp n' ++ x.str)).length := l
  rw [ln_app, ln_app, ln_app, ln_app] at l'
  cases lp_one n n' (addCancel (lcanNat l'))
  have t := (su.trans sv.symm).2 [] (by rw [app_nil]; exact ol_fl u)
  rw [app_nil, app_nil] at t
  exact .trans (tie_fl u) (.trans t (tie_fl v).symm)

/-- **A metatheorem.** The least relation on the closed words that holds the eleven lines is one length and one
quaternion. -/
theorem tie_iff (u v : Wd) : Tie u v ↔ u.len = v.len ∧ u.q = v.q :=
  ⟨kq_of_tie, fun h => tie_of_pr h.1 (.of_eq h.2)⟩

namespace Tie
#print axioms refl
#print axioms symm
#print axioms trans
#print axioms n23
#print axioms glue
#print axioms c3
#print axioms c1
#print axioms cong
end Tie
#print axioms app_assoc
#print axioms app_nil
#print axioms ol_app
#print axioms not_not
#print axioms ol_fl
#print axioms flat1
#print axioms flat3
#print axioms tie_fl
#print axioms behind
#print axioms unbehind
namespace St
#print axioms refl
#print axioms symm
#print axioms trans
#print axioms right
#print axioms snoc
#print axioms cons
#print axioms left
#print axioms mid
#print axioms cancel
#print axioms of_end
end St
#print axioms st_ex
#print axioms sw_sw
#print axioms st_move
#print axioms st_cc
#print axioms st_lap_aux
#print axioms st_lap
#print axioms st_lap1
#print axioms st_lpq
#print axioms st_lps
#print axioms st_en
#print axioms isl_eq
#print axioms st_ru
#print axioms lp_add
#print axioms st_put
#print axioms st_nf
#print axioms hd_sw
#print axioms ok_sw
#print axioms ok_put
#print axioms ok_nf
#print axioms rq_app
#print axioms rq_fl
#print axioms rq_cb
#print axioms ln_app
#print axioms ln_fl
#print axioms ln_cb
#print axioms kq_of_tie
#print axioms st_rq
namespace Pr
#print axioms one0
#print axioms of_eq
#print axioms symm
#print axioms trans
#print axioms mul
#print axioms int
#print axioms cancel
end Pr
#print axioms pr_ru
#print axioms pr_en
#print axioms pr_lp
#print axioms pr_nf
#print axioms r2_mul
#print axioms r2_k
#print axioms pr_r2
#print axioms r2_gq
#print axioms hd_put
#print axioms not_eq
#print axioms hd_q
#print axioms en2_q
#print axioms inv_gq
#print axioms no_mix
#print axioms nf_one
#print axioms lp_one
#print axioms tie_of_pr
#print axioms tie_iff

end Tristar3.Meta.Rank
