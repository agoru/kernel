module

public import MetaForm
public import MetaLengths

/-! # Metatheorems: what the lines say at a word variable, the lap past a word and every pair at once

**A metatheorem**. Statements about every derivation over the lines, read with Lean's core library, never a step of a
derivation (the header of `MetaLines`).

Two questions on word variables. Does the lap `L = x⁶` pass every word by one chain, `L v ~ v L`? And does a list of
chains, however long, give every tie of two written words that the lines derive?

The model. The strings over one letter and the word variables, the act writing three strings one after another, the tie
equality (`sapp`, `str_lines`): the lines hold, since every exchange reads one string of five equal letters. A chain is
an equality there, so its two sides have one length and the same word variables at the same places (`chain_str`).

The lap. `L v` and `v L` part there at the first letter, so no chain concludes `L v ~ v L` (`lap_no_chain`). Beside `S3`
(`MetaLengths`) the model keeps the letters apart, and every written word passes the lap in it, so the whole family of
the ties `L w ~ w L` at the written words does not give the variable (`written_not_variable`): the values of the variable
that fail are those of no written word. The tie has no collapse form (`lap_no_collapse`), since `S3` holds it at every
word. And it adds nothing at written words: with the lines and any family of ties of written words, a tie of written
words that `L v ~ v L` helps to derive is derived without it (`lap_adds_nothing`), since the lines derive `L w ~ w L` at
each written word (`tie_lap`, by induction on the word) and a model may be read at the values of the written words alone.

Every pair. For every count `n` the lines tie `x` with `n + 1` laps to `y⁶ ... y⁶ y³ z y³`, `n` laps of `y` in front
(`far_tie`), two strings with no letter in common. A chain with a word variable cannot have such a pair as an instance:
the value of the variable stands on both sides. A chain with none has instances of one length. So no list of chains has
every such pair among its instances (`no_list`), an instance read up to the brackets. A rule with premises does no more
(`no_rules`): read a word variable that stands in no premise as a letter of its own, and it stands on both sides of the
conclusion (`rule_var`); so at such a pair every variable of the conclusion stands in a premise, and the premises, each
to be derived in its turn, grow with `n`. One rule does carry each pair to the next, `u ~ v` to `x⁶ u ~ y⁶ v`: what no
list of rules gives is the number of its steps. `tie_iff` of `MetaForm` is the statement at every pair at once, a
metatheorem by induction on the derivation.
-/

@[expose] public section

namespace Tristar3.Meta.Vars

open Rank

/-! ## Strings over one letter and the word variables -/

/-- three strings written one after another -/
def sapp (a b c : List Nat) : List Nat := a ++ b ++ c

theorem app_lcancel {α : Type} : ∀ (a : List α) {u v : List α}, a ++ u = a ++ v → u = v
  | [], _, _, h => h
  | _ :: a, _, _, h => app_lcancel a (List.cons.inj h).2

theorem len_app {α : Type} : ∀ a b : List α, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
      show (a ++ b).length + 1 = (a.length + 1) + b.length
      rw [len_app a b, Nat.succ_add]

/-- two strings of one length in front are equal when the whole strings are -/
theorem app_rcancel {α : Type} : ∀ {u v : List α} (b : List α), u.length = v.length → u ++ b = v ++ b → u = v
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | x :: u, y :: v, b, h, e => by
      have h1 := (List.cons.inj e).1
      have h2 := app_rcancel b (Nat.succ.inj h) (List.cons.inj e).2
      rw [h1, h2]

theorem add_rcancel : ∀ {m n : Nat} (k : Nat), m + k = n + k → m = n
  | _, _, 0, h => h
  | _, _, k + 1, h => add_rcancel k (Nat.succ.inj h)

theorem len_of_app {α : Type} {u v b : List α} (h : u ++ b = v ++ b) : u.length = v.length := by
  have e := congrArg List.length h
  rw [len_app, len_app] at e
  exact add_rcancel _ e

/-- the strings over one letter and the word variables hold the eleven lines, at any three letters read as one string -/
theorem str_lines (g : List Nat) : Lines sapp g g g Eq where
  carry := fun _ _ _ _ h => by rw [h]
  pullF := fun a b _ _ h => app_lcancel (a ++ b) h
  pullB := fun a b u v h => by
    have h1 : u ++ (a ++ b) = v ++ (a ++ b) := by
      rw [← app_assoc, ← app_assoc]; exact h
    exact app_rcancel (a ++ b) (len_of_app h1) h1
  eBTF := rfl
  eFTB := rfl
  eTFB := rfl
  eBFT := rfl
  eTBF := rfl
  eFBT := rfl
  meet := fun _ _ _ h1 h2 => h1.trans h2.symm
  nest := fun a b l d e => by
    show a ++ b ++ l ++ d ++ e = a ++ (b ++ l ++ d) ++ e
    rw [app_assoc a b l, app_assoc a (b ++ l) d]

/-- a word read as its string: `0` at each letter, `n + 1` at the word variable `n` -/
def str (t : Tm) : List Nat := t.ev sapp [0] [0] [0] (fun n => [n + 1])

/-- the two sides of a chain are one string: one length, and the same word variables at the same places; so no string of
letters passes a word variable, `P v ~ v P`, by a chain -/
theorem chain_str {s t : Tm} (h : str s = str t → False) : Chain s t → False :=
  not_chain (str_lines [0]) (fun n => [n + 1]) h

/-! ## The lap past a word -/

/-- the lap in front of a word, `L w` -/
def lapF (w : Tm) : Tm := .tri .T .T (.tri .T .T (.tri .T .T w))
/-- the lap behind a word, `w L` -/
def lapB (w : Tm) : Tm := .tri (.tri (.tri w .T .T) .T .T) .T .T

/-- **A metatheorem.** No chain concludes that the lap passes a word variable, `L v ~ v L`. -/
theorem lap_no_chain : Chain (lapF (.v 0)) (lapB (.v 0)) → False :=
  chain_str (fun h => Nat.noConfusion (List.cons.inj h).1)

/-- a closed word as a word of the signature -/
def wtm : Wd → Tm
  | .l .F => .F
  | .l .B => .B
  | .l .T => .T
  | .tri a b c => .tri (wtm a) (wtm b) (wtm c)

/-- the ties `L w ~ w L` at the closed words -/
def LapWritten (s t : Tm) : Prop := ∃ w : Wd, s = lapF (wtm w) ∧ t = lapB (wtm w)
/-- the ties `L w ~ w L` at every word, the word variables among them -/
def LapAll (s t : Tm) : Prop := ∃ w : Tm, s = lapF w ∧ t = lapB w

/-- a string beside a permutation of three points: the lines hold with the letters apart -/
def ptri3 (a b c : List Nat × Perm 3) : List Nat × Perm 3 := (sapp a.1 b.1 c.1, qtri a.2 b.2 c.2)
def ptie3 (a b : List Nat × Perm 3) : Prop := a.1 = b.1 ∧ qtie a.2 b.2

theorem pair_lines : Lines ptri3 ([0], s3F) ([0], s3B) ([0], s3T) ptie3 where
  carry := fun _ _ _ _ h => ⟨(str_lines [0]).carry _ _ _ _ h.1, s3_lines.carry _ _ _ _ h.2⟩
  pullF := fun _ _ _ _ h => ⟨(str_lines [0]).pullF _ _ _ _ h.1, s3_lines.pullF _ _ _ _ h.2⟩
  pullB := fun _ _ _ _ h => ⟨(str_lines [0]).pullB _ _ _ _ h.1, s3_lines.pullB _ _ _ _ h.2⟩
  eBTF := ⟨rfl, s3_lines.eBTF⟩
  eFTB := ⟨rfl, s3_lines.eFTB⟩
  eTFB := ⟨rfl, s3_lines.eTFB⟩
  eBFT := ⟨rfl, s3_lines.eBFT⟩
  eTBF := ⟨rfl, s3_lines.eTBF⟩
  eFBT := ⟨rfl, s3_lines.eFBT⟩
  meet := fun _ _ _ h1 h2 => ⟨(str_lines [0]).meet _ _ _ h1.1 h2.1, s3_lines.meet _ _ _ h1.2 h2.2⟩
  nest := fun _ _ _ _ _ => ⟨(str_lines [0]).nest _ _ _ _ _, s3_lines.nest _ _ _ _ _⟩

/-- the string and the permutation of a word are read apart -/
theorem pair_ev (ρ : Nat → List Nat × Perm 3) : ∀ t : Tm,
    t.ev ptri3 ([0], s3F) ([0], s3B) ([0], s3T) ρ =
      (t.ev sapp [0] [0] [0] (fun n => (ρ n).1), t.ev qtri s3F s3B s3T (fun n => (ρ n).2))
  | .F => rfl
  | .B => rfl
  | .T => rfl
  | .v _ => rfl
  | .tri a b c => by
      show ptri3 _ _ _ = _
      rw [pair_ev ρ a, pair_ev ρ b, pair_ev ρ c]; rfl

/-- a string of one letter alone -/
def Ones : List Nat → Prop
  | [] => True
  | n :: l => n = 0 ∧ Ones l
theorem ones_app : ∀ {a b : List Nat}, Ones a → Ones b → Ones (a ++ b)
  | [], _, _, hb => hb
  | _ :: _, _, ha, hb => ⟨ha.1, ones_app ha.2 hb⟩
/-- a letter passes a string of that letter alone -/
theorem ones_snoc : ∀ {a : List Nat}, Ones a → a ++ [0] = 0 :: a
  | [], _ => rfl
  | n :: a, h => by
      show n :: (a ++ [0]) = 0 :: n :: a
      rw [ones_snoc h.2, h.1]
/-- a closed word is read as a string of one letter -/
theorem wd_ones (ρ : Nat → List Nat) : ∀ w : Wd, Ones ((wtm w).ev sapp [0] [0] [0] ρ)
  | .l .F => ⟨rfl, trivial⟩
  | .l .B => ⟨rfl, trivial⟩
  | .l .T => ⟨rfl, trivial⟩
  | .tri a b c => ones_app (ones_app (wd_ones ρ a) (wd_ones ρ b)) (wd_ones ρ c)

theorem snoc2 {a : List Nat} (h : Ones a) : a ++ [0] ++ [0] = 0 :: 0 :: a := by
  rw [ones_snoc h]
  exact congrArg (0 :: ·) (ones_snoc h)

theorem lap_str {a : List Nat} (h : Ones a) :
    0 :: 0 :: 0 :: 0 :: 0 :: 0 :: a = a ++ [0] ++ [0] ++ [0] ++ [0] ++ [0] ++ [0] := by
  have h2 : Ones (0 :: 0 :: a) := ⟨rfl, rfl, h⟩
  have h4 : Ones (0 :: 0 :: 0 :: 0 :: a) := ⟨rfl, rfl, h2⟩
  rw [snoc2 h, snoc2 h2, snoc2 h4]

/-- the lap is read in `S3` as no change, in front of a word and behind it -/
theorem s3_lap (p : Perm 3) :
    qtie (qtri s3T s3T (qtri s3T s3T (qtri s3T s3T p))) (qtri (qtri (qtri p s3T s3T) s3T s3T) s3T s3T) := fun i hi => by
  have sq : ∀ i, i < 3 → s3T.f (s3T.f i) = i := s3_sq .T
  have hp := p.f_lt i hi
  show p.f (s3T.f (s3T.f (s3T.f (s3T.f (s3T.f (s3T.f i)))))) = s3T.f (s3T.f (s3T.f (s3T.f (s3T.f (s3T.f (p.f i))))))
  rw [sq i hi, sq i hi, sq i hi, sq _ hp, sq _ hp, sq _ hp]

/-- in the strings beside `S3` the lap passes every closed word -/
theorem pair_written : Holds ptri3 ([0], s3F) ([0], s3B) ([0], s3T) ptie3 LapWritten := fun s t h ρ => by
  obtain ⟨w, rfl, rfl⟩ := h
  rw [pair_ev, pair_ev]
  exact ⟨lap_str (wd_ones _ w), s3_lap _⟩

/-- **A metatheorem.** The lines with every tie `L w ~ w L` at a written word do not give `L v ~ v L` at a word variable:
the letters stay apart in the model, and the value of the variable that fails is the value of no written word. -/
theorem written_not_variable : Implies LapWritten (lapF (.v 0)) (lapB (.v 0)) → False :=
  not_implies pair_lines pair_written (fun n => ([n + 1], s3T)) (fun h => Nat.noConfusion (List.cons.inj h.1).1)

/-- the letters of the strings beside `S3` are apart -/
theorem pair_apart : (ptie3 ([0], s3F) ([0], s3B) → False) ∧ (ptie3 ([0], s3F) ([0], s3T) → False) ∧
    (ptie3 ([0], s3B) ([0], s3T) → False) :=
  ⟨fun h => s3_apart.1 h.2, fun h => s3_apart.2.1 h.2, fun h => s3_apart.2.2 h.2⟩

/-- `S3` holds `L w ~ w L` at every word -/
theorem s3_lap_all : Holds (@qtri 3) s3F s3B s3T qtie LapAll := fun s t h ρ => by
  obtain ⟨w, rfl, rfl⟩ := h
  exact s3_lap _

/-- **A metatheorem.** `L v ~ v L` at every word has no collapse form: no derived rule takes it to a tie of two letters. -/
theorem lap_no_collapse : NoCollapse LapAll := fun a b hab =>
  not_implies s3_lines s3_lap_all (fun _ => s3T) (s3_letters a b hab)

/-! ## At written words the lap adds nothing -/

/-- the lap passes every closed word: a tie of the least relation, by the letters of the word one after another -/
theorem tie_lap (w : Wd) : Tie (.tri (.l .T) (.l .T) (.tri (.l .T) (.l .T) (.tri (.l .T) (.l .T) w)))
    (.tri (.tri (.tri w (.l .T) (.l .T)) (.l .T) (.l .T)) (.l .T) (.l .T)) := by
  refine (tie_fl _).trans (Tie.trans ?_ (tie_fl _).symm)
  have h : ol (lp 1 ++ fl w) = true := by
    have := ol_fl w
    exact show ol (lap ++ fl w) = true from (ol_app lap (fl w)).trans (by rw [this]; rfl)
  have a := (st_lps 1 (fl w)).2 [] (by rw [app_nil]; exact h)
  rw [app_nil, app_nil] at a
  have e : fl w ++ lp 1 = fl (.tri (.tri (.tri w (.l .T) (.l .T)) (.l .T) (.l .T)) (.l .T) (.l .T)) := by
    show fl w ++ (lap ++ []) = fl w ++ [.T] ++ [.T] ++ [.T] ++ [.T] ++ [.T] ++ [.T]
    have h1 : fl w ++ [.T] ++ [.T] = fl w ++ [.T, .T] := app_assoc _ _ _
    have h2 : fl w ++ [.T, .T] ++ [.T] = fl w ++ [.T, .T, .T] := app_assoc _ _ _
    have h3 : fl w ++ [.T, .T, .T] ++ [.T] = fl w ++ [.T, .T, .T, .T] := app_assoc _ _ _
    have h4 : fl w ++ [.T, .T, .T, .T] ++ [.T] = fl w ++ [.T, .T, .T, .T, .T] := app_assoc _ _ _
    have h5 : fl w ++ [.T, .T, .T, .T, .T] ++ [.T] = fl w ++ [.T, .T, .T, .T, .T, .T] := app_assoc _ _ _
    rw [h1, h2, h3, h4, h5]; rfl
  rw [e] at a
  exact a

/-- the ties of a family of closed words, as ties of the signature -/
def Written (P : Wd → Wd → Prop) (s t : Tm) : Prop := ∃ u v : Wd, P u v ∧ s = wtm u ∧ t = wtm v

/-- a closed word is its own value among the closed words -/
theorem wtm_ev (ρ : Nat → Wd) : ∀ w : Wd, (wtm w).ev Wd.tri (.l .F) (.l .B) (.l .T) ρ = w
  | .l .F => rfl
  | .l .B => rfl
  | .l .T => rfl
  | .tri a b c => by
      show Wd.tri _ _ _ = _
      rw [wtm_ev ρ a, wtm_ev ρ b, wtm_ev ρ c]

/-- **A metatheorem.** At written words `L v ~ v L` adds nothing (stated as a denial, the form of this folder; the proof
gives the tie from the lines and the family): what the lines, a family of ties of written words and
`L v ~ v L` at every word give at two written words, the lines and the family give. A model of the lines and the family
is read at the values of the closed words alone; there the lap passes every word, since the lines derive it at each. -/
theorem lap_adds_nothing {P : Wd → Wd → Prop} {a b : Wd}
    (hn : Implies (Written P) (wtm a) (wtm b) → False)
    (hi : Implies (fun s t => Written P s t ∨ LapAll s t) (wtm a) (wtm b)) : False := hn fun Word tri F B T K h hP ρ => by
  let V : Wd → Word := fun w => (wtm w).ev tri F B T ρ
  have hl : Lines Wd.tri (.l .F) (.l .B) (.l .T) (fun u v => K (V u) (V v)) := {
    carry := fun _ _ _ _ e => h.carry _ _ _ _ e
    pullF := fun _ _ _ _ e => h.pullF _ _ _ _ e
    pullB := fun _ _ _ _ e => h.pullB _ _ _ _ e
    eBTF := h.eBTF
    eFTB := h.eFTB
    eTFB := h.eTFB
    eBFT := h.eBFT
    eTBF := h.eTBF
    eFBT := h.eFBT
    meet := fun _ _ _ e1 e2 => h.meet _ _ _ e1 e2
    nest := fun _ _ _ _ _ => h.nest _ _ _ _ _ }
  have hr : ∀ u : Wd, K (V u) (V u) := fun u =>
    h.pullF _ _ _ _ (h.meet _ _ _ (h.nest (V u) (V u) (V u) (V u) (V u)) (h.nest (V u) (V u) (V u) (V u) (V u)))
  have ht : ∀ u v : Wd, Tie u v → K (V u) (V v) := fun u v e => by
    induction e with
    | carry u v a c _ e => exact h.carry _ _ _ _ e
    | pullF a b u v _ e => exact h.pullF _ _ _ _ e
    | pullB a b u v _ e => exact h.pullB _ _ _ _ e
    | ex p q =>
      cases p <;> cases q
      · exact hr _
      · exact h.eFBT
      · exact h.eFTB
      · exact h.eBFT
      · exact hr _
      · exact h.eBTF
      · exact h.eTFB
      · exact h.eTBF
      · exact hr _
    | meet a b c _ _ e1 e2 => exact h.meet _ _ _ e1 e2
    | nest a b l d e => exact h.nest _ _ _ _ _
  have hh : Holds Wd.tri (.l .F) (.l .B) (.l .T) (fun u v => K (V u) (V v))
      (fun s t => Written P s t ∨ LapAll s t) := fun s t hs σ => by
    rcases hs with ⟨u, v, hp, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
    · show K (V _) (V _)
      rw [wtm_ev, wtm_ev]
      exact hP _ _ ⟨u, v, hp, rfl, rfl⟩ ρ
    · exact ht _ _ (tie_lap _)
  have e := hi Wd Wd.tri _ _ _ _ hl hh (fun _ => .l .T)
  rw [wtm_ev, wtm_ev] at e
  exact e

/-! ## Every pair at once -/

/-- a member of a list -/
def Has {α : Type} (x : α) : List α → Prop
  | [] => False
  | y :: l => y = x ∨ Has x l

theorem has_left {α : Type} {x : α} : ∀ {a : List α} (b : List α), Has x a → Has x (a ++ b)
  | _ :: _, _, .inl h => .inl h
  | _ :: _, b, .inr h => .inr (has_left b h)
theorem has_right {α : Type} {x : α} : ∀ (a : List α) {b : List α}, Has x b → Has x (a ++ b)
  | [], _, h => h
  | _ :: a, _, h => .inr (has_right a h)
theorem has_app {α : Type} {x : α} : ∀ {a b : List α}, Has x (a ++ b) → Has x a ∨ Has x b
  | [], _, h => .inr h
  | _ :: _, _, .inl h => .inl (.inl h)
  | _ :: _, _, .inr h => (has_app h).elim (fun h => .inl (.inr h)) .inr

/-- a word with written words put for its word variables: an instance of it -/
def sub (σ : Nat → Wd) (t : Tm) : Wd := t.ev Wd.tri (.l .F) (.l .B) (.l .T) σ

/-- the letters of the value of a word variable stand in every instance of a word that names the variable -/
theorem sub_has (σ : Nat → Wd) {n : Nat} {x : Lt} (hx : Has x (fl (σ n))) :
    ∀ t : Tm, Has (n + 1) (str t) → Has x (fl (sub σ t))
  | .F, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .B, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .T, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .v m, h => h.elim (fun (e : m + 1 = n + 1) => by
      have e : m = n := Nat.succ.inj e
      rw [← e] at hx; exact hx) False.elim
  | .tri a b c, h => (has_app (a := str a ++ str b) h).elim
      (fun h => (has_app h).elim (fun h => has_left _ (has_left _ (sub_has σ hx a h)))
        (fun h => has_left _ (has_right _ (sub_has σ hx b h))))
      (fun h => has_right _ (sub_has σ hx c h))

/-- a word that names no word variable has instances of one length -/
theorem sub_len (σ : Nat → Wd) : ∀ t : Tm, (∀ n, Has (n + 1) (str t) → False) → (fl (sub σ t)).length = (str t).length
  | .F, _ => rfl
  | .B, _ => rfl
  | .T, _ => rfl
  | .v m, h => (h m (.inl rfl)).elim
  | .tri a b c, h => by
      have ha := sub_len σ a (fun n e => h n (has_left _ (has_left _ e)))
      have hb := sub_len σ b (fun n e => h n (has_left _ (has_right (str a) e)))
      have hc := sub_len σ c (fun n e => h n (has_right (str a ++ str b) e))
      show (fl (sub σ a) ++ fl (sub σ b) ++ fl (sub σ c)).length = (str a ++ str b ++ str c).length
      rw [len_app, len_app, len_app, len_app, ha, hb, hc]

/-- a string names a word variable, or it names none -/
theorem var_or : ∀ l : List Nat, (∃ n, Has (n + 1) l) ∨ (∀ n, Has (n + 1) l → False)
  | [] => .inr (fun _ h => h)
  | 0 :: l => (var_or l).elim (fun ⟨n, h⟩ => .inl ⟨n, .inr h⟩)
      (fun h => .inr (fun n e => e.elim (fun e => Nat.noConfusion e) (h n)))
  | (n + 1) :: _ => .inl ⟨n, .inl rfl⟩

/-- a word has a first letter -/
theorem fl_has : ∀ w : Wd, ∃ x, Has x (fl w)
  | .l x => ⟨x, .inl rfl⟩
  | .tri a _ _ => (fl_has a).elim (fun x h => ⟨x, has_left _ (has_left _ h)⟩)

/-- `n` laps of `y` -/
def yl : Nat → List Lt
  | 0 => []
  | n + 1 => cu .F ++ cu .F ++ yl n
/-- `x` with `n + 1` laps of `x` in front: a string of `x` alone -/
def farT (n : Nat) : List Lt := lp n ++ [.T, .T, .T, .T, .T, .T, .T]
/-- `y³ z y³` with `n` laps of `y` in front: a string with no `x` -/
def farF (n : Nat) : List Lt := yl n ++ [.F, .F, .F, .B, .F, .F, .F]

theorem st_yl : ∀ n : Nat, St (yl n) (lp n)
  | 0 => .refl _
  | n + 1 => ((st_lap .F).right (yl n)).trans ((st_yl n).left lap)

theorem st_far (n : Nat) : St (farF n) (farT n) :=
  ((st_yl n).right _).trans (St.left (((st_move .F .B).right (cu .F)).trans
    ((st_lap .F).cons .T |>.trans ((st_lap1 .T).symm))) (lp n))

/-- the two strings of the pair as words, read as right combs, are tied by the lines at every `n` -/
theorem far_tie (n : Nat) : Tie (cb (farT n)) (cb (farF n)) := by
  have o : ∀ n, ol (farT n) = true := fun n => by
    induction n with
    | zero => rfl
    | succ n e => exact (show ol (farT (n + 1)) = (!!!!!!ol (farT n)) from rfl).trans (by rw [e]; rfl)
  have a := (st_far n).symm.2 [] (by rw [app_nil]; exact o n)
  rw [app_nil, app_nil] at a
  exact a

theorem lp_T : ∀ (n : Nat) (x : Lt), Has x (farT n) → x = .T
  | 0, _, h => by
      rcases h with h | h | h | h | h | h | h | h
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.elim
  | n + 1, x, h => by
      rcases h with h | h | h | h | h | h | h
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact h.symm
      · exact lp_T n x h
theorem yl_T : ∀ n : Nat, Has Lt.T (farF n) → False
  | 0, h => by
      rcases h with h | h | h | h | h | h | h | h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact h.elim
  | n + 1, h => by
      rcases h with h | h | h | h | h | h | h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact Lt.noConfusion h
      · exact yl_T n h
theorem lt_far : ∀ n : Nat, n < (farT n).length
  | 0 => Nat.zero_lt_succ _
  | n + 1 => Nat.succ_lt_succ (Nat.lt_of_lt_of_le (lt_far n) (Nat.le_add_right _ 5))

/-- the lengths of the first sides of a list of ties, added -/
def total : List (Tm × Tm) → Nat
  | [] => 0
  | c :: l => (str c.1).length + total l
theorem le_total : ∀ {l : List (Tm × Tm)} {c : Tm × Tm}, Has c l → (str c.1).length ≤ total l
  | _ :: _, _, .inl h => by rw [← h]; exact Nat.le_add_right _ _
  | _ :: _, _, .inr h => Nat.le_trans (le_total h) (Nat.le_add_left _ _)

/-- **A metatheorem.** No list of chains has every tie of two written words that the lines derive among its instances: at
some `n` the pair `farT n`, `farF n`, tied by the lines (`far_tie`), is an instance of none, whatever written words are
put for the word variables and however the strings are bracketed. -/
theorem no_list (Cs : List (Tm × Tm)) (hC : ∀ c, Has c Cs → Chain c.1 c.2)
    (cover : ∀ n, ∃ c, Has c Cs ∧ ∃ σ : Nat → Wd, fl (sub σ c.1) = farT n ∧ fl (sub σ c.2) = farF n) : False := by
  obtain ⟨c, hc, σ, h1, h2⟩ := cover (total Cs)
  have e : str c.1 = str c.2 := hC c hc _ _ _ _ _ _ (str_lines [0]) (fun n => [n + 1])
  rcases var_or (str c.1) with ⟨n, hn⟩ | hn
  · obtain ⟨x, hx⟩ := fl_has (σ n)
    have a := sub_has σ hx c.1 hn
    have b := sub_has σ hx c.2 (by rw [← e]; exact hn)
    rw [h1] at a
    rw [h2, lp_T _ x a] at b
    exact yl_T _ b
  · have l := sub_len σ c.1 hn
    rw [h1] at l
    have g := lt_far (total Cs)
    rw [l] at g
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le g (le_total hc))

/-! ## Rules: the length of an instance stands in its premises -/

/-- a rule with premises: in every model of the lines, at every reading at which its premises hold, its conclusion holds.
A chain is the case with none. -/
def Rule (H : List (Tm × Tm)) (s t : Tm) : Prop :=
  ∀ (Word : Type) (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop),
    Lines tri F B T K → ∀ ρ : Nat → Word,
      (∀ c, Has c H → K (c.1.ev tri F B T ρ) (c.2.ev tri F B T ρ)) → K (s.ev tri F B T ρ) (t.ev tri F B T ρ)

/-- a string of `n` letters -/
def zer : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zer n
theorem zer_add : ∀ m n : Nat, zer m ++ zer n = zer (m + n)
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by rw [Nat.succ_add]; exact congrArg (0 :: ·) (zer_add m n)
theorem zer_one : ∀ n : Nat, Has 1 (zer n) → False
  | 0, h => h
  | n + 1, h => h.elim (fun e => Nat.noConfusion e) (zer_one n)

/-- the word variable `m` read as a letter of its own, every other one as a string of its value's length -/
def fresh (σ : Nat → Wd) (m : Nat) (k : Nat) : List Nat :=
  match Nat.decEq k m with
  | isTrue _ => [1]
  | isFalse _ => zer (fl (σ k)).length
/-- a word at that reading -/
def evf (σ : Nat → Wd) (m : Nat) (t : Tm) : List Nat := t.ev sapp [0] [0] [0] (fresh σ m)

theorem fresh_has (σ : Nat → Wd) (m : Nat) : ∀ t : Tm, Has (m + 1) (str t) → Has 1 (evf σ m t)
  | .F, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .B, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .T, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .v k, h => by
      show Has 1 (fresh σ m k)
      unfold fresh
      split
      · exact .inl rfl
      · next hk _ => exact h.elim (fun e => (hk (Nat.succ.inj e)).elim) False.elim
  | .tri a b c, h => (has_app (a := str a ++ str b) h).elim
      (fun h => (has_app h).elim (fun h => has_left _ (has_left _ (fresh_has σ m a h)))
        (fun h => has_left _ (has_right _ (fresh_has σ m b h))))
      (fun h => has_right _ (fresh_has σ m c h))

theorem fresh_back (σ : Nat → Wd) (m : Nat) : ∀ t : Tm, Has 1 (evf σ m t) → Has (m + 1) (str t)
  | .F, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .B, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .T, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .v k, h => by
      have h : Has 1 (fresh σ m k) := h
      unfold fresh at h
      split at h
      · next hk _ => exact .inl (congrArg Nat.succ hk)
      · exact (zer_one _ h).elim
  | .tri a b c, h => (has_app (a := evf σ m a ++ evf σ m b) h).elim
      (fun h => (has_app h).elim (fun h => has_left _ (has_left _ (fresh_back σ m a h)))
        (fun h => has_left _ (has_right _ (fresh_back σ m b h))))
      (fun h => has_right _ (fresh_back σ m c h))

theorem fresh_zer (σ : Nat → Wd) (m : Nat) : ∀ t : Tm, (Has (m + 1) (str t) → False) →
    evf σ m t = zer (fl (sub σ t)).length
  | .F, _ => rfl
  | .B, _ => rfl
  | .T, _ => rfl
  | .v k, h => by
      show fresh σ m k = _
      unfold fresh
      split
      · next hk _ => exact (h (.inl (congrArg Nat.succ hk))).elim
      · rfl
  | .tri a b c, h => by
      have ha := fresh_zer σ m a (fun e => h (has_left _ (has_left _ e)))
      have hb := fresh_zer σ m b (fun e => h (has_left _ (has_right (str a) e)))
      have hc := fresh_zer σ m c (fun e => h (has_right (str a ++ str b) e))
      show evf σ m a ++ evf σ m b ++ evf σ m c = zer (fl (sub σ a) ++ fl (sub σ b) ++ fl (sub σ c)).length
      rw [ha, hb, hc, zer_add, zer_add, len_app, len_app]

/-- a word variable of a rule's conclusion that stands on one side alone stands in a premise, once an instance of the
rule has premises whose two sides have one length -/
theorem rule_var {H : List (Tm × Tm)} {s t : Tm} (σ : Nat → Wd) (m : Nat)
    (he : ∀ c, Has c H → (fl (sub σ c.1)).length = (fl (sub σ c.2)).length)
    (hf : ∀ c, Has c H → (Has (m + 1) (str c.1) → False) ∧ (Has (m + 1) (str c.2) → False))
    (hs : Has (m + 1) (str s)) (ht : Has (m + 1) (str t) → False) : Rule H s t → False := fun hr => by
  have e : evf σ m s = evf σ m t := hr _ _ _ _ _ _ (str_lines [0]) (fresh σ m) (fun c hc => by
    show evf σ m c.1 = evf σ m c.2
    rw [fresh_zer σ m c.1 (hf c hc).1, fresh_zer σ m c.2 (hf c hc).2, he c hc])
  have a := fresh_has σ m s hs
  rw [e] at a
  exact ht (fresh_back σ m t a)

theorem has_or (x : Nat) : ∀ l : List Nat, Has x l ∨ (Has x l → False)
  | [] => .inr id
  | y :: l => match Nat.decEq y x with
    | isTrue e => .inl (.inl e)
    | isFalse e => (has_or x l).elim (fun h => .inl (.inr h)) (fun h => .inr (fun g => g.elim e h))

/-- a word variable stands in a premise of a list, or in none -/
theorem prem_or (x : Nat) : ∀ H : List (Tm × Tm), (∃ c, Has c H ∧ (Has x (str c.1) ∨ Has x (str c.2))) ∨
    (∀ c, Has c H → (Has x (str c.1) → False) ∧ (Has x (str c.2) → False))
  | [] => .inr (fun _ h => h.elim)
  | d :: H => (has_or x (str d.1)).elim (fun h => .inl ⟨d, .inl rfl, .inl h⟩) fun h1 =>
      (has_or x (str d.2)).elim (fun h => .inl ⟨d, .inl rfl, .inr h⟩) fun h2 =>
        (prem_or x H).elim (fun ⟨c, hc, h⟩ => .inl ⟨c, .inr hc, h⟩)
          (fun h => .inr (fun c hc => hc.elim (fun e => by rw [← e]; exact ⟨h1, h2⟩) (h c)))

/-- an instance of a word that names a word variable has at least the length of the value of the variable -/
theorem val_le (σ : Nat → Wd) (m : Nat) : ∀ t : Tm, Has (m + 1) (str t) → (fl (σ m)).length ≤ (fl (sub σ t)).length
  | .F, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .B, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .T, h => h.elim (fun e => Nat.noConfusion e) False.elim
  | .v k, h => h.elim (fun e => by rw [← Nat.succ.inj e]; exact Nat.le_refl _) False.elim
  | .tri a b c, h => by
      show _ ≤ (fl (sub σ a) ++ fl (sub σ b) ++ fl (sub σ c)).length
      rw [len_app, len_app]
      rcases has_app (a := str a ++ str b) h with h | h
      · refine Nat.le_trans ?_ (Nat.le_add_right _ _)
        rcases has_app h with h | h
        · exact Nat.le_trans (val_le σ m a h) (Nat.le_add_right _ _)
        · exact Nat.le_trans (val_le σ m b h) (Nat.le_add_left _ _)
      · exact Nat.le_trans (val_le σ m c h) (Nat.le_add_left _ _)

theorem add_mul' (a b : Nat) : ∀ k : Nat, (a + b) * k = a * k + b * k
  | 0 => rfl
  | k + 1 => by
      show (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
      rw [add_mul' a b k, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (b * k) a b]

/-- an instance of a word whose word variables have values of at most `N + 1` letters has at most `N + 1` letters for each
of its places -/
theorem len_le (σ : Nat → Wd) (N : Nat) : ∀ t : Tm, (∀ m, Has (m + 1) (str t) → (fl (σ m)).length ≤ N + 1) →
    (fl (sub σ t)).length ≤ (str t).length * (N + 1)
  | .F, _ => by show 1 ≤ 1 * (N + 1); rw [Nat.one_mul]; exact Nat.le_add_left 1 N
  | .B, _ => by show 1 ≤ 1 * (N + 1); rw [Nat.one_mul]; exact Nat.le_add_left 1 N
  | .T, _ => by show 1 ≤ 1 * (N + 1); rw [Nat.one_mul]; exact Nat.le_add_left 1 N
  | .v m, h => by show (fl (σ m)).length ≤ 1 * (N + 1); rw [Nat.one_mul]; exact h m (.inl rfl)
  | .tri a b c, h => by
      have ha := len_le σ N a (fun n e => h n (has_left _ (has_left _ e)))
      have hb := len_le σ N b (fun n e => h n (has_left _ (has_right (str a) e)))
      have hc := len_le σ N c (fun n e => h n (has_right (str a ++ str b) e))
      show (fl (sub σ a) ++ fl (sub σ b) ++ fl (sub σ c)).length ≤ (str a ++ str b ++ str c).length * (N + 1)
      rw [len_app, len_app, len_app, len_app, add_mul', add_mul']
      exact Nat.add_le_add (Nat.add_le_add ha hb) hc

/-- the lengths of the first sides of the conclusions of a list of rules, added -/
def totalR : List (List (Tm × Tm) × Tm × Tm) → Nat
  | [] => 0
  | r :: l => (str r.2.1).length + totalR l
theorem le_totalR : ∀ {l : List (List (Tm × Tm) × Tm × Tm)} {r : List (Tm × Tm) × Tm × Tm}, Has r l →
    (str r.2.1).length ≤ totalR l
  | _ :: _, _, .inl h => by rw [← h]; exact Nat.le_add_right _ _
  | _ :: _, _, .inr h => Nat.le_trans (le_totalR h) (Nat.le_add_left _ _)

/-- **A metatheorem.** No list of rules gives every tie of two written words that the lines derive, each by one instance
of a rule whose premises have, in that instance, two sides of one length (as every tie of written words that the lines derive
has) and at most `N` letters a side, whatever the bound `N`: every word variable of such a conclusion
stands in a premise (`rule_var`), so at the pair `farT n`, `farF n` the premises grow with `n`. With no premises this is
`no_list`. -/
theorem no_rules (N : Nat) (Rs : List (List (Tm × Tm) × Tm × Tm)) (hR : ∀ r, Has r Rs → Rule r.1 r.2.1 r.2.2)
    (cover : ∀ n, ∃ r, Has r Rs ∧ ∃ σ : Nat → Wd, fl (sub σ r.2.1) = farT n ∧ fl (sub σ r.2.2) = farF n ∧
      ∀ c, Has c r.1 → (fl (sub σ c.1)).length = (fl (sub σ c.2)).length ∧ (fl (sub σ c.1)).length ≤ N) : False := by
  obtain ⟨r, hr, σ, h1, h2, hc⟩ := cover (totalR Rs * (N + 1))
  have hv : ∀ m, Has (m + 1) (str r.2.1) → (fl (σ m)).length ≤ N + 1 := fun m hm => by
    rcases prem_or (m + 1) r.1 with ⟨c, h, h' | h'⟩ | hf
    · exact Nat.le_trans (val_le σ m c.1 h') (Nat.le_trans (hc c h).2 (Nat.le_succ N))
    · refine Nat.le_trans (val_le σ m c.2 h') ?_
      rw [← (hc c h).1]
      exact Nat.le_trans (hc c h).2 (Nat.le_succ N)
    · refine (rule_var σ m (fun c h => (hc c h).1) hf hm (fun hm' => ?_) (hR r hr)).elim
      obtain ⟨x, hx⟩ := fl_has (σ m)
      have a := sub_has σ hx r.2.1 hm
      have b := sub_has σ hx r.2.2 hm'
      rw [h1] at a
      rw [h2, lp_T _ x a] at b
      exact yl_T _ b
  have l := len_le σ N r.2.1 hv
  rw [h1] at l
  have g := lt_far (totalR Rs * (N + 1))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le g (Nat.le_trans l (Nat.mul_le_mul_right (N + 1) (le_totalR hr))))

#print axioms app_lcancel
#print axioms len_app
#print axioms app_rcancel
#print axioms add_rcancel
#print axioms len_of_app
#print axioms str_lines
#print axioms chain_str
#print axioms lap_no_chain
#print axioms pair_lines
#print axioms pair_ev
#print axioms ones_app
#print axioms ones_snoc
#print axioms wd_ones
#print axioms snoc2
#print axioms lap_str
#print axioms s3_lap
#print axioms pair_written
#print axioms written_not_variable
#print axioms pair_apart
#print axioms s3_lap_all
#print axioms lap_no_collapse
#print axioms tie_lap
#print axioms wtm_ev
#print axioms lap_adds_nothing
#print axioms has_left
#print axioms has_right
#print axioms has_app
#print axioms sub_has
#print axioms sub_len
#print axioms var_or
#print axioms fl_has
#print axioms st_yl
#print axioms st_far
#print axioms far_tie
#print axioms lp_T
#print axioms yl_T
#print axioms lt_far
#print axioms le_total
#print axioms no_list
#print axioms zer_add
#print axioms zer_one
#print axioms fresh_has
#print axioms fresh_back
#print axioms fresh_zer
#print axioms rule_var
#print axioms has_or
#print axioms prem_or
#print axioms val_le
#print axioms add_mul'
#print axioms len_le
#print axioms le_totalR
#print axioms no_rules

end Tristar3.Meta.Vars
