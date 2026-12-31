module

public import Move3Steps
public import OStr

/-!
# Bridge: the free model of the centre tie

**A bridge**: this file is not a kernel file: it imports Lean's core library (`Init`) and declares inductive types
(the three generators, strings as lists, the moves of a presentation). It states facts about the model, never a step
of a result of the kernel. It reads the one-step part of `Move3` and `NF3` (`Move3Steps`, `NF3Steps`). Every theorem
is printed and depends on no axiom: no `propext`, no `Quot.sound`, no `Classical.choice` (no `simp`, no `omega`, no
lemma of the library that uses them).

**The model.** `M = <x, y, z | yx = xz = zy>`, the dual braid monoid of three strands (J. S. Birman, K. H. Ko,
S. J. Lee, A new approach to the word and conjugacy problems in the braid groups, Adv. Math. 139 (1998) 322-353,
https://doi.org/10.1006/aima.1998.1761). Its elements are read as strings of generators up to `MEq`, the least
equivalence holding the moves: one writing of the centre replaced by another at two consecutive places. `φ` exchanges `x` and `z` and keeps `y`; on strings it reverses and exchanges.

**The evaluation.** A word is evaluated by its recursor, a fold of the model, into pairs of strings, its string and
the string of its dual: a letter to `([g], [φ g])`, the act to `(u c w, φ(w) φ(c) φ(u))`, every place read alike. The
frame is any three words whose evaluations are the three generators (`Frame`); the letters `A`, `C`, `B`, read as `x`,
`y`, `z`, are one (`frame_ACB`).

**What is proved.**
- `tie_ev`: tied words have joined evaluations, at every word.
- `dual_ev`, `spelled_dual` (second claim): the frame's duality is `φ` on evaluations.
- `ev_tie` (the tying half of the free model): written words with joined evaluations are tied. Every written word
  is tied by the nesting tie to a right comb (`comb_of_spelled`), a comb to the comb its evaluation decodes to
  (`comb_dec`), and a move of the presentation, read on the decoded combs, is a `Move` of `Move3Steps` (`step_move`):
  a front clause in a third place when the move starts at an odd place, a back clause in a first place when it starts
  at an even one. Every move between strings of odd length is one of the two. This is the reading of the presentation
  that `Move3Steps` leaves out.
- `free`: written words are tied exactly when their evaluations are joined; `ev_dec`: every string of odd length is
  the evaluation of a written word, the right comb it decodes to. The decoder `dec` reads a string of odd length
  typed as such (`OStr`): one letter, or two letters before a string of odd length, so it has a value at no other
  string.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## The generators, the strings, the presented monoid -/

/-- the generators of `M` -/
inductive G : Type where
  | x | y | z

/-- `φ`: exchanges `x` and `z`, keeps `y` -/
def G.phi : G → G
  | .x => .z
  | .y => .y
  | .z => .x

/-- a map of the letters, by its values at `x`, `y`, `z` -/
def G.sel {A : Type} (a b c : A) : G → A
  | .x => a
  | .y => b
  | .z => c

theorem G.phi_phi : ∀ g : G, g.phi.phi = g
  | .x => rfl
  | .y => rfl
  | .z => rfl

/-- the three writings of the centre `δ`: `yx`, `xz`, `zy` -/
inductive Wr : G → G → Prop where
  | yx : Wr .y .x
  | xz : Wr .x .z
  | zy : Wr .z .y

/-- one move of the presentation: a writing of the centre replaced by another at two consecutive places -/
inductive Step : List G → List G → Prop where
  | mk (l r : List G) {p q p' q' : G} : Wr p q → Wr p' q' → Step (l ++ p :: q :: r) (l ++ p' :: q' :: r)

/-- equality in `M`: the least equivalence holding the moves -/
inductive MEq : List G → List G → Prop where
  | refl (l : List G) : MEq l l
  | step {a b : List G} : Step a b → MEq a b
  | symm {a b : List G} : MEq a b → MEq b a
  | trans {a b c : List G} : MEq a b → MEq b c → MEq a c

/-! ## Lists, with no lemma of the library -/

theorem app_assoc : ∀ (a b c : List G), a ++ b ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | g :: a, b, c => congrArg (g :: ·) (app_assoc a b c)

theorem app_nil : ∀ (a : List G), a ++ [] = a
  | [] => rfl
  | g :: a => congrArg (g :: ·) (app_nil a)

/-- a move, carried behind a string -/
theorem step_left (m : List G) {a b : List G} (h : Step a b) : Step (m ++ a) (m ++ b) := by
  cases h with
  | mk l r hp hq => rw [← app_assoc, ← app_assoc]; exact Step.mk (m ++ l) r hp hq

/-- a move, carried in front of a string -/
theorem step_right (m : List G) {a b : List G} (h : Step a b) : Step (a ++ m) (b ++ m) := by
  cases h with
  | mk l r hp hq =>
    rw [app_assoc, app_assoc]
    exact Step.mk l (r ++ m) hp hq

theorem meq_left (m : List G) {a b : List G} (h : MEq a b) : MEq (m ++ a) (m ++ b) := by
  induction h with
  | refl l => exact MEq.refl _
  | step s => exact MEq.step (step_left m s)
  | symm _ ih => exact MEq.symm ih
  | trans _ _ ih1 ih2 => exact MEq.trans ih1 ih2

theorem meq_right (m : List G) {a b : List G} (h : MEq a b) : MEq (a ++ m) (b ++ m) := by
  induction h with
  | refl l => exact MEq.refl _
  | step s => exact MEq.step (step_right m s)
  | symm _ ih => exact MEq.symm ih
  | trans _ _ ih1 ih2 => exact MEq.trans ih1 ih2

/-- `MEq` is a congruence of the product -/
theorem meq_app {a a' b b' : List G} (h : MEq a a') (k : MEq b b') : MEq (a ++ b) (a' ++ b') :=
  MEq.trans (meq_right b h) (meq_left a' k)

theorem meq_app3 {a a' b b' c c' : List G} (h : MEq a a') (k : MEq b b') (l : MEq c c') :
    MEq (a ++ b ++ c) (a' ++ b' ++ c') := meq_app (meq_app h k) l

theorem meq_of_eq {a b : List G} (h : a = b) : MEq a b := h ▸ MEq.refl a

/-! ## The evaluation -/

/-- a letter's value: its string and its dual's -/
def lf (g : G) : List G × List G := ([g], [g.phi])

/-- the act on values: `(u c w, φ(w) φ(c) φ(u))` -/
def act3 (a c w : List G × List G) : List G × List G := (a.1 ++ c.1 ++ w.1, w.2 ++ c.2 ++ a.2)

/-- the evaluation of a word, its fold by the word's recursor (the model's reading, not the kernel's), the letters `A`,
`B`, `C` sent to `gA`, `gB`, `gC` -/
noncomputable def ev (gA gB gC : G) (u : Word) : List G × List G :=
  Word.rec (motive := fun _ => List G × List G) (lf gA) (lf gB) (lf gC) (fun _ _ _ a c w => act3 a c w) u

theorem ev_tri (gA gB gC : G) (u c w : Word) :
    ev gA gB gC (Word.tri u c w) = act3 (ev gA gB gC u) (ev gA gB gC c) (ev gA gB gC w) := rfl

/-- a frame: three words whose evaluations are the three generators -/
structure Frame (gA gB gC : G) (x y z : Word) : Prop where
  hx : ev gA gB gC x = lf .x
  hy : ev gA gB gC y = lf .y
  hz : ev gA gB gC z = lf .z

/-- the frame of the prelude's letters, `(x, y, z) = (A, C, B)` -/
theorem frame_ACB : Frame .x .z .y Word.A Word.C Word.B := ⟨rfl, rfl, rfl⟩

section
variable {gA gB gC : G} {x y z : Word}

theorem n12_fst (a b c d e : List G) : a ++ b ++ c ++ d ++ e = a ++ (b ++ c ++ d) ++ e := by
  rw [app_assoc, app_assoc, app_assoc, app_assoc, app_assoc, app_assoc]

theorem n12_snd (a b c d e : List G) : e ++ d ++ (c ++ b ++ a) = e ++ (d ++ c ++ b) ++ a := by
  rw [app_assoc, app_assoc, app_assoc, app_assoc, app_assoc]

theorem n23_fst (a b c d e : List G) : a ++ (b ++ c ++ d) ++ e = a ++ b ++ (c ++ d ++ e) := by
  rw [app_assoc, app_assoc, app_assoc, app_assoc, app_assoc]

theorem n23_snd (a b c d e : List G) : e ++ (d ++ c ++ b) ++ a = e ++ d ++ c ++ b ++ a := by
  rw [app_assoc, app_assoc, app_assoc, app_assoc, app_assoc, app_assoc]

/-- **the evaluation keeps the centre tie, at every word; both the string and
the dual's string are joined -/
theorem tie_ev (F : Frame gA gB gC x y z) {u v : Word} (h : TTie x y z u v) :
    MEq (ev gA gB gC u).1 (ev gA gB gC v).1 ∧ MEq (ev gA gB gC u).2 (ev gA gB gC v).2 :=
  h (fun u v => MEq (ev gA gB gC u).1 (ev gA gB gC v).1 ∧ MEq (ev gA gB gC u).2 (ev gA gB gC v).2)
    (fun _ => ⟨MEq.refl _, MEq.refl _⟩)
    (fun h k => ⟨MEq.trans (MEq.symm h.1) k.1, MEq.trans (MEq.symm h.2) k.2⟩)
    (fun hu hc hv => ⟨meq_app3 hu.1 hc.1 hv.1, meq_app3 hv.2 hc.2 hu.2⟩)
    (fun a b c d e => ⟨meq_of_eq (n12_fst _ _ _ _ _), meq_of_eq (n12_snd _ _ _ _ _)⟩)
    (fun a b c d e => ⟨meq_of_eq (n23_fst _ _ _ _ _), meq_of_eq (n23_snd _ _ _ _ _)⟩)
    (fun w => by
      show MEq (ev gA gB gC (Word.tri y x w)).1 (ev gA gB gC (Word.tri x z w)).1 ∧ MEq (ev gA gB gC (Word.tri y x w)).2 (ev gA gB gC (Word.tri x z w)).2
      rw [ev_tri, ev_tri, F.hx, F.hy, F.hz]
      exact ⟨MEq.step (Step.mk [] _ Wr.yx Wr.xz),
        meq_of_eq (app_assoc _ _ _) |>.trans (MEq.step (Step.mk _ [] Wr.zy Wr.xz))
          |>.trans (meq_of_eq (app_assoc _ _ _).symm)⟩)
    (fun w => by
      show MEq (ev gA gB gC (Word.tri x z w)).1 (ev gA gB gC (Word.tri z y w)).1 ∧ MEq (ev gA gB gC (Word.tri x z w)).2 (ev gA gB gC (Word.tri z y w)).2
      rw [ev_tri, ev_tri, F.hx, F.hy, F.hz]
      exact ⟨MEq.step (Step.mk [] _ Wr.xz Wr.zy),
        meq_of_eq (app_assoc _ _ _) |>.trans (MEq.step (Step.mk _ [] Wr.xz Wr.yx))
          |>.trans (meq_of_eq (app_assoc _ _ _).symm)⟩)
    (fun w => by
      show MEq (ev gA gB gC (Word.tri w y x)).1 (ev gA gB gC (Word.tri w x z)).1 ∧ MEq (ev gA gB gC (Word.tri w y x)).2 (ev gA gB gC (Word.tri w x z)).2
      rw [ev_tri, ev_tri, F.hx, F.hy, F.hz]
      exact ⟨meq_of_eq (app_assoc _ _ _) |>.trans (MEq.step (Step.mk _ [] Wr.yx Wr.xz))
          |>.trans (meq_of_eq (app_assoc _ _ _).symm),
        MEq.step (Step.mk [] _ Wr.zy Wr.xz)⟩)
    (fun w => by
      show MEq (ev gA gB gC (Word.tri w x z)).1 (ev gA gB gC (Word.tri w z y)).1 ∧ MEq (ev gA gB gC (Word.tri w x z)).2 (ev gA gB gC (Word.tri w z y)).2
      rw [ev_tri, ev_tri, F.hx, F.hy, F.hz]
      exact ⟨meq_of_eq (app_assoc _ _ _) |>.trans (MEq.step (Step.mk _ [] Wr.xz Wr.zy))
          |>.trans (meq_of_eq (app_assoc _ _ _).symm),
        MEq.step (Step.mk [] _ Wr.xz Wr.yx)⟩)

end

/-! ## The duality is `φ` -/

/-- `φ` on strings: reversed, each generator exchanged -/
def phiL : List G → List G
  | [] => []
  | g :: l => phiL l ++ [g.phi]

theorem phiL_app : ∀ (a b : List G), phiL (a ++ b) = phiL b ++ phiL a
  | [], b => (app_nil (phiL b)).symm
  | g :: a, b => by
    show phiL (a ++ b) ++ [g.phi] = phiL b ++ (phiL a ++ [g.phi])
    rw [phiL_app a b, app_assoc]

theorem phiL_phiL : ∀ (a : List G), phiL (phiL a) = a
  | [] => rfl
  | g :: a => by
    show phiL (phiL a ++ [g.phi]) = g :: a
    rw [phiL_app, phiL_phiL a]
    show g.phi.phi :: a = g :: a
    rw [G.phi_phi]

section
variable {gA gB gC : G} {x y z : Word}

/-- at every word, the frame's duality exchanges a word's string and its
dual's string -/
theorem dual_ev (F : Frame gA gB gC x y z) {u v : Word} (h : TDual x y z u v) :
    (ev gA gB gC v).1 = (ev gA gB gC u).2 ∧ (ev gA gB gC v).2 = (ev gA gB gC u).1 :=
  h (fun u v => (ev gA gB gC v).1 = (ev gA gB gC u).2 ∧ (ev gA gB gC v).2 = (ev gA gB gC u).1)
    (by rw [F.hx, F.hz]; exact ⟨rfl, rfl⟩)
    (by rw [F.hx, F.hz]; exact ⟨rfl, rfl⟩)
    (by rw [F.hy]; exact ⟨rfl, rfl⟩)
    (fun {u u' c c' w w'} hu hc hw => by
      show (act3 (ev gA gB gC w') (ev gA gB gC c') (ev gA gB gC u')).1
          = (act3 (ev gA gB gC u) (ev gA gB gC c) (ev gA gB gC w)).2 ∧
        (act3 (ev gA gB gC w') (ev gA gB gC c') (ev gA gB gC u')).2
          = (act3 (ev gA gB gC u) (ev gA gB gC c) (ev gA gB gC w)).1
      exact ⟨by show _ ++ _ ++ _ = _ ++ _ ++ _; rw [hw.1, hc.1, hu.1],
        by show _ ++ _ ++ _ = _ ++ _ ++ _; rw [hu.2, hc.2, hw.2]⟩)

/-- the dual's string of a written word is `φ` of its string -/
theorem spelled_snd (F : Frame gA gB gC x y z) {u : Word} (h : Spelled x y z u) :
    (ev gA gB gC u).2 = phiL (ev gA gB gC u).1 :=
  h (fun u => (ev gA gB gC u).2 = phiL (ev gA gB gC u).1)
    (fun l hl => hl (fun l => (ev gA gB gC l).2 = phiL (ev gA gB gC l).1)
      (by rw [F.hx]; rfl) (by rw [F.hy]; rfl) (by rw [F.hz]; rfl))
    (fun u c w hu hc hw => by
      show (ev gA gB gC w).2 ++ (ev gA gB gC c).2 ++ (ev gA gB gC u).2
        = phiL ((ev gA gB gC u).1 ++ (ev gA gB gC c).1 ++ (ev gA gB gC w).1)
      rw [phiL_app, phiL_app, hu, hw, hc, app_assoc])

/-- **the frame's duality is `φ`**: the dual of a written word evaluates to `φ` of its evaluation -/
theorem spelled_dual (F : Frame gA gB gC x y z) {u v : Word} (hu : Spelled x y z u) (h : TDual x y z u v) :
    (ev gA gB gC v).1 = phiL (ev gA gB gC u).1 :=
  (dual_ev F h).1.trans (spelled_snd F hu)

/-! ## Decoding a string to a right comb -/

/-- the load of a generator -/
def loadW (x y z : Word) : G → Word
  | .x => x
  | .y => y
  | .z => z

/-- the right comb of a string of odd length, every place read alike -/
noncomputable def dec (x y z : Word) : OStr G → Word
  | .one a => loadW x y z a
  | .two a b r => Word.tri (loadW x y z a) (loadW x y z b) (dec x y z r)

theorem ev_loadW (F : Frame gA gB gC x y z) : ∀ g : G, ev gA gB gC (loadW x y z g) = lf g
  | .x => F.hx
  | .y => F.hy
  | .z => F.hz

/-- a load evaluates to a generator, and is the load of that generator -/
theorem load_ev (F : Frame gA gB gC x y z) {l : Word} (h : Load x y z l) :
    ∃ g : G, ev gA gB gC l = lf g ∧ TTie x y z l (loadW x y z g) :=
  h (fun l => ∃ g : G, ev gA gB gC l = lf g ∧ TTie x y z l (loadW x y z g))
    ⟨.x, F.hx, trefl x⟩ ⟨.y, F.hy, trefl y⟩ ⟨.z, F.hz, trefl z⟩

/-- a right comb's evaluation is a string of odd length, and the comb is tied to the comb that string decodes to -/
theorem comb_dec (F : Frame gA gB gC x y z) {Ch : Word} (h : Comb x y z Ch) :
    ∃ s : OStr G, s.toL = (ev gA gB gC Ch).1 ∧ TTie x y z Ch (dec x y z s) :=
  h (fun Ch => ∃ s : OStr G, s.toL = (ev gA gB gC Ch).1 ∧ TTie x y z Ch (dec x y z s))
    (fun l hl => by
      cases load_ev F hl with
      | intro g hg => exact ⟨.one g, by rw [hg.1]; rfl, hg.2⟩)
    (fun a b v ha hb hv => by
      cases load_ev F ha with
      | intro ga hga => cases load_ev F hb with
        | intro gb hgb => cases hv with
          | intro s hs =>
            refine ⟨.two ga gb s, ?_, tcong hga.2 hgb.2 hs.2⟩
            show ga :: gb :: s.toL = (ev gA gB gC a).1 ++ (ev gA gB gC b).1 ++ (ev gA gB gC v).1
            rw [hga.1, hgb.1, ← hs.1]
            rfl)

/-! ## A move of the presentation, read on the decoded combs, is a `Move` -/

theorem fpair_wr {p q : G} (h : Wr p q) : FPair x y z (loadW x y z p) (loadW x y z q) := by
  cases h
  · exact fpair_yx
  · exact fpair_xz
  · exact fpair_zy

theorem bpair_wr {p q : G} (h : Wr p q) : BPair x y z (loadW x y z p) (loadW x y z q) := by
  cases h
  · exact bpair_yx
  · exact bpair_xz
  · exact bpair_zy

theorem move_carry {u v : Word} (a b : Word) (h : Move x y z u v) :
    Move x y z (Word.tri a b u) (Word.tri a b v) :=
  fun R f b1 b2 c => c a b (h R f b1 b2 c)

/-- **the reading of the presentation**: a move at two consecutive places of a string of odd length gives a string of
odd length, and a move of the decoded combs: a front pair when the first of the two places is odd, a back pair (at
the last act, or across two acts) when it is even -/
theorem step_move {p q p' q' : G} (hp : Wr p q) (hq : Wr p' q') :
    ∀ (s : OStr G) (l r : List G), s.toL = l ++ p :: q :: r →
      ∃ s' : OStr G, s'.toL = l ++ p' :: q' :: r ∧ Move x y z (dec x y z s) (dec x y z s')
  | .one _, [], _, h => by
    injection h with _ h
    cases h
  | .one _, _ :: l, _, h => by
    injection h with _ h
    cases l <;> cases h
  | .two _ _ t, [], _, h => by
    injection h with h1 h2
    injection h2 with h2 h3
    subst h1 h2
    exact ⟨.two p' q' t, by rw [← h3]; rfl, fun _ f _ _ _ => f (dec x y z t) (fpair_wr hp) (fpair_wr hq)⟩
  | .two a _ t, [_], _, h => by
    injection h with h1 h2
    injection h2 with h2 h3
    subst h1 h2
    cases t with
    | one e =>
      injection h3 with h4 h5
      subst h4 h5
      exact ⟨.two a p' (.one q'), rfl, fun _ _ b _ _ => b (loadW x y z a) (bpair_wr hp) (bpair_wr hq)⟩
    | two e f t' =>
      injection h3 with h4 h5
      subst h4 h5
      exact ⟨.two a p' (.two q' f t'), rfl,
        fun _ _ _ b _ => b (loadW x y z a) (loadW x y z f) (dec x y z t') (bpair_wr hp) (bpair_wr hq)⟩
  | .two a b t, _ :: _ :: l, r, h => by
    injection h with h1 h2
    injection h2 with h2 h3
    subst h1 h2
    cases step_move hp hq t l r h3 with
    | intro t' ht => exact ⟨.two a b t', by show a :: b :: t'.toL = _; rw [ht.1]; rfl, move_carry _ _ ht.2⟩

/-- strings joined in `M`: from a string of odd length at either end, one at the other end, and the decoded combs
joined by moves -/
theorem meq_joined_ex {a b : List G} (h : MEq a b) :
    Both (∀ s : OStr G, s.toL = a → ∃ t : OStr G, t.toL = b ∧ Joined x y z (dec x y z s) (dec x y z t))
      (∀ t : OStr G, t.toL = b → ∃ s : OStr G, s.toL = a ∧ Joined x y z (dec x y z s) (dec x y z t)) := by
  induction h with
  | refl l =>
    exact fun _ k => k (fun s hs => ⟨s, hs, fun _ r _ _ => r _⟩) (fun t ht => ⟨t, ht, fun _ r _ _ => r _⟩)
  | step s => cases s with
    | mk l r hp hq =>
      exact fun _ k => k
        (fun s hs => match step_move hp hq s l r hs with
          | ⟨t, ht⟩ => ⟨t, ht.1, joined_move ht.2⟩)
        (fun t ht => match step_move hq hp t l r ht with
          | ⟨s, hs⟩ => ⟨s, hs.1, joined_meet (joined_move hs.2) (fun _ r _ _ => r _)⟩)
  | symm _ ih =>
    exact ih _ (fun f g => fun _ k => k
      (fun s hs => match g s hs with
        | ⟨t, ht⟩ => ⟨t, ht.1, joined_meet ht.2 (fun _ r _ _ => r _)⟩)
      (fun t ht => match f t ht with
        | ⟨s, hs⟩ => ⟨s, hs.1, joined_meet hs.2 (fun _ r _ _ => r _)⟩))
  | trans _ _ ih1 ih2 =>
    exact ih1 _ (fun f1 g1 => ih2 _ (fun f2 g2 => fun _ k => k
      (fun s hs => match f1 s hs with
        | ⟨m, hm⟩ => match f2 m hm.1 with
          | ⟨t, ht⟩ => ⟨t, ht.1, joined_meet (joined_meet hm.2 (fun _ r _ _ => r _)) ht.2⟩)
      (fun t ht => match g2 t ht with
        | ⟨m, hm⟩ => match g1 m hm.1 with
          | ⟨s, hs⟩ => ⟨s, hs.1, joined_meet (joined_meet hs.2 (fun _ r _ _ => r _)) hm.2⟩)))

/-- strings of odd length joined in `M` decode to combs joined by moves -/
theorem meq_joined {s t : OStr G} (h : MEq s.toL t.toL) : Joined x y z (dec x y z s) (dec x y z t) :=
  meq_joined_ex h _ (fun f _ => match f s rfl with
    | ⟨_, ht⟩ => OStr.toL_inj ht.1 ▸ ht.2)

/-! ## The free model of the centre tie -/

/-- **The free model, the tying half**: two written words whose evaluations are equal in `M` are tied -/
theorem ev_tie (F : Frame gA gB gC x y z) {u v : Word} (hu : Spelled x y z u) (hv : Spelled x y z v)
    (h : MEq (ev gA gB gC u).1 (ev gA gB gC v).1) : TTie x y z u v :=
  comb_of_spelled hu (TTie x y z u v) (fun _ hC tu =>
    comb_of_spelled hv (TTie x y z u v) (fun _ hD tv =>
      match comb_dec F hC, comb_dec F hD with
      | ⟨s, hs⟩, ⟨t, ht⟩ =>
        tied_of_joined (ttrans tu hs.2) (ttrans tv ht.2)
          (meq_joined (by
            rw [hs.1, ht.1]
            exact MEq.trans (MEq.symm (tie_ev F tu).1) (MEq.trans h (tie_ev F tv).1)))))

/-- **The free model of the centre tie**: two written words are tied exactly when their evaluations are equal in `M` -/
theorem free (F : Frame gA gB gC x y z) {u v : Word} (hu : Spelled x y z u) (hv : Spelled x y z v) :
    TTie x y z u v ↔ MEq (ev gA gB gC u).1 (ev gA gB gC v).1 :=
  ⟨fun h => (tie_ev F h).1, ev_tie F hu hv⟩

/-- strings of odd length: one generator, then pairs -/
inductive OddL : List G → Prop where
  | one (a : G) : OddL [a]
  | two (a b : G) {r : List G} : OddL r → OddL (a :: b :: r)

theorem spelled_loadW (g : G) : Spelled x y z (loadW x y z g) := by
  cases g
  · exact fun _ hl _ => hl x load_x
  · exact fun _ hl _ => hl y load_y
  · exact fun _ hl _ => hl z load_z

/-- **every product of odd length is the evaluation of a written word**: the decoded comb -/
theorem ev_dec (F : Frame gA gB gC x y z) :
    ∀ (s : OStr G), Spelled x y z (dec x y z s) ∧ (ev gA gB gC (dec x y z s)).1 = s.toL
  | .one a => ⟨spelled_loadW a, by show (ev gA gB gC (loadW x y z a)).1 = [a]; rw [ev_loadW F]; rfl⟩
  | .two a b r => by
    have ih := ev_dec F r
    refine ⟨fun Q hl ht => ht _ _ _ (spelled_loadW a Q hl ht) (spelled_loadW b Q hl ht) (ih.1 Q hl ht), ?_⟩
    show (ev gA gB gC (loadW x y z a)).1 ++ (ev gA gB gC (loadW x y z b)).1 ++ (ev gA gB gC (dec x y z r)).1
      = a :: b :: r.toL
    rw [ev_loadW F, ev_loadW F, ih.2]
    rfl

/-- a list of odd length is the list of a string of odd length -/
theorem ostr_of_oddL {s : List G} (h : OddL s) : ∃ t : OStr G, t.toL = s := by
  induction h with
  | one a => exact ⟨.one a, rfl⟩
  | two a b _ ih => cases ih with
    | intro t ht => exact ⟨.two a b t, by rw [← ht]; rfl⟩

end

#print axioms G.phi_phi
#print axioms app_assoc
#print axioms app_nil
#print axioms step_left
#print axioms step_right
#print axioms meq_left
#print axioms meq_right
#print axioms meq_app
#print axioms meq_app3
#print axioms meq_of_eq
#print axioms ev_tri
#print axioms frame_ACB
#print axioms n12_fst
#print axioms n12_snd
#print axioms n23_fst
#print axioms n23_snd
#print axioms tie_ev
#print axioms phiL_app
#print axioms phiL_phiL
#print axioms dual_ev
#print axioms spelled_snd
#print axioms spelled_dual
#print axioms ev_loadW
#print axioms load_ev
#print axioms comb_dec
#print axioms fpair_wr
#print axioms bpair_wr
#print axioms move_carry
#print axioms step_move
#print axioms meq_joined_ex
#print axioms meq_joined
#print axioms ev_tie
#print axioms free
#print axioms spelled_loadW
#print axioms ev_dec
#print axioms ostr_of_oddL

end Tristar3.Bridge
