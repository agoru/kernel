module

public import Starred3

/-!
# Bridge: the free model of a tie with one centre whose return maps are involutions (Lemma `lem:strings`)

**A bridge**, as `Free3`: Lean's core library and inductive types, facts of the model, no axiom.

**The tie.** `OT π π'` is the tie with one centre in the starred writing (`OTieS` of `Starred3`, the middle place
read through the duality) whose front return map is `π` and back return map is `π'`, at a frame: the front ties the
pairs `[s π(s) w]`, the back the pairs `[w π'(m) m]`. When `π` and `π'` are involutions there are 16 such ties.

**The model.** A string of the free model carries the parity of each place as a colour: a generator at an odd place
is `o g`, at an even place `e g`. The moves replace a front pair `o a, e π(a)` by another, `o a', e π(a')`, and a back
pair `e a, o ρ(a)` by another, at any two consecutive places (`KStep`); `KEq` is the least equivalence holding them.
The evaluation sends a word to two coloured strings: its string, read from an odd place, and its string read
backwards from an even place: a letter to `([o g], [e g])`, the act to `(u c' w, w' c u')`.

**What is proved.**
- `tie_evK`: when `π` and `π'` are involutions, tied words have evaluations joined by moves, at every word; this is
  where reading backwards adds nothing: a front pair read backwards, `o π(a), e a`, is the front pair at `π(a)`.
- `keq_tie` and `ev_tieK` (the tying half): written words whose strings are joined by moves are tied. Every written
  word is tied by the lift and the centre rule to a right comb (`ocomb_of_spelledS`), a comb to the comb its string
  decodes to (`combK_dec`), and a move of an alternating string is a tie of the decoded combs (`fstep_tie`,
  `bstep_tie`).
- `freeK`: **Lemma `lem:strings` at the 16 ties**: written words are tied exactly when their strings are joined by
  the moves of the front and the back pairs at the places of their colours.
- `spelledK_snd`: the second string of a written word is its first read backwards with the colours exchanged.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Coloured strings -/

set_option genInjectivity false in
/-- a generator at an odd place (`o`) or at an even place (`e`) of a string -/
inductive K : Type where
  | o : G → K
  | e : G → K

/-- the colour exchanged -/
def K.fl : K → K
  | .o a => .e a
  | .e a => .o a

theorem lapp_assoc : ∀ (a b c : List K), a ++ b ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | g :: a, b, c => congrArg (g :: ·) (lapp_assoc a b c)

theorem lapp_nil : ∀ (a : List K), a ++ [] = a
  | [] => rfl
  | g :: a => congrArg (g :: ·) (lapp_nil a)

/-- a string read backwards, its colours exchanged -/
def rf : List K → List K
  | [] => []
  | k :: l => rf l ++ [k.fl]

theorem rf_app : ∀ (a b : List K), rf (a ++ b) = rf b ++ rf a
  | [], b => (lapp_nil (rf b)).symm
  | g :: a, b => by
    show rf (a ++ b) ++ [g.fl] = rf b ++ (rf a ++ [g.fl])
    rw [rf_app a b, lapp_assoc]

theorem fl_fl : ∀ (k : K), k.fl.fl = k
  | .o _ => rfl
  | .e _ => rfl

theorem rf_rf : ∀ (a : List K), rf (rf a) = a
  | [] => rfl
  | g :: a => by
    show rf (rf a ++ [g.fl]) = g :: a
    rw [rf_app, rf_rf a]
    show g.fl.fl :: a = g :: a
    rw [fl_fl]

/-- one move: a front pair `o a, e π(a)` replaced by another, or a back pair `e a, o ρ(a)` -/
inductive KStep (π ρ : G → G) : List K → List K → Prop where
  | f (l r : List K) (a a' : G) : KStep π ρ (l ++ .o a :: .e (π a) :: r) (l ++ .o a' :: .e (π a') :: r)
  | b (l r : List K) (a a' : G) : KStep π ρ (l ++ .e a :: .o (ρ a) :: r) (l ++ .e a' :: .o (ρ a') :: r)

/-- equality in the model: the least equivalence holding the moves -/
inductive KEq (π ρ : G → G) : List K → List K → Prop where
  | refl (l : List K) : KEq π ρ l l
  | step {a b : List K} : KStep π ρ a b → KEq π ρ a b
  | symm {a b : List K} : KEq π ρ a b → KEq π ρ b a
  | trans {a b c : List K} : KEq π ρ a b → KEq π ρ b c → KEq π ρ a c

section
variable {π ρ : G → G}

theorem kstep_symm {a b : List K} (h : KStep π ρ a b) : KStep π ρ b a := by
  cases h with
  | f l r a a' => exact KStep.f l r a' a
  | b l r a a' => exact KStep.b l r a' a

theorem kstep_left (m : List K) {a b : List K} (h : KStep π ρ a b) : KStep π ρ (m ++ a) (m ++ b) := by
  cases h with
  | f l r a a' => rw [← lapp_assoc, ← lapp_assoc]; exact KStep.f (m ++ l) r a a'
  | b l r a a' => rw [← lapp_assoc, ← lapp_assoc]; exact KStep.b (m ++ l) r a a'

theorem kstep_right (m : List K) {a b : List K} (h : KStep π ρ a b) : KStep π ρ (a ++ m) (b ++ m) := by
  cases h with
  | f l r a a' => rw [lapp_assoc, lapp_assoc]; exact KStep.f l (r ++ m) a a'
  | b l r a a' => rw [lapp_assoc, lapp_assoc]; exact KStep.b l (r ++ m) a a'

theorem keq_left (m : List K) {a b : List K} (h : KEq π ρ a b) : KEq π ρ (m ++ a) (m ++ b) := by
  induction h with
  | refl l => exact KEq.refl _
  | step s => exact KEq.step (kstep_left m s)
  | symm _ ih => exact KEq.symm ih
  | trans _ _ ih1 ih2 => exact KEq.trans ih1 ih2

theorem keq_right (m : List K) {a b : List K} (h : KEq π ρ a b) : KEq π ρ (a ++ m) (b ++ m) := by
  induction h with
  | refl l => exact KEq.refl _
  | step s => exact KEq.step (kstep_right m s)
  | symm _ ih => exact KEq.symm ih
  | trans _ _ ih1 ih2 => exact KEq.trans ih1 ih2

theorem keq_app3 {a a' b b' c c' : List K} (h : KEq π ρ a a') (k : KEq π ρ b b') (l : KEq π ρ c c') :
    KEq π ρ (a ++ b ++ c) (a' ++ b' ++ c') :=
  KEq.trans (keq_right c (KEq.trans (keq_right b h) (keq_left a' k))) (keq_left (a' ++ b') l)

theorem keq_of_eq {a b : List K} (h : a = b) : KEq π ρ a b := h ▸ KEq.refl a

end

/-! ## The evaluation -/

/-- a letter's value: its string from an odd place, and from an even place -/
def lk (g : G) : List K × List K := ([.o g], [.e g])

/-- the act on values -/
def actK (a c w : List K × List K) : List K × List K := (a.1 ++ c.2 ++ w.1, w.2 ++ c.1 ++ a.2)

/-- the evaluation of a word, read off its own Church form -/
def evK (gA gB gC : G) (u : Word) : List K × List K := u (List K × List K) (lk gA) (lk gB) (lk gC) actK

theorem evK_tri (gA gB gC : G) (u c w : Word) :
    evK gA gB gC (Word.tri u c w) = actK (evK gA gB gC u) (evK gA gB gC c) (evK gA gB gC w) := rfl

/-- a frame: three words whose evaluations are the three generators -/
structure FrameK (gA gB gC : G) (x y z : Word) : Prop where
  hx : evK gA gB gC x = lk .x
  hy : evK gA gB gC y = lk .y
  hz : evK gA gB gC z = lk .z

/-- the frame of the prelude's letters, `(x, y, z) = (A, C, B)` -/
theorem frameK_ACB : FrameK .x .z .y Word.A Word.C Word.B := ⟨rfl, rfl, rfl⟩

/-- the tie with one centre whose front return map is `π` and back return map `π'`, at the frame `(x, y, z)` -/
abbrev OT (π π' : G → G) (x y z : Word) : Word → Word → Prop :=
  OTieS x y z (legW x y z (π .x)) (legW x y z (π .y)) (legW x y z (π .z))
    (legW x y z (π' .x)) (legW x y z (π' .y)) (legW x y z (π' .z))

section
variable {gA gB gC : G} {x y z : Word} {π π' : G → G}

theorem klift_fst (a b c d e : List K) : a ++ b ++ c ++ d ++ e = a ++ b ++ (c ++ d ++ e) := by
  repeat rw [lapp_assoc]

theorem kcentre_fst (c d e f g : List K) : c ++ (d ++ e ++ f) ++ g = c ++ d ++ (e ++ f ++ g) := by
  repeat rw [lapp_assoc]

theorem kcentre_snd (c d e f g : List K) : c ++ (d ++ e ++ f) ++ g = c ++ d ++ e ++ f ++ g := by
  repeat rw [lapp_assoc]

theorem evK_legW (F : FrameK gA gB gC x y z) : ∀ g : G, evK gA gB gC (legW x y z g) = lk g
  | .x => F.hx
  | .y => F.hy
  | .z => F.hz

/-- the two strings joined, as one relation -/
def KJ (π ρ : G → G) (gA gB gC : G) (u v : Word) : Prop :=
  KEq π ρ (evK gA gB gC u).1 (evK gA gB gC v).1 ∧ KEq π ρ (evK gA gB gC u).2 (evK gA gB gC v).2

/-- a front pair for a front pair, at every word -/
theorem front_kj (F : FrameK gA gB gC x y z) (hπ : ∀ a, π (π a) = a) (w : Word) (a a' : G) :
    KJ π π' gA gB gC (Word.tri (legW x y z a) (legW x y z (π a)) w)
      (Word.tri (legW x y z a') (legW x y z (π a')) w) := by
  show KEq π π' ((evK gA gB gC (legW x y z a)).1 ++ (evK gA gB gC (legW x y z (π a))).2 ++ (evK gA gB gC w).1)
      ((evK gA gB gC (legW x y z a')).1 ++ (evK gA gB gC (legW x y z (π a'))).2 ++ (evK gA gB gC w).1) ∧
    KEq π π' ((evK gA gB gC w).2 ++ (evK gA gB gC (legW x y z (π a))).1 ++ (evK gA gB gC (legW x y z a)).2)
      ((evK gA gB gC w).2 ++ (evK gA gB gC (legW x y z (π a'))).1 ++ (evK gA gB gC (legW x y z a')).2)
  rw [evK_legW F a, evK_legW F (π a), evK_legW F a', evK_legW F (π a')]
  refine ⟨KEq.step (KStep.f [] _ a a'), ?_⟩
  show KEq π π' ((evK gA gB gC w).2 ++ [.o (π a)] ++ [.e a]) ((evK gA gB gC w).2 ++ [.o (π a')] ++ [.e a'])
  rw [lapp_assoc, lapp_assoc]
  have s := KStep.f (π := π) (ρ := π') (evK gA gB gC w).2 [] (π a) (π a')
  rw [hπ a, hπ a'] at s
  exact KEq.step s

/-- a back pair for a back pair, at every word -/
theorem back_kj (F : FrameK gA gB gC x y z) (hπ' : ∀ a, π' (π' a) = a) (w : Word) (m m' : G) :
    KJ π π' gA gB gC (Word.tri w (legW x y z (π' m)) (legW x y z m))
      (Word.tri w (legW x y z (π' m')) (legW x y z m')) := by
  show KEq π π' ((evK gA gB gC w).1 ++ (evK gA gB gC (legW x y z (π' m))).2 ++ (evK gA gB gC (legW x y z m)).1)
      ((evK gA gB gC w).1 ++ (evK gA gB gC (legW x y z (π' m'))).2 ++ (evK gA gB gC (legW x y z m')).1) ∧
    KEq π π' ((evK gA gB gC (legW x y z m)).2 ++ (evK gA gB gC (legW x y z (π' m))).1 ++ (evK gA gB gC w).2)
      ((evK gA gB gC (legW x y z m')).2 ++ (evK gA gB gC (legW x y z (π' m'))).1 ++ (evK gA gB gC w).2)
  rw [evK_legW F m, evK_legW F (π' m), evK_legW F m', evK_legW F (π' m')]
  refine ⟨?_, KEq.step (KStep.b [] _ m m')⟩
  show KEq π π' ((evK gA gB gC w).1 ++ [.e (π' m)] ++ [.o m]) ((evK gA gB gC w).1 ++ [.e (π' m')] ++ [.o m'])
  rw [lapp_assoc, lapp_assoc]
  have s := KStep.b (π := π) (ρ := π') (evK gA gB gC w).1 [] (π' m) (π' m')
  rw [hπ' m, hπ' m'] at s
  exact KEq.step s

/-- **the evaluation keeps the tie**, at every word, when the two return maps are involutions -/
theorem tie_evK (F : FrameK gA gB gC x y z) (hπ : ∀ a, π (π a) = a) (hπ' : ∀ a, π' (π' a) = a) {u v : Word}
    (h : OT π π' x y z u v) : KJ π π' gA gB gC u v :=
  h (KJ π π' gA gB gC)
    (fun _ => ⟨KEq.refl _, KEq.refl _⟩)
    (fun h k => ⟨KEq.trans (KEq.symm h.1) k.1, KEq.trans (KEq.symm h.2) k.2⟩)
    (fun hu hc hv => ⟨keq_app3 hu.1 hc.2 hv.1, keq_app3 hv.2 hc.1 hu.2⟩)
    (fun _ _ _ _ _ => ⟨keq_of_eq (klift_fst _ _ _ _ _), keq_of_eq (klift_fst _ _ _ _ _).symm⟩)
    (fun _ _ _ _ _ => ⟨keq_of_eq (kcentre_fst _ _ _ _ _), keq_of_eq (kcentre_snd _ _ _ _ _)⟩)
    (fun w => front_kj F hπ w .x .y) (fun w => front_kj F hπ w .y .z)
    (fun w => back_kj F hπ' w .x .y) (fun w => back_kj F hπ' w .y .z)

end

/-! ## The tying half -/

/-- an alternating string of odd length, from an odd place: one generator, then pairs -/
inductive AltK : List K → Prop where
  | one (a : G) : AltK [.o a]
  | two (a b : G) {r : List K} : AltK r → AltK (.o a :: .e b :: r)

/-- the right comb of an alternating string -/
noncomputable def decK (x y z : Word) : List K → Word
  | [] => x
  | [.o a] => legW x y z a
  | .o _ :: .o _ :: _ => x
  | .o a :: .e b :: r => Word.tri (legW x y z a) (legW x y z b) (decK x y z r)
  | .e _ :: _ => x

section
variable {x y z : Word} {π π' : G → G}

/-- each front pair before any word is tied to the pair of `x` -/
theorem ofront_x (W : Word) : ∀ (a : G),
    OT π π' x y z (Word.tri (legW x y z a) (legW x y z (π a)) W) (Word.tri x (legW x y z (π .x)) W)
  | .x => oreflS _
  | .y => obackS (of1S W)
  | .z => obackS (otransS (of1S W) (of2S W))

theorem ofront (W : Word) (a a' : G) :
    OT π π' x y z (Word.tri (legW x y z a) (legW x y z (π a)) W) (Word.tri (legW x y z a') (legW x y z (π a')) W) :=
  otransS (ofront_x W a) (obackS (ofront_x W a'))

/-- each back pair after any word is tied to the pair of `x` -/
theorem oback_x (W : Word) : ∀ (m : G),
    OT π π' x y z (Word.tri W (legW x y z (π' m)) (legW x y z m)) (Word.tri W (legW x y z (π' .x)) x)
  | .x => oreflS _
  | .y => obackS (ob1S W)
  | .z => obackS (otransS (ob1S W) (ob2S W))

/-- a back pair `a, π'(a)` for another, when `π'` is an involution -/
theorem oback_pair (hπ' : ∀ a, π' (π' a) = a) (W : Word) (a a' : G) :
    OT π π' x y z (Word.tri W (legW x y z a) (legW x y z (π' a))) (Word.tri W (legW x y z a') (legW x y z (π' a'))) := by
  have k := otransS (oback_x (π := π) (π' := π') (x := x) (y := y) (z := z) W (π' a))
    (obackS (oback_x (π := π) W (π' a')))
  rw [hπ' a, hπ' a'] at k
  exact k

/-- a front move of an alternating string is a tie of the decoded combs -/
theorem fstep_tie : ∀ (l r : List K) (a a' : G), AltK (l ++ .o a :: .e (π a) :: r) →
    OT π π' x y z (decK x y z (l ++ .o a :: .e (π a) :: r)) (decK x y z (l ++ .o a' :: .e (π a') :: r))
  | [], _, a, a', _ => ofront _ a a'
  | [_], r, a, _, h => by
    have h : AltK (_ :: .o a :: .e (π a) :: r) := h
    cases h
  | _ :: _ :: l, r, a, a', h => by
    have h : AltK (_ :: _ :: (l ++ .o a :: .e (π a) :: r)) := h
    cases h with
    | two s t hr => exact opushS _ _ (fstep_tie l r a a' hr)

/-- a back move of an alternating string is a tie of the decoded combs, when `π'` is an involution -/
theorem bstep_tie (hπ' : ∀ a, π' (π' a) = a) : ∀ (l r : List K) (a a' : G), AltK (l ++ .e a :: .o (π' a) :: r) →
    OT π π' x y z (decK x y z (l ++ .e a :: .o (π' a) :: r)) (decK x y z (l ++ .e a' :: .o (π' a') :: r))
  | [], r, a, _, h => by
    have h : AltK (.e a :: .o (π' a) :: r) := h
    cases h
  | [_], [], a, a', h => by
    have h : AltK [_, .e a, .o (π' a)] := h
    cases h with
    | two s _ _ => exact oback_pair hπ' (legW x y z s) a a'
  | [_], .e t :: r, a, a', h => by
    have h : AltK (_ :: .e a :: .o (π' a) :: .e t :: r) := h
    cases h with
    | two s _ _ =>
      exact otransS (obackS (oliftS _ _ _ _ _))
        (otransS (ocongS (oback_pair hπ' (legW x y z s) a a') (oreflS _) (oreflS _)) (oliftS _ _ _ _ _))
  | [_], .o t :: r, a, _, h => by
    have h : AltK (_ :: .e a :: .o (π' a) :: .o t :: r) := h
    cases h with
    | two _ _ hr => cases hr
  | _ :: _ :: l, r, a, a', h => by
    have h : AltK (_ :: _ :: (l ++ .e a :: .o (π' a) :: r)) := h
    cases h with
    | two s t hr => exact opushS _ _ (bstep_tie hπ' l r a a' hr)

end

/-- a move keeps a string alternating -/
theorem fstep_alt {π : G → G} : ∀ (l r : List K) (a a' : G), AltK (l ++ .o a :: .e (π a) :: r) →
    AltK (l ++ .o a' :: .e (π a') :: r)
  | [], _, _, a', h => by
    cases h with
    | two _ _ hr => exact AltK.two a' _ hr
  | [_], r, a, _, h => by
    have h : AltK (_ :: .o a :: .e (π a) :: r) := h
    cases h
  | _ :: _ :: l, r, a, a', h => by
    have h : AltK (_ :: _ :: (l ++ .o a :: .e (π a) :: r)) := h
    cases h with
    | two s t hr => exact AltK.two s t (fstep_alt l r a a' hr)

theorem bstep_alt {ρ : G → G} : ∀ (l r : List K) (a a' : G), AltK (l ++ .e a :: .o (ρ a) :: r) →
    AltK (l ++ .e a' :: .o (ρ a') :: r)
  | [], r, a, _, h => by
    have h : AltK (.e a :: .o (ρ a) :: r) := h
    cases h
  | [_], [], a, a', h => by
    have h : AltK [_, .e a, .o (ρ a)] := h
    cases h with
    | two s _ _ => exact AltK.two s a' (AltK.one _)
  | [_], .e t :: r, a, a', h => by
    have h : AltK (_ :: .e a :: .o (ρ a) :: .e t :: r) := h
    cases h with
    | two s _ hr => cases hr with
      | two _ _ hr' => exact AltK.two s a' (AltK.two _ t hr')
  | [_], .o t :: r, a, _, h => by
    have h : AltK (_ :: .e a :: .o (ρ a) :: .o t :: r) := h
    cases h with
    | two _ _ hr => cases hr
  | _ :: _ :: l, r, a, a', h => by
    have h : AltK (_ :: _ :: (l ++ .e a :: .o (ρ a) :: r)) := h
    cases h with
    | two s t hr => exact AltK.two s t (bstep_alt l r a a' hr)

theorem kstep_alt {π ρ : G → G} {a b : List K} (h : KStep π ρ a b) (k : AltK a) : AltK b := by
  cases h with
  | f l r a a' => exact fstep_alt l r a a' k
  | b l r a a' => exact bstep_alt l r a a' k

section
variable {x y z : Word} {π π' : G → G}

theorem kstep_tie (hπ' : ∀ a, π' (π' a) = a) {a b : List K} (h : KStep π π' a b) (k : AltK a) :
    OT π π' x y z (decK x y z a) (decK x y z b) := by
  cases h with
  | f l r a a' => exact fstep_tie l r a a' k
  | b l r a a' => exact bstep_tie hπ' l r a a' k

/-- strings joined by moves: alternating together, and, alternating, decoded to tied combs -/
theorem keq_tie (hπ' : ∀ a, π' (π' a) = a) {a b : List K} (h : KEq π π' a b) :
    (AltK a → AltK b) ∧ (AltK b → AltK a) ∧ (AltK a → OT π π' x y z (decK x y z a) (decK x y z b)) := by
  induction h with
  | refl l => exact ⟨fun k => k, fun k => k, fun _ => oreflS _⟩
  | step s => exact ⟨kstep_alt s, kstep_alt (kstep_symm s), kstep_tie hπ' s⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, fun k => obackS (ih.2.2 (ih.2.1 k))⟩
  | trans _ _ ih1 ih2 =>
    exact ⟨fun k => ih2.1 (ih1.1 k), fun k => ih1.2.1 (ih2.2.1 k),
      fun k => otransS (ih1.2.2 k) (ih2.2.2 (ih1.1 k))⟩

variable {gA gB gC : G}

/-- a leg evaluates to a generator, and is tied to the leg of that generator -/
theorem legK_ev (F : FrameK gA gB gC x y z) {l : Word} (h : Leg x y z l) :
    ∃ g : G, evK gA gB gC l = lk g ∧ OT π π' x y z l (legW x y z g) :=
  h (fun l => ∃ g : G, evK gA gB gC l = lk g ∧ OT π π' x y z l (legW x y z g))
    ⟨.x, F.hx, oreflS x⟩ ⟨.y, F.hy, oreflS y⟩ ⟨.z, F.hz, oreflS z⟩

/-- a right comb is tied to the comb its string decodes to, and its string alternates -/
theorem combK_dec (F : FrameK gA gB gC x y z) {C : Word} (h : Comb x y z C) :
    OT π π' x y z C (decK x y z (evK gA gB gC C).1) ∧ AltK (evK gA gB gC C).1 :=
  h (fun C => OT π π' x y z C (decK x y z (evK gA gB gC C).1) ∧ AltK (evK gA gB gC C).1)
    (fun l hl => by
      cases legK_ev (π := π) (π' := π') F hl with
      | intro g hg => rw [hg.1]; exact ⟨hg.2, AltK.one g⟩)
    (fun a b v ha hb hv => by
      cases legK_ev (π := π) (π' := π') F ha with
      | intro ga hga => cases legK_ev (π := π) (π' := π') F hb with
        | intro gb hgb =>
          show OT π π' x y z (Word.tri a b v)
              (decK x y z ((evK gA gB gC a).1 ++ (evK gA gB gC b).2 ++ (evK gA gB gC v).1)) ∧
            AltK ((evK gA gB gC a).1 ++ (evK gA gB gC b).2 ++ (evK gA gB gC v).1)
          rw [hga.1, hgb.1]
          exact ⟨ocongS hga.2 hgb.2 hv.1, AltK.two ga gb hv.2⟩)

/-- **the tying half**: two written words whose strings are joined by moves are tied -/
theorem ev_tieK (F : FrameK gA gB gC x y z) (hπ : ∀ a, π (π a) = a) (hπ' : ∀ a, π' (π' a) = a) {u v : Word}
    (hu : Spelled x y z u) (hv : Spelled x y z v) (h : KEq π π' (evK gA gB gC u).1 (evK gA gB gC v).1) :
    OT π π' x y z u v :=
  ocomb_of_spelledS hu (OT π π' x y z u v) (fun C hC tu =>
    ocomb_of_spelledS hv (OT π π' x y z u v) (fun D hD tv =>
      have cC := combK_dec (π := π) (π' := π') F hC
      have cD := combK_dec (π := π) (π' := π') F hD
      have k : KEq π π' (evK gA gB gC C).1 (evK gA gB gC D).1 :=
        KEq.trans (KEq.symm (tie_evK F hπ hπ' tu).1) (KEq.trans h (tie_evK F hπ hπ' tv).1)
      otransS tu (otransS cC.1 (otransS ((keq_tie hπ' k).2.2 cC.2) (obackS (otransS tv cD.1))))))

/-- **Lemma `lem:strings` at the 16 ties**: two written words are tied exactly when their strings are joined by the
moves of the front and back pairs -/
theorem freeK (F : FrameK gA gB gC x y z) (hπ : ∀ a, π (π a) = a) (hπ' : ∀ a, π' (π' a) = a) {u v : Word}
    (hu : Spelled x y z u) (hv : Spelled x y z v) :
    OT π π' x y z u v ↔ KEq π π' (evK gA gB gC u).1 (evK gA gB gC v).1 :=
  ⟨fun h => (tie_evK F hπ hπ' h).1, ev_tieK F hπ hπ' hu hv⟩

/-- the second string of a written word is its first read backwards with the colours exchanged -/
theorem spelledK_snd (F : FrameK gA gB gC x y z) {u : Word} (h : Spelled x y z u) :
    (evK gA gB gC u).2 = rf (evK gA gB gC u).1 :=
  h (fun u => (evK gA gB gC u).2 = rf (evK gA gB gC u).1)
    (fun l hl => hl (fun l => (evK gA gB gC l).2 = rf (evK gA gB gC l).1)
      (by rw [F.hx]; rfl) (by rw [F.hy]; rfl) (by rw [F.hz]; rfl))
    (fun u c w hu hc hw => by
      show (evK gA gB gC w).2 ++ (evK gA gB gC c).1 ++ (evK gA gB gC u).2
        = rf ((evK gA gB gC u).1 ++ (evK gA gB gC c).2 ++ (evK gA gB gC w).1)
      rw [rf_app, rf_app, hu, hw, hc, rf_rf, lapp_assoc])

end

#print axioms lapp_assoc
#print axioms lapp_nil
#print axioms rf_app
#print axioms fl_fl
#print axioms rf_rf
#print axioms kstep_symm
#print axioms kstep_left
#print axioms kstep_right
#print axioms keq_left
#print axioms keq_right
#print axioms keq_app3
#print axioms keq_of_eq
#print axioms evK_tri
#print axioms frameK_ACB
#print axioms klift_fst
#print axioms kcentre_fst
#print axioms kcentre_snd
#print axioms evK_legW
#print axioms front_kj
#print axioms back_kj
#print axioms tie_evK
#print axioms ofront_x
#print axioms ofront
#print axioms oback_x
#print axioms oback_pair
#print axioms fstep_tie
#print axioms bstep_tie
#print axioms fstep_alt
#print axioms bstep_alt
#print axioms kstep_alt
#print axioms kstep_tie
#print axioms keq_tie
#print axioms legK_ev
#print axioms combK_dec
#print axioms ev_tieK
#print axioms freeK
#print axioms spelledK_snd

end Tristar3.Bridge
