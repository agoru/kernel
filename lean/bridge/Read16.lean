module

public import Strings16

/-!
# Bridge: the 16 ties with one centre whose return maps are involutions read back, at every count, in the starred writing

**A bridge**, as `Free3`: Lean's core library and inductive types, facts of the model, no axiom.

**The model** is `Strings16`'s: coloured strings up to the moves of the front pairs `o a, e π(a)` and of the back pairs
`e a, o ρ(a)`. Write `δ` for the class of the front pairs and `δ'` for that of the back pairs. A generator at an odd
place passes a back step, turned by `σ = ρ ∘ π`: `o a δ' = δ o σ(a)`; a generator at an even place passes a front
step, turned by `π ∘ ρ`: `e b δ = δ' e π(ρ(b))`. These are the two moves at three consecutive places.

**The normal strings.** A string of symbols, each a front step `d`, a back step `d'`, or a coloured generator, in which
no generator passes the step after it and no two consecutive generators are a pair (`KNrm`, `okK`). The insertion of
a generator (`kins`) passes the steps of the colour it can pass, turning, and at a generator closes a pair or stops;
`knf` inserts the generators of a string one after another, from the last. Nothing here needs the return maps to be
involutions, nor the string to alternate.

**What is proved** (all at any two maps `π`, `ρ` of the generators):
- `kins_front`, `kins_back`: a front pair, inserted second place first, puts one more front step in front of every
  normal string, and a back pair one more back step;
- `knf_keq`, `knf_toK`, `keq_toK_knf`, so `keq_iff_knf`: two strings are joined by moves exactly when they have one
  normal string;
- `kins_inj`: two insertions of one generator into normal strings that give one result were into one string;
- `keq_cancel_left`: the model cancels on the left; with `π` and `ρ` involutions, `keq_rf` and `keq_cancel_right`: the
  model is carried to itself by reading backwards with the colours exchanged, and cancels on the right.
- **The reading back**: when the two return maps are involutions, the tie with one centre
  reads back in the first, the middle and the last place of the act, at written words of every count
  (`read16_first`, `read16_mid`, `read16_last`).
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Equality of generators, read by its table -/

/-- the table of equality of generators -/
def G.eqb : G → G → Bool
  | .x, .x => true
  | .x, .y => false
  | .x, .z => false
  | .y, .x => false
  | .y, .y => true
  | .y, .z => false
  | .z, .x => false
  | .z, .y => false
  | .z, .z => true

theorem eqb_refl : ∀ (a : G), G.eqb a a = true
  | .x => rfl
  | .y => rfl
  | .z => rfl

theorem eqb_eq : ∀ {a b : G}, G.eqb a b = true → a = b
  | .x, .x, _ => rfl
  | .y, .y, _ => rfl
  | .z, .z, _ => rfl

/-- the Boolean negation, by its table -/
def bnot : Bool → Bool
  | true => false
  | false => true

/-! ## Symbols, the insertion, normal strings -/

set_option genInjectivity false in
/-- a symbol: a front step, a back step, or a coloured generator -/
inductive KS : Type where
  | d : KS
  | d' : KS
  | g : K → KS

section
variable (π ρ : G → G)

/-- a generator at an odd place before one at an even place: the front step, or both -/
def kinsF : Bool → G → G → List KS → List KS
  | true, _, _, s => .d :: s
  | false, a, c, s => .g (.o a) :: .g (.e c) :: s

/-- a generator at an even place before one at an odd place: the back step, or both -/
def kinsB : Bool → G → G → List KS → List KS
  | true, _, _, s => .d' :: s
  | false, b, c, s => .g (.e b) :: .g (.o c) :: s

/-- the insertion of a coloured generator into a string of symbols -/
def kins : K → List KS → List KS
  | .o a, [] => [.g (.o a)]
  | .o a, .d :: s => .g (.o a) :: .d :: s
  | .o a, .d' :: s => .d :: kins (.o (ρ (π a))) s
  | .o a, .g (.o c) :: s => .g (.o a) :: .g (.o c) :: s
  | .o a, .g (.e c) :: s => kinsF (G.eqb c (π a)) a c s
  | .e b, [] => [.g (.e b)]
  | .e b, .d :: s => .d' :: kins (.e (π (ρ b))) s
  | .e b, .d' :: s => .g (.e b) :: .d' :: s
  | .e b, .g (.e c) :: s => .g (.e b) :: .g (.e c) :: s
  | .e b, .g (.o c) :: s => kinsB (G.eqb c (ρ b)) b c s

/-- the normal string of a string: its generators inserted one after another, from the last -/
def knf : List K → List KS
  | [] => []
  | k :: l => kins π ρ k (knf l)

/-- a generator may stand before a string of symbols: it passes no step there and closes no pair -/
def okK : K → List KS → Bool
  | .o _, [] => true
  | .o _, .d :: _ => true
  | .o _, .d' :: _ => false
  | .o _, .g (.o _) :: _ => true
  | .o a, .g (.e c) :: _ => bnot (G.eqb c (π a))
  | .e _, [] => true
  | .e _, .d :: _ => false
  | .e _, .d' :: _ => true
  | .e _, .g (.e _) :: _ => true
  | .e b, .g (.o c) :: _ => bnot (G.eqb c (ρ b))

/-- the product of a string of symbols, each front step written `o x, e π(x)`, each back step `e x, o ρ(x)` -/
def toK : List KS → List K
  | [] => []
  | .d :: s => .o .x :: .e (π .x) :: toK s
  | .d' :: s => .e .x :: .o (ρ .x) :: toK s
  | .g k :: s => k :: toK s

end

/-- a normal string -/
inductive KNrm (π ρ : G → G) : List KS → Prop where
  | nil : KNrm π ρ []
  | d {s : List KS} : KNrm π ρ s → KNrm π ρ (.d :: s)
  | d' {s : List KS} : KNrm π ρ s → KNrm π ρ (.d' :: s)
  | g (k : K) {s : List KS} : KNrm π ρ s → okK π ρ k s = true → KNrm π ρ (.g k :: s)

section
variable {π ρ : G → G}

/-- a generator that may stand before a normal string is put there by the insertion -/
theorem kins_chain : ∀ (k : K) (s : List KS), okK π ρ k s = true → kins π ρ k s = .g k :: s
  | .o _, [], _ => rfl
  | .o _, .d :: _, _ => rfl
  | .o _, .d' :: _, h => by cases h
  | .o _, .g (.o _) :: _, _ => rfl
  | .o a, .g (.e c) :: s, h => by
    show kinsF (G.eqb c (π a)) a c s = _
    have h : bnot (G.eqb c (π a)) = true := h
    revert h
    cases G.eqb c (π a)
    · intro _; rfl
    · intro h; cases h
  | .e _, [], _ => rfl
  | .e _, .d :: _, h => by cases h
  | .e _, .d' :: _, _ => rfl
  | .e _, .g (.e _) :: _, _ => rfl
  | .e b, .g (.o c) :: s, h => by
    show kinsB (G.eqb c (ρ b)) b c s = _
    have h : bnot (G.eqb c (ρ b)) = true := h
    revert h
    cases G.eqb c (ρ b)
    · intro _; rfl
    · intro h; cases h

/-- **a front pair** `o a, e π(a)`, inserted second place first, puts one more front step in front of a normal string -/
theorem kins_front {s : List KS} (h : KNrm π ρ s) : ∀ (a : G), kins π ρ (.o a) (kins π ρ (.e (π a)) s) = .d :: s := by
  induction h with
  | nil => intro a; show kinsF (G.eqb (π a) (π a)) a (π a) [] = _; rw [eqb_refl]; rfl
  | d _ ih => intro a; show KS.d :: kins π ρ (.o (ρ (π a))) (kins π ρ (.e (π (ρ (π a)))) _) = _; rw [ih]
  | d' _ _ => intro a; show kinsF (G.eqb (π a) (π a)) a (π a) _ = _; rw [eqb_refl]; rfl
  | g k _ ok _ =>
    intro a
    cases k with
    | o c =>
      show kins π ρ (.o a) (kinsB (G.eqb c (ρ (π a))) (π a) c _) = _
      revert ok
      cases e : G.eqb c (ρ (π a))
      · intro _; show kinsF (G.eqb (π a) (π a)) a (π a) _ = _; rw [eqb_refl]; rfl
      · intro ok; show KS.d :: kins π ρ (.o (ρ (π a))) _ = _; rw [← eqb_eq e, kins_chain _ _ ok]
    | e c => show kinsF (G.eqb (π a) (π a)) a (π a) _ = _; rw [eqb_refl]; rfl

/-- **a back pair** `e b, o ρ(b)`, inserted second place first, puts one more back step in front of a normal string -/
theorem kins_back {s : List KS} (h : KNrm π ρ s) : ∀ (b : G), kins π ρ (.e b) (kins π ρ (.o (ρ b)) s) = .d' :: s := by
  induction h with
  | nil => intro b; show kinsB (G.eqb (ρ b) (ρ b)) b (ρ b) [] = _; rw [eqb_refl]; rfl
  | d _ _ => intro b; show kinsB (G.eqb (ρ b) (ρ b)) b (ρ b) _ = _; rw [eqb_refl]; rfl
  | d' _ ih => intro b; show KS.d' :: kins π ρ (.e (π (ρ b))) (kins π ρ (.o (ρ (π (ρ b)))) _) = _; rw [ih]
  | g k _ ok _ =>
    intro b
    cases k with
    | o c => show kinsB (G.eqb (ρ b) (ρ b)) b (ρ b) _ = _; rw [eqb_refl]; rfl
    | e c =>
      show kins π ρ (.e b) (kinsF (G.eqb c (π (ρ b))) (ρ b) c _) = _
      revert ok
      cases e : G.eqb c (π (ρ b))
      · intro _; show kinsB (G.eqb (ρ b) (ρ b)) b (ρ b) _ = _; rw [eqb_refl]; rfl
      · intro ok; show KS.d' :: kins π ρ (.e (π (ρ b))) _ = _; rw [← eqb_eq e, kins_chain _ _ ok]

/-- the insertion keeps a string normal -/
theorem kins_nrm {s : List KS} (h : KNrm π ρ s) : ∀ (k : K), KNrm π ρ (kins π ρ k s) := by
  induction h with
  | nil => intro k; cases k with
    | o a => exact KNrm.g _ KNrm.nil rfl
    | e b => exact KNrm.g _ KNrm.nil rfl
  | d h ih => intro k; cases k with
    | o a => exact KNrm.g _ (KNrm.d h) rfl
    | e b => exact KNrm.d' (ih _)
  | d' h ih => intro k; cases k with
    | o a => exact KNrm.d (ih _)
    | e b => exact KNrm.g _ (KNrm.d' h) rfl
  | g j h ok _ =>
    intro k
    cases k with
    | o a => cases j with
      | o c => exact KNrm.g _ (KNrm.g _ h ok) rfl
      | e c =>
        show KNrm π ρ (kinsF (G.eqb c (π a)) a c _)
        cases e : G.eqb c (π a)
        · exact KNrm.g _ (KNrm.g _ h ok) (by show bnot (G.eqb c (π a)) = true; rw [e]; rfl)
        · exact KNrm.d h
    | e b => cases j with
      | e c => exact KNrm.g _ (KNrm.g _ h ok) rfl
      | o c =>
        show KNrm π ρ (kinsB (G.eqb c (ρ b)) b c _)
        cases e : G.eqb c (ρ b)
        · exact KNrm.g _ (KNrm.g _ h ok) (by show bnot (G.eqb c (ρ b)) = true; rw [e]; rfl)
        · exact KNrm.d' h

theorem knf_nrm : ∀ (l : List K), KNrm π ρ (knf π ρ l)
  | [] => KNrm.nil
  | k :: l => kins_nrm (knf_nrm l) k

end

/-! ## Strings joined by moves have one normal string, and conversely -/

section
variable {π ρ : G → G}

theorem knf_fstep : ∀ (l r : List K) (a a' : G),
    knf π ρ (l ++ .o a :: .e (π a) :: r) = knf π ρ (l ++ .o a' :: .e (π a') :: r)
  | [], r, a, a' => by
    show kins π ρ (.o a) (kins π ρ (.e (π a)) (knf π ρ r)) = kins π ρ (.o a') (kins π ρ (.e (π a')) (knf π ρ r))
    rw [kins_front (knf_nrm r), kins_front (knf_nrm r)]
  | k :: l, r, a, a' => congrArg (kins π ρ k) (knf_fstep l r a a')

theorem knf_bstep : ∀ (l r : List K) (b b' : G),
    knf π ρ (l ++ .e b :: .o (ρ b) :: r) = knf π ρ (l ++ .e b' :: .o (ρ b') :: r)
  | [], r, b, b' => by
    show kins π ρ (.e b) (kins π ρ (.o (ρ b)) (knf π ρ r)) = kins π ρ (.e b') (kins π ρ (.o (ρ b')) (knf π ρ r))
    rw [kins_back (knf_nrm r), kins_back (knf_nrm r)]
  | k :: l, r, b, b' => congrArg (kins π ρ k) (knf_bstep l r b b')

/-- strings joined by moves have one normal string -/
theorem knf_keq {a b : List K} (h : KEq π ρ a b) : knf π ρ a = knf π ρ b := by
  induction h with
  | refl => rfl
  | step s => cases s with
    | f l r a a' => exact knf_fstep l r a a'
    | b l r b b' => exact knf_bstep l r b b'
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- the normal string of the product of a normal string is that string -/
theorem knf_toK {s : List KS} (h : KNrm π ρ s) : knf π ρ (toK π ρ s) = s := by
  induction h with
  | nil => rfl
  | d _ ih =>
    show kins π ρ (.o .x) (kins π ρ (.e (π .x)) (knf π ρ (toK π ρ _))) = _
    rw [ih]
    exact kins_front (by assumption) .x
  | d' _ ih =>
    show kins π ρ (.e .x) (kins π ρ (.o (ρ .x)) (knf π ρ (toK π ρ _))) = _
    rw [ih]
    exact kins_back (by assumption) .x
  | g k _ ok ih =>
    show kins π ρ k (knf π ρ (toK π ρ _)) = _
    rw [ih]
    exact kins_chain k _ ok

/-- the insertion is a product joined by moves to the generator put in front -/
theorem kins_keq {s : List KS} (h : KNrm π ρ s) : ∀ (k : K), KEq π ρ (k :: toK π ρ s) (toK π ρ (kins π ρ k s)) := by
  induction h with
  | nil => intro k; cases k <;> exact KEq.refl _
  | d _ ih => intro k; cases k with
    | o a => exact KEq.refl _
    | e b =>
      exact KEq.trans (KEq.step (KStep.f [.e b] _ .x (ρ b)))
        (KEq.trans (KEq.step (KStep.b [] (.e (π (ρ b)) :: _) b .x)) (keq_left [.e .x, .o (ρ .x)] (ih _)))
  | d' _ ih => intro k; cases k with
    | o a =>
      exact KEq.trans (KEq.step (KStep.b [.o a] _ .x (π a)))
        (KEq.trans (KEq.step (KStep.f [] (.o (ρ (π a)) :: _) a .x)) (keq_left [.o .x, .e (π .x)] (ih _)))
    | e b => exact KEq.refl _
  | g j _ _ _ =>
    intro k
    cases k with
    | o a => cases j with
      | o c => exact KEq.refl _
      | e c =>
        show KEq π ρ (.o a :: .e c :: toK π ρ _) (toK π ρ (kinsF (G.eqb c (π a)) a c _))
        cases e : G.eqb c (π a)
        · exact KEq.refl _
        · rw [eqb_eq e]; exact KEq.step (KStep.f [] _ a .x)
    | e b => cases j with
      | e c => exact KEq.refl _
      | o c =>
        show KEq π ρ (.e b :: .o c :: toK π ρ _) (toK π ρ (kinsB (G.eqb c (ρ b)) b c _))
        cases e : G.eqb c (ρ b)
        · exact KEq.refl _
        · rw [eqb_eq e]; exact KEq.step (KStep.b [] _ b .x)

/-- every string is joined by moves to the product of its normal string -/
theorem keq_toK_knf : ∀ (l : List K), KEq π ρ l (toK π ρ (knf π ρ l))
  | [] => KEq.refl _
  | k :: l => KEq.trans (keq_left [k] (keq_toK_knf l)) (kins_keq (knf_nrm l) k)

/-- **two strings are joined by moves exactly when they have one normal string** -/
theorem keq_iff_knf {a b : List K} : KEq π ρ a b ↔ knf π ρ a = knf π ρ b :=
  ⟨knf_keq, fun h => KEq.trans (keq_toK_knf a) (h ▸ KEq.symm (keq_toK_knf b))⟩

/-! ## The insertion is injective on normal strings -/

/-- what the insertion of a generator at an odd place gives: the generator in front, or one more front step after
passing a back step, or one more front step closing a pair -/
theorem kins_o_view (a : G) : ∀ (s : List KS),
    kins π ρ (.o a) s = .g (.o a) :: s ∨
    (∃ t, s = .d' :: t ∧ kins π ρ (.o a) s = .d :: kins π ρ (.o (ρ (π a))) t) ∨
    (∃ t, s = .g (.e (π a)) :: t ∧ kins π ρ (.o a) s = .d :: t)
  | [] => Or.inl rfl
  | .d :: _ => Or.inl rfl
  | .d' :: t => Or.inr (Or.inl ⟨t, rfl, rfl⟩)
  | .g (.o _) :: _ => Or.inl rfl
  | .g (.e c) :: t => by
    show kinsF (G.eqb c (π a)) a c t = _ ∨ _ ∨ (∃ t', _ ∧ kinsF (G.eqb c (π a)) a c t = _)
    cases e : G.eqb c (π a)
    · exact Or.inl rfl
    · rw [eqb_eq e]; exact Or.inr (Or.inr ⟨t, rfl, rfl⟩)

theorem kins_e_view (b : G) : ∀ (s : List KS),
    kins π ρ (.e b) s = .g (.e b) :: s ∨
    (∃ t, s = .d :: t ∧ kins π ρ (.e b) s = .d' :: kins π ρ (.e (π (ρ b))) t) ∨
    (∃ t, s = .g (.o (ρ b)) :: t ∧ kins π ρ (.e b) s = .d' :: t)
  | [] => Or.inl rfl
  | .d :: t => Or.inr (Or.inl ⟨t, rfl, rfl⟩)
  | .d' :: _ => Or.inl rfl
  | .g (.e _) :: _ => Or.inl rfl
  | .g (.o c) :: t => by
    show kinsB (G.eqb c (ρ b)) b c t = _ ∨ _ ∨ (∃ t', _ ∧ kinsB (G.eqb c (ρ b)) b c t = _)
    cases e : G.eqb c (ρ b)
    · exact Or.inl rfl
    · rw [eqb_eq e]; exact Or.inr (Or.inr ⟨t, rfl, rfl⟩)

theorem ks_tail {p q : KS} {s t : List KS} (h : p :: s = q :: t) : s = t := by injection h

theorem ks_d_g {k : K} {s t : List KS} (h : KS.d :: s = KS.g k :: t) : False := by injection h with h; cases h
theorem ks_d'_g {k : K} {s t : List KS} (h : KS.d' :: s = KS.g k :: t) : False := by injection h with h; cases h

/-- after a front pair closed at `e π(a)`, no insertion of `o σ(a)` gives the rest: it would pass or close there -/
theorem kins_o_mixed {a : G} {t t' : List KS} (ok : okK π ρ (.e (π a)) t' = true)
    (h : kins π ρ (.o (ρ (π a))) t = t') : False := by
  cases kins_o_view (π := π) (ρ := ρ) (ρ (π a)) t with
  | inl e =>
    rw [e] at h; rw [← h] at ok
    have ok : bnot (G.eqb (ρ (π a)) (ρ (π a))) = true := ok
    rw [eqb_refl] at ok; cases ok
  | inr e => cases e with
    | inl e => cases e with
      | intro _ e => rw [e.2] at h; rw [← h] at ok; cases ok
    | inr e => cases e with
      | intro _ e => rw [e.2] at h; rw [← h] at ok; cases ok

theorem kins_e_mixed {b : G} {t t' : List KS} (ok : okK π ρ (.o (ρ b)) t' = true)
    (h : kins π ρ (.e (π (ρ b))) t = t') : False := by
  cases kins_e_view (π := π) (ρ := ρ) (π (ρ b)) t with
  | inl e =>
    rw [e] at h; rw [← h] at ok
    have ok : bnot (G.eqb (π (ρ b)) (π (ρ b))) = true := ok
    rw [eqb_refl] at ok; cases ok
  | inr e => cases e with
    | inl e => cases e with
      | intro _ e => rw [e.2] at h; rw [← h] at ok; cases ok
    | inr e => cases e with
      | intro _ e => rw [e.2] at h; rw [← h] at ok; cases ok

theorem knrm_d' {t : List KS} (h : KNrm π ρ (.d' :: t)) : KNrm π ρ t := by cases h; assumption
theorem knrm_d {t : List KS} (h : KNrm π ρ (.d :: t)) : KNrm π ρ t := by cases h; assumption
theorem knrm_ok {k : K} {t : List KS} (h : KNrm π ρ (.g k :: t)) : okK π ρ k t = true := by cases h; assumption

/-- the injectivity at one string, given it at the string after a step in front -/
theorem kins_inj_of (s : List KS) (hs : KNrm π ρ s)
    (IHo : ∀ t, s = .d' :: t → ∀ t', KNrm π ρ t' → ∀ (k : K), kins π ρ k t = kins π ρ k t' → t = t')
    (IHe : ∀ t, s = .d :: t → ∀ t', KNrm π ρ t' → ∀ (k : K), kins π ρ k t = kins π ρ k t' → t = t') :
    ∀ (s' : List KS), KNrm π ρ s' → ∀ (k : K), kins π ρ k s = kins π ρ k s' → s = s'
  | s', hs', .o a, e => by
    cases kins_o_view (π := π) (ρ := ρ) a s with
    | inl v =>
      cases kins_o_view (π := π) (ρ := ρ) a s' with
      | inl v' => rw [v, v'] at e; exact ks_tail e
      | inr v' => cases v' with
        | inl v' => cases v' with
          | intro _ v' => rw [v, v'.2] at e; exact (ks_d_g e.symm).elim
        | inr v' => cases v' with
          | intro _ v' => rw [v, v'.2] at e; exact (ks_d_g e.symm).elim
    | inr v => cases v with
      | inl v => cases v with
        | intro t v =>
          cases kins_o_view (π := π) (ρ := ρ) a s' with
          | inl v' => rw [v.2, v'] at e; exact (ks_d_g e).elim
          | inr v' => cases v' with
            | inl v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v'.1] at hs'
                rw [v.1, v'.1, IHo t v.1 t' (knrm_d' hs') _ (ks_tail e)]
            | inr v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v'.1] at hs'
                exact (kins_o_mixed (knrm_ok hs') (ks_tail e)).elim
      | inr v => cases v with
        | intro t v =>
          cases kins_o_view (π := π) (ρ := ρ) a s' with
          | inl v' => rw [v.2, v'] at e; exact (ks_d_g e).elim
          | inr v' => cases v' with
            | inl v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v.1] at hs
                exact (kins_o_mixed (knrm_ok hs) (ks_tail e).symm).elim
            | inr v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v.1, v'.1, ks_tail e]
  | s', hs', .e b, e => by
    cases kins_e_view (π := π) (ρ := ρ) b s with
    | inl v =>
      cases kins_e_view (π := π) (ρ := ρ) b s' with
      | inl v' => rw [v, v'] at e; exact ks_tail e
      | inr v' => cases v' with
        | inl v' => cases v' with
          | intro _ v' => rw [v, v'.2] at e; exact (ks_d'_g e.symm).elim
        | inr v' => cases v' with
          | intro _ v' => rw [v, v'.2] at e; exact (ks_d'_g e.symm).elim
    | inr v => cases v with
      | inl v => cases v with
        | intro t v =>
          cases kins_e_view (π := π) (ρ := ρ) b s' with
          | inl v' => rw [v.2, v'] at e; exact (ks_d'_g e).elim
          | inr v' => cases v' with
            | inl v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v'.1] at hs'
                rw [v.1, v'.1, IHe t v.1 t' (knrm_d hs') _ (ks_tail e)]
            | inr v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v'.1] at hs'
                exact (kins_e_mixed (knrm_ok hs') (ks_tail e)).elim
      | inr v => cases v with
        | intro t v =>
          cases kins_e_view (π := π) (ρ := ρ) b s' with
          | inl v' => rw [v.2, v'] at e; exact (ks_d'_g e).elim
          | inr v' => cases v' with
            | inl v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v.1] at hs
                exact (kins_e_mixed (knrm_ok hs) (ks_tail e).symm).elim
            | inr v' => cases v' with
              | intro t' v' =>
                rw [v.2, v'.2] at e
                rw [v.1, v'.1, ks_tail e]


/-- **two insertions of one generator into normal strings that give one result were into one string** -/
theorem kins_inj {s : List KS} (hs : KNrm π ρ s) :
    ∀ (s' : List KS), KNrm π ρ s' → ∀ (k : K), kins π ρ k s = kins π ρ k s' → s = s' := by
  induction hs with
  | nil => exact kins_inj_of [] KNrm.nil (fun _ e => by cases e) (fun _ e => by cases e)
  | d h ih => exact kins_inj_of _ (KNrm.d h) (fun _ e => by cases e) (fun _ e => by injection e with _ e; rw [← e]; exact ih)
  | d' h ih => exact kins_inj_of _ (KNrm.d' h) (fun _ e => by injection e with _ e; rw [← e]; exact ih) (fun _ e => by cases e)
  | g k h ok _ => exact kins_inj_of _ (KNrm.g k h ok) (fun _ e => by cases e) (fun _ e => by cases e)

end


/-! ## Cancellation -/

section
variable {π ρ : G → G}

/-- the model cancels a generator on the left -/
theorem keq_cancel_cons {k : K} {u v : List K} (h : KEq π ρ (k :: u) (k :: v)) : KEq π ρ u v :=
  keq_iff_knf.2 (kins_inj (knf_nrm u) _ (knf_nrm v) k (keq_iff_knf.1 h))

/-- the model cancels on the left -/
theorem keq_cancel_left : ∀ (l : List K) {u v : List K}, KEq π ρ (l ++ u) (l ++ v) → KEq π ρ u v
  | [], _, _, h => h
  | _ :: l, _, _, h => keq_cancel_left l (keq_cancel_cons h)

/-- with involutions, reading backwards with the colours exchanged carries a move to a move -/
theorem kstep_rf (hπ : ∀ a, π (π a) = a) (hρ : ∀ a, ρ (ρ a) = a) {a b : List K} (h : KStep π ρ a b) :
    KStep π ρ (rf a) (rf b) := by
  cases h with
  | f l r a a' =>
    rw [rf_app, rf_app]
    show KStep π ρ (rf r ++ [K.o (π a)] ++ [K.e a] ++ rf l) (rf r ++ [K.o (π a')] ++ [K.e a'] ++ rf l)
    repeat rw [lapp_assoc]
    have s := KStep.f (π := π) (ρ := ρ) (rf r) (rf l) (π a) (π a')
    rw [hπ a, hπ a'] at s
    exact s
  | b l r b b' =>
    rw [rf_app, rf_app]
    show KStep π ρ (rf r ++ [K.e (ρ b)] ++ [K.o b] ++ rf l) (rf r ++ [K.e (ρ b')] ++ [K.o b'] ++ rf l)
    repeat rw [lapp_assoc]
    have s := KStep.b (π := π) (ρ := ρ) (rf r) (rf l) (ρ b) (ρ b')
    rw [hρ b, hρ b'] at s
    exact s

/-- with involutions, reading backwards with the colours exchanged keeps the model -/
theorem keq_rf (hπ : ∀ a, π (π a) = a) (hρ : ∀ a, ρ (ρ a) = a) {a b : List K} (h : KEq π ρ a b) :
    KEq π ρ (rf a) (rf b) := by
  induction h with
  | refl => exact KEq.refl _
  | step s => exact KEq.step (kstep_rf hπ hρ s)
  | symm _ ih => exact KEq.symm ih
  | trans _ _ ih1 ih2 => exact KEq.trans ih1 ih2

/-- with involutions, the model cancels on the right -/
theorem keq_cancel_right (hπ : ∀ a, π (π a) = a) (hρ : ∀ a, ρ (ρ a) = a) (l : List K) {u v : List K}
    (h : KEq π ρ (u ++ l) (v ++ l)) : KEq π ρ u v := by
  have k := keq_rf hπ hρ h
  rw [rf_app, rf_app] at k
  have k := keq_rf hπ hρ (keq_cancel_left (rf l) k)
  rw [rf_rf, rf_rf] at k
  exact k

end

/-! ## The 16 read back in the three places, at every count -/

section
variable {gA gB gC : G} {x y z : Word} {π π' : G → G}

/-- **the first place**: `[u c w] ~ [u' c w]` gives `u ~ u'`, at written words -/
theorem read16_first (F : FrameK gA gB gC x y z) (hπ : ∀ a, π (π a) = a) (hπ' : ∀ a, π' (π' a) = a)
    {u u' c w : Word} (hu : Spelled x y z u) (hu' : Spelled x y z u')
    (h : OT π π' x y z (Word.tri u c w) (Word.tri u' c w)) : OT π π' x y z u u' := by
  have k : KEq π π' ((evK gA gB gC u).1 ++ (evK gA gB gC c).2 ++ (evK gA gB gC w).1)
      ((evK gA gB gC u').1 ++ (evK gA gB gC c).2 ++ (evK gA gB gC w).1) := (tie_evK F hπ hπ' h).1
  rw [lapp_assoc, lapp_assoc] at k
  exact ev_tieK F hπ hπ' hu hu' (keq_cancel_right hπ hπ' _ k)

/-- **the last place**: `[u c w] ~ [u c w']` gives `w ~ w'`, at written words -/
theorem read16_last (F : FrameK gA gB gC x y z) (hπ : ∀ a, π (π a) = a) (hπ' : ∀ a, π' (π' a) = a)
    {u c w w' : Word} (hw : Spelled x y z w) (hw' : Spelled x y z w')
    (h : OT π π' x y z (Word.tri u c w) (Word.tri u c w')) : OT π π' x y z w w' :=
  ev_tieK F hπ hπ' hw hw' (keq_cancel_left _ (tie_evK F hπ hπ' h).1)

/-- **the middle place**: `[u c w] ~ [u c' w]` gives `c ~ c'`, at written words -/
theorem read16_mid (F : FrameK gA gB gC x y z) (hπ : ∀ a, π (π a) = a) (hπ' : ∀ a, π' (π' a) = a)
    {u c c' w : Word} (hc : Spelled x y z c) (hc' : Spelled x y z c')
    (h : OT π π' x y z (Word.tri u c w) (Word.tri u c' w)) : OT π π' x y z c c' := by
  have k : KEq π π' ((evK gA gB gC u).1 ++ (evK gA gB gC c).2 ++ (evK gA gB gC w).1)
      ((evK gA gB gC u).1 ++ (evK gA gB gC c').2 ++ (evK gA gB gC w).1) := (tie_evK F hπ hπ' h).1
  have k := keq_rf hπ hπ' (keq_cancel_left _ (keq_cancel_right hπ hπ' _ k))
  rw [spelledK_snd F hc, spelledK_snd F hc', rf_rf, rf_rf] at k
  exact ev_tieK F hπ hπ' hc hc' k

end


/-! ## The four involutions, and the starred centre tie as one of the 16 -/

/-- the identity of the generators, by its table -/
def inv1 : G → G
  | .x => .x
  | .y => .y
  | .z => .z

/-- the exchange keeping `x` -/
def invX : G → G
  | .x => .x
  | .y => .z
  | .z => .y

/-- the exchange keeping `y` -/
def invY : G → G
  | .x => .z
  | .y => .y
  | .z => .x

/-- the exchange keeping `z` -/
def invZ : G → G
  | .x => .y
  | .y => .x
  | .z => .z

theorem inv1_inv : ∀ (a : G), inv1 (inv1 a) = a
  | .x => rfl
  | .y => rfl
  | .z => rfl

theorem invX_inv : ∀ (a : G), invX (invX a) = a
  | .x => rfl
  | .y => rfl
  | .z => rfl

theorem invY_inv : ∀ (a : G), invY (invY a) = a
  | .x => rfl
  | .y => rfl
  | .z => rfl

theorem invZ_inv : ∀ (a : G), invZ (invZ a) = a
  | .x => rfl
  | .y => rfl
  | .z => rfl

section
variable {gA gB gC : G} {x y z : Word}

/-- the starred centre tie is the starred tie with one centre at `π = invX`, `π' = invZ`: read back in the first place
through the 16 -/
theorem read16_centre (F : FrameK gA gB gC x y z) {u u' c w : Word} (hu : Spelled x y z u) (hu' : Spelled x y z u')
    (h : TTieS x y z (Word.tri u c w) (Word.tri u' c w)) : TTieS x y z u u' :=
  otie_ttieS (read16_first (π := invX) (π' := invZ) F invX_inv invZ_inv hu hu' (ttie_otieS h))

end

#print axioms eqb_refl
#print axioms eqb_eq
#print axioms kins_chain
#print axioms kins_front
#print axioms kins_back
#print axioms kins_nrm
#print axioms knf_nrm
#print axioms knf_fstep
#print axioms knf_bstep
#print axioms knf_keq
#print axioms knf_toK
#print axioms kins_keq
#print axioms keq_toK_knf
#print axioms keq_iff_knf
#print axioms kins_o_view
#print axioms kins_e_view
#print axioms ks_tail
#print axioms ks_d_g
#print axioms ks_d'_g
#print axioms kins_o_mixed
#print axioms kins_e_mixed
#print axioms knrm_d'
#print axioms knrm_d
#print axioms knrm_ok
#print axioms kins_inj_of
#print axioms kins_inj
#print axioms keq_cancel_cons
#print axioms keq_cancel_left
#print axioms kstep_rf
#print axioms keq_rf
#print axioms keq_cancel_right
#print axioms read16_first
#print axioms read16_last
#print axioms read16_mid
#print axioms inv1_inv
#print axioms invX_inv
#print axioms invY_inv
#print axioms invZ_inv
#print axioms read16_centre

end Tristar3.Bridge
