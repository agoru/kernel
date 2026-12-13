module


/-!
# Bridge: the free model of a tie read from a presentation (Lemma `lem:oddpart`)

**A bridge**, as `Free3`: Lean's core library and inductive types, facts of the model, no axiom.

**The construction.** A monoid `N` presented by generators `S` and relations `R`, each `pq = p'q'` between two
products of two generators, with an anti-involution `ψ` that permutes `S` and carries `R` to itself (the relation
`ψ(q)ψ(p) = ψ(q')ψ(p')`). Words are written from the generators by the act, in Church form over `S`. The tie is the
positive tie (the nesting tie, with the congruence) with, at every word `w` and every relation, the front clause
`[p q w] ~ [p' q' w]` and the back clause `[w p q] ~ [w p' q']`, every place read alike.

**What is proved.**
- `tie_evS`, `evS_tie`, `freeS`: two written words are tied exactly when their evaluations are equal in `N`, the
  evaluation reading every place alike; `evS_dec`: every product of odd length is the evaluation of a written word.
  So the free model of the tie is the part of odd length of `N`. The proof: every written word is tied by the nesting
  tie to a right comb, and a relation applied at two consecutive places of a string of odd length is a front clause
  in a third place (when the first of the two places is odd) or a back clause in a first place (when it is even).
- `front_dualS`, `dualS_symm`: the back clauses are the duals of the front clauses, the duality reading every triplet
  backwards and each letter through `ψ`.
At `S = {x, y, z}`, `R` the chain `yx = xz = zy` and `ψ = φ`, the clauses are those of the centre tie; `Free3` proves
that instance at the kernel's own words.
-/

@[expose] public section

namespace Tristar3.Bridge.Odd

/-! ## The data -/

set_option genInjectivity false in
/-- a presentation by relations between products of two generators, with an anti-involution that keeps them (the
injectivity lemma of the structure, whose generated form uses `propext`, is not generated) -/
structure Pres (S : Type) where
  R : S → S → S → S → Prop
  psi : S → S
  psi_psi : ∀ s, psi (psi s) = s
  psi_R : ∀ {p q p' q'}, R p q p' q' → R (psi q) (psi p) (psi q') (psi p')

variable {S : Type} (P : Pres S)

/-! ## Words over the generators, the positive tie and the clauses -/

/-- a word written from the generators by the act, in Church form -/
def W (S : Type) : Type 1 := ∀ (X : Type), (S → X) → (X → X → X → X) → X

def W.leg {S : Type} (s : S) : W S := fun _ f _ => f s

def W.tri {S : Type} (u c v : W S) : W S := fun X f t => t (u X f t) (c X f t) (v X f t)

/-- the tie: the positive tie with the front and back clauses of every relation -/
def Tie (u v : W S) : Prop :=
  ∀ (Rl : W S → W S → Prop), (∀ w, Rl w w) →
    (∀ {s a c}, Rl s a → Rl s c → Rl a c) →
    (∀ {u u' c c' v v'}, Rl u u' → Rl c c' → Rl v v' → Rl (W.tri u c v) (W.tri u' c' v')) →
    (∀ a b c d e, Rl (W.tri (W.tri a b c) d e) (W.tri a (W.tri b c d) e)) →
    (∀ a b c d e, Rl (W.tri a (W.tri b c d) e) (W.tri a b (W.tri c d e))) →
    (∀ w {p q p' q'}, P.R p q p' q' → Rl (W.tri (W.leg p) (W.leg q) w) (W.tri (W.leg p') (W.leg q') w)) →
    (∀ w {p q p' q'}, P.R p q p' q' → Rl (W.tri w (W.leg p) (W.leg q)) (W.tri w (W.leg p') (W.leg q'))) →
    Rl u v

theorem trefl (w : W S) : Tie P w w := fun _ r _ _ _ _ _ _ => r w
theorem tmeet {s a c : W S} (h : Tie P s a) (k : Tie P s c) : Tie P a c :=
  fun Rl r m g l e f b => m (h Rl r m g l e f b) (k Rl r m g l e f b)
theorem tback {a b : W S} (h : Tie P a b) : Tie P b a := tmeet P h (trefl P a)
theorem ttrans {a b c : W S} (h : Tie P a b) (k : Tie P b c) : Tie P a c := tmeet P (tback P h) k
theorem tcong {u u' c c' v v' : W S} (hu : Tie P u u') (hc : Tie P c c') (hv : Tie P v v') :
    Tie P (W.tri u c v) (W.tri u' c' v') :=
  fun Rl r m g l e f b => g (hu Rl r m g l e f b) (hc Rl r m g l e f b) (hv Rl r m g l e f b)
theorem tN12 (a b c d e : W S) : Tie P (W.tri (W.tri a b c) d e) (W.tri a (W.tri b c d) e) :=
  fun _ _ _ _ n _ _ _ => n a b c d e
theorem tN23 (a b c d e : W S) : Tie P (W.tri a (W.tri b c d) e) (W.tri a b (W.tri c d e)) :=
  fun _ _ _ _ _ n _ _ => n a b c d e
/-- the lift is a theorem: the first nesting tied to the last through the middle one -/
theorem tlift (a b c d e : W S) : Tie P (W.tri (W.tri a b c) d e) (W.tri a b (W.tri c d e)) :=
  ttrans P (tN12 P a b c d e) (tN23 P a b c d e)
theorem tfront (w : W S) {p q p' q' : S} (h : P.R p q p' q') :
    Tie P (W.tri (W.leg p) (W.leg q) w) (W.tri (W.leg p') (W.leg q') w) :=
  fun _ _ _ _ _ _ f _ => f w h
theorem tbackc (w : W S) {p q p' q' : S} (h : P.R p q p' q') :
    Tie P (W.tri w (W.leg p) (W.leg q)) (W.tri w (W.leg p') (W.leg q')) :=
  fun _ _ _ _ _ _ _ b => b w h

/-! ## The duality: every triplet read backwards, each letter through `ψ` -/

def Dual (u v : W S) : Prop :=
  ∀ (Q : W S → W S → Prop), (∀ s, Q (W.leg s) (W.leg (P.psi s))) →
    (∀ {u u' c c' w w'}, Q u u' → Q c c' → Q w w' → Q (W.tri u c w) (W.tri w' c' u')) → Q u v

theorem dual_leg (s : S) : Dual P (W.leg s) (W.leg (P.psi s)) := fun _ h _ => h s

theorem dual_tri {u u' c c' w w' : W S} (hu : Dual P u u') (hc : Dual P c c') (hw : Dual P w w') :
    Dual P (W.tri u c w) (W.tri w' c' u') := fun Q l t => t (hu Q l t) (hc Q l t) (hw Q l t)

/-- the duality is an involution, as a relation -/
theorem dualS_symm {u v : W S} (h : Dual P u v) : Dual P v u :=
  h (fun u v => Dual P v u)
    (fun s => by have k := dual_leg P (P.psi s); rw [P.psi_psi] at k; exact k)
    (fun hu hc hw => dual_tri P hw hc hu)

/-- **the dual of a front clause is a back clause**: the dual of `[p q w]` is `[w* ψ(q) ψ(p)]`, the back clause's word
of the relation `ψ(q)ψ(p) = ψ(q')ψ(p')`, which is in `R` -/
theorem front_dualS {w w' : W S} (hw : Dual P w w') (p q : S) :
    Dual P (W.tri (W.leg p) (W.leg q) w) (W.tri w' (W.leg (P.psi q)) (W.leg (P.psi p))) :=
  dual_tri P (dual_leg P p) (dual_leg P q) hw

/-- and the two dual words of the front clause of `pq = p'q'` are the two words of the back clause of `ψ` of it -/
theorem front_dual_backS {w' : W S} {p q p' q' : S} (h : P.R p q p' q') :
    Tie P (W.tri w' (W.leg (P.psi q)) (W.leg (P.psi p))) (W.tri w' (W.leg (P.psi q')) (W.leg (P.psi p'))) :=
  tbackc P w' (P.psi_R h)

/-! ## Equality in `N`, the evaluation -/

inductive Step : List S → List S → Prop where
  | mk (l r : List S) {p q p' q' : S} : P.R p q p' q' → Step (l ++ p :: q :: r) (l ++ p' :: q' :: r)

inductive NEq : List S → List S → Prop where
  | refl (l : List S) : NEq l l
  | step {a b : List S} : Step P a b → NEq a b
  | symm {a b : List S} : NEq a b → NEq b a
  | trans {a b c : List S} : NEq a b → NEq b c → NEq a c

theorem app_assoc : ∀ (a b c : List S), a ++ b ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | g :: a, b, c => congrArg (g :: ·) (app_assoc a b c)

theorem neq_of_eq {a b : List S} (h : a = b) : NEq P a b := h ▸ NEq.refl a

theorem neq_app {a a' b b' : List S} (h : NEq P a a') (k : NEq P b b') : NEq P (a ++ b) (a' ++ b') := by
  have left : ∀ (m : List S) {a b : List S}, NEq P a b → NEq P (m ++ a) (m ++ b) := fun m _ _ h => by
    induction h with
    | refl => exact NEq.refl _
    | step s => cases s with
      | mk l r hr => rw [← app_assoc, ← app_assoc]; exact NEq.step (Step.mk (m ++ l) r hr)
    | symm _ ih => exact NEq.symm ih
    | trans _ _ ih1 ih2 => exact NEq.trans ih1 ih2
  have right : ∀ (m : List S) {a b : List S}, NEq P a b → NEq P (a ++ m) (b ++ m) := fun m _ _ h => by
    induction h with
    | refl => exact NEq.refl _
    | step s => cases s with
      | mk l r hr => rw [app_assoc, app_assoc]; exact NEq.step (Step.mk l (r ++ m) hr)
    | symm _ ih => exact NEq.symm ih
    | trans _ _ ih1 ih2 => exact NEq.trans ih1 ih2
  exact NEq.trans (right b h) (left a' k)

theorem n12_fst (a b c d e : List S) : a ++ b ++ c ++ d ++ e = a ++ (b ++ c ++ d) ++ e := by
  repeat rw [app_assoc]

theorem n12_snd (a b c d e : List S) : e ++ d ++ (c ++ b ++ a) = e ++ (d ++ c ++ b) ++ a := by
  repeat rw [app_assoc]

theorem n23_fst (a b c d e : List S) : a ++ (b ++ c ++ d) ++ e = a ++ b ++ (c ++ d ++ e) := by
  repeat rw [app_assoc]

theorem n23_snd (a b c d e : List S) : e ++ (d ++ c ++ b) ++ a = e ++ d ++ c ++ b ++ a := by
  repeat rw [app_assoc]

def act3 (a c w : List S × List S) : List S × List S := (a.1 ++ c.1 ++ w.1, w.2 ++ c.2 ++ a.2)

/-- the evaluation: a letter to its string and its dual's, the act to `(u c w, ψ(w) ψ(c) ψ(u))` -/
def ev (u : W S) : List S × List S := u (List S × List S) (fun s => ([s], [P.psi s])) act3

/-- **the evaluation keeps the tie**, at every word -/
theorem tie_evS {u v : W S} (h : Tie P u v) : NEq P (ev P u).1 (ev P v).1 ∧ NEq P (ev P u).2 (ev P v).2 :=
  h (fun u v => NEq P (ev P u).1 (ev P v).1 ∧ NEq P (ev P u).2 (ev P v).2)
    (fun _ => ⟨NEq.refl _, NEq.refl _⟩)
    (fun h k => ⟨NEq.trans (NEq.symm h.1) k.1, NEq.trans (NEq.symm h.2) k.2⟩)
    (fun hu hc hv => ⟨neq_app P (neq_app P hu.1 hc.1) hv.1, neq_app P (neq_app P hv.2 hc.2) hu.2⟩)
    (fun _ _ _ _ _ => ⟨neq_of_eq P (n12_fst _ _ _ _ _), neq_of_eq P (n12_snd _ _ _ _ _)⟩)
    (fun _ _ _ _ _ => ⟨neq_of_eq P (n23_fst _ _ _ _ _), neq_of_eq P (n23_snd _ _ _ _ _)⟩)
    (fun w {p q p' q'} hr => by
      show NEq P ([p] ++ [q] ++ (ev P w).1) ([p'] ++ [q'] ++ (ev P w).1) ∧
        NEq P ((ev P w).2 ++ [P.psi q] ++ [P.psi p]) ((ev P w).2 ++ [P.psi q'] ++ [P.psi p'])
      rw [app_assoc (ev P w).2, app_assoc (ev P w).2]
      exact ⟨NEq.step (Step.mk [] _ hr), NEq.step (Step.mk _ [] (P.psi_R hr))⟩)
    (fun w {p q p' q'} hr => by
      show NEq P ((ev P w).1 ++ [p] ++ [q]) ((ev P w).1 ++ [p'] ++ [q']) ∧
        NEq P ([P.psi q] ++ [P.psi p] ++ (ev P w).2) ([P.psi q'] ++ [P.psi p'] ++ (ev P w).2)
      rw [app_assoc (ev P w).1, app_assoc (ev P w).1]
      exact ⟨NEq.step (Step.mk _ [] hr), NEq.step (Step.mk [] _ (P.psi_R hr))⟩)

/-! ## Written words, right combs, and the comb of a written word -/

def Spelled (w : W S) : Prop :=
  ∀ (Q : W S → Prop), (∀ s, Q (W.leg s)) → (∀ u c v, Q u → Q c → Q v → Q (W.tri u c v)) → Q w

def Comb (w : W S) : Prop :=
  ∀ (Q : W S → Prop), (∀ s, Q (W.leg s)) → (∀ a b v, Q v → Q (W.tri (W.leg a) (W.leg b) v)) → Q w

def CombReach (w : W S) : Prop := ∀ (Rq : Prop), (∀ v, Comb v → Tie P w v → Rq) → Rq

theorem comb_leg (s : S) : Comb (W.leg s) := fun _ l _ => l s
theorem comb_step {v : W S} (a b : S) (h : Comb v) : Comb (W.tri (W.leg a) (W.leg b) v) :=
  fun Q l s => s a b v (h Q l s)

theorem comb_mid {c : W S} (hc : Comb c) : ∀ (l : S) (V : W S), Comb V → CombReach P (W.tri (W.leg l) c V) :=
  hc (fun c => ∀ (l : S) (V : W S), Comb V → CombReach P (W.tri (W.leg l) c V))
    (fun m l _ hV _ k => k _ (comb_step l m hV) (trefl P _))
    (fun d e _ hf l V hV Rq k => hf e V hV Rq
      (fun v hv t => k (W.tri (W.leg l) (W.leg d) v) (comb_step l d hv)
        (ttrans P (tN23 P _ _ _ _ _) (tcong P (trefl P _) (trefl P _) t))))

theorem comb_tri {U : W S} (hU : Comb U) : ∀ (c V : W S), Comb c → Comb V → CombReach P (W.tri U c V) :=
  hU (fun U => ∀ (c V : W S), Comb c → Comb V → CombReach P (W.tri U c V))
    (fun l _ V hc hV => comb_mid P hc l V hV)
    (fun a b _ hU' c V hc hV Rq k => hU' c V hc hV Rq
      (fun v hv t => k (W.tri (W.leg a) (W.leg b) v) (comb_step a b hv)
        (ttrans P (tlift P _ _ _ _ _) (tcong P (trefl P _) (trefl P _) t))))

/-- every written word is tied to a right comb, by the nesting tie alone -/
theorem comb_of_spelled {w : W S} (h : Spelled w) : CombReach P w :=
  h (CombReach P)
    (fun s _ k => k _ (comb_leg s) (trefl P _))
    (fun _ _ _ hu hc hv Rq k => hu Rq (fun _ hU tu => hc Rq (fun C hC tc => hv Rq (fun V hV tv =>
      comb_tri P hU C V hC hV Rq (fun w' hw t => k w' hw (ttrans P (tcong P tu tc tv) t))))))

/-! ## Decoding a string, the moves read on combs -/

/-- the right comb whose evaluation is a string of odd length (`d` stands at an empty tail, which a string of odd
length never reaches) -/
def dec (d : S) : List S → W S
  | [] => W.leg d
  | [a] => W.leg a
  | a :: b :: r => W.tri (W.leg a) (W.leg b) (dec d r)

/-- a right comb is tied to the comb its evaluation decodes to -/
theorem comb_dec (d : S) {C : W S} (h : Comb C) : Tie P C (dec d (ev P C).1) :=
  h (fun C => Tie P C (dec d (ev P C).1))
    (fun _ => trefl P _)
    (fun a b _ hv => tcong P (trefl P (W.leg a)) (trefl P (W.leg b)) hv)

/-- **the reading of the presentation**: a move at two consecutive places of a string is a tie of the decoded combs: a
front clause when the first of the two places is odd, a back clause (at the last act, or across two acts by the lift)
when it is even -/
theorem step_tie (d : S) {p q p' q' : S} (hr : P.R p q p' q') :
    ∀ (l r : List S), Tie P (dec d (l ++ p :: q :: r)) (dec d (l ++ p' :: q' :: r))
  | [], r => tfront P (dec d r) hr
  | [s], [] => tbackc P (W.leg s) hr
  | [s], _ :: _ => ttrans P (tback P (tlift P _ _ _ _ _))
      (ttrans P (tcong P (tbackc P (W.leg s) hr) (trefl P _) (trefl P _)) (tlift P _ _ _ _ _))
  | _ :: _ :: l, r => tcong P (trefl P _) (trefl P _) (step_tie d hr l r)

/-- strings equal in `N` decode to tied combs -/
theorem neq_tie (d : S) {a b : List S} (h : NEq P a b) : Tie P (dec d a) (dec d b) := by
  induction h with
  | refl => exact trefl P _
  | step s => cases s with
    | mk l r hr => exact step_tie P d hr l r
  | symm _ ih => exact tback P ih
  | trans _ _ ih1 ih2 => exact ttrans P ih1 ih2

/-- a written word names a generator -/
theorem spelled_gen {w : W S} (h : Spelled w) : ∃ _ : S, True :=
  h (fun _ => ∃ _ : S, True) (fun s => ⟨s, trivial⟩) (fun _ _ _ hu _ _ => hu)

/-- **the tying half**: two written words whose evaluations are equal in `N` are tied -/
theorem evS_tie {u v : W S} (hu : Spelled u) (hv : Spelled v) (h : NEq P (ev P u).1 (ev P v).1) : Tie P u v := by
  cases spelled_gen hu with
  | intro d _ =>
    exact comb_of_spelled P hu (Tie P u v) (fun C hC tu =>
      comb_of_spelled P hv (Tie P u v) (fun D hD tv =>
        ttrans P (ttrans P tu (comb_dec P d hC))
          (ttrans P (neq_tie P d (NEq.trans (NEq.symm (tie_evS P tu).1) (NEq.trans h (tie_evS P tv).1)))
            (tback P (ttrans P tv (comb_dec P d hD))))))

/-- **Lemma `lem:oddpart`**: two written words are tied exactly when their evaluations are equal in `N` -/
theorem freeS {u v : W S} (hu : Spelled u) (hv : Spelled v) : Tie P u v ↔ NEq P (ev P u).1 (ev P v).1 :=
  ⟨fun h => (tie_evS P h).1, evS_tie P hu hv⟩

/-- strings of odd length -/
inductive OddL : List S → Prop where
  | one (a : S) : OddL [a]
  | two (a b : S) {r : List S} : OddL r → OddL (a :: b :: r)

/-- every product of odd length is the evaluation of a written word: the free model is the part of odd length -/
theorem evS_dec (d : S) {s : List S} (h : OddL s) : Spelled (dec d s) ∧ (ev P (dec d s)).1 = s := by
  induction h with
  | one a => exact ⟨fun _ l _ => l a, rfl⟩
  | two a b _ ih =>
    refine ⟨fun Q l t => t _ _ _ (l a) (l _) (ih.1 Q l t), ?_⟩
    show [a] ++ [b] ++ (ev P (dec d _)).1 = _
    rw [ih.2]
    rfl

#print axioms trefl
#print axioms tmeet
#print axioms tback
#print axioms ttrans
#print axioms tcong
#print axioms tN12
#print axioms tN23
#print axioms tlift
#print axioms tfront
#print axioms tbackc
#print axioms dual_leg
#print axioms dual_tri
#print axioms dualS_symm
#print axioms front_dualS
#print axioms front_dual_backS
#print axioms app_assoc
#print axioms neq_of_eq
#print axioms neq_app
#print axioms n12_fst
#print axioms n12_snd
#print axioms n23_fst
#print axioms n23_snd
#print axioms tie_evS
#print axioms comb_leg
#print axioms comb_step
#print axioms comb_mid
#print axioms comb_tri
#print axioms comb_of_spelled
#print axioms comb_dec
#print axioms step_tie
#print axioms neq_tie
#print axioms spelled_gen
#print axioms evS_tie
#print axioms freeS
#print axioms evS_dec

end Tristar3.Bridge.Odd
