module

public import Count3

/-!
# Bridge: the central steps (Corollary `cor:centre`), with no citation

**A bridge**, as `Free3`: Lean's core library and inductive types, facts of the model, no axiom.

**What is proved.** In `M`, a product of positive length commutes with the three generators exactly when it is a
power `δ^(3k)` with `k ≥ 1` (`central_iff`); the proof reads the normal strings (`Insert3`) and cites nothing, so the
centre of `B3` is not used. On the tie: a step `t` of pairs of legs, written in front of a word (`front`) and the same
step written behind it (`behind`), every place read alike, commutes with every leg, and then with every written word
(the legs being written words, the converse), exactly when, in front of every written word, it is tied to `k ≥ 1`
laps (`step_central`); then it has `3k` pairs (`step_central_len`).
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Steps of the centre in front of a normal string -/

/-- `j` steps of the centre, as symbols -/
def ds : Nat → List S
  | 0 => []
  | j + 1 => .d :: ds j

/-- `j` steps of the centre, as generators, each written `yx` -/
def dsG : Nat → List G
  | 0 => []
  | j + 1 => .y :: .x :: dsG j

/-- `θ^j` -/
def thp : Nat → G → G
  | 0, a => a
  | j + 1, a => thp j a.th

theorem thp_th : ∀ (j : Nat) (a : G), thp j a.th = (thp j a).th
  | 0, _ => rfl
  | j + 1, a => thp_th j a.th

theorem th3 : ∀ (a : G), a.th.th.th = a
  | .x => rfl
  | .y => rfl
  | .z => rfl

theorem thp3 : ∀ (m : Nat) (a : G), thp (3 * m) a = a
  | 0, _ => rfl
  | m + 1, a => by
    show thp (3 * m + 2) a.th = a
    show thp (3 * m + 1) a.th.th = a
    show thp (3 * m) a.th.th.th = a
    rw [th3, thp3 m a]

/-- `θ^j` keeps `x` only at multiples of three -/
theorem thp_x : ∀ (j : Nat), thp j .x = .x → ∃ m, j = 3 * m
  | 0, _ => ⟨0, rfl⟩
  | 1, e => by cases e
  | 2, e => by cases e
  | j + 3, e => by
    have e : thp j G.x.th.th.th = .x := e
    cases thp_x j e with
    | intro m hm => exact ⟨m + 1, by rw [hm]; rfl⟩

theorem toG_ds (j : Nat) (c : List G) : toG (ds j ++ gs c) = dsG j ++ c := by
  induction j with
  | zero => exact toG_gs c
  | succ j ih => exact congrArg (fun l => G.y :: G.x :: l) ih

theorem nrm_ds : ∀ (j : Nat) {s : List S}, Nrm s → Nrm (ds j ++ s)
  | 0, _, h => h
  | j + 1, _, h => Nrm.d (nrm_ds j h)

theorem nf_dsG : ∀ (j : Nat) (l : List G), nf (dsG j ++ l) = ds j ++ nf l
  | 0, _ => rfl
  | j + 1, l => by
    show ins .y (ins .x (nf (dsG j ++ l))) = _
    rw [nf_dsG j l]
    exact ins_wr (nrm_ds j (nrm_nf l)) rfl

theorem ins_ds : ∀ (j : Nat) (a : G) (s : List S), ins a (ds j ++ s) = ds j ++ ins (thp j a) s
  | 0, _, _ => rfl
  | j + 1, a, s => congrArg (S.d :: ·) (ins_ds j a.th s)

theorem ds_cancel : ∀ (j : Nat) {s s' : List S}, ds j ++ s = ds j ++ s' → s = s'
  | 0, _, _, e => e
  | j + 1, _, _, e => ds_cancel j (List.cons.inj e).2

/-- a normal string is steps of the centre in front of a chain -/
theorem nrm_split : ∀ {s : List S}, Nrm s → ∃ j : Nat, ∃ c : List G, s = ds j ++ gs c ∧ Chn c
  | _, .chain hc => ⟨0, _, rfl, hc⟩
  | _, .d h => by
    cases nrm_split h with
    | intro j hj => cases hj with
      | intro c hc => exact ⟨j + 1, c, by rw [hc.1]; rfl, hc.2⟩

/-! ## Lists: the last generator -/

theorem snoc_exists : ∀ (c1 : G) (c' : List G), ∃ c'' : List G, ∃ cm : G, c1 :: c' = c'' ++ [cm]
  | c1, [] => ⟨[], c1, rfl⟩
  | c1, c2 :: c' => by
    cases snoc_exists c2 c' with
    | intro c'' h => cases h with
      | intro cm h => exact ⟨c1 :: c'', cm, by rw [h]; rfl⟩

theorem chn_snoc : ∀ (l : List G) {e a : G}, Chn (l ++ [e]) → cl e a = false → Chn (l ++ [e, a])
  | [], e, a, _, h => Chn.cons e a h (Chn.one a)
  | [_], _, _, .cons _ _ hb _, h => Chn.cons _ _ hb (chn_snoc [] (Chn.one _) h)
  | _ :: b :: l, _, _, .cons _ _ hb hc, h => Chn.cons _ _ hb (chn_snoc (b :: l) hc h)

theorem cons_eq_snoc : ∀ (c : List G) {b e : G}, b :: c = c ++ [e] → e = b
  | [], _, _, h => (List.cons.inj h).1.symm
  | c1 :: c', b, e, h => by
    have h1 := (List.cons.inj h).1
    have h2 : c1 :: c' = c' ++ [e] := (List.cons.inj h).2
    rw [← h1] at h2
    exact cons_eq_snoc c' h2

theorem cl_th_back : ∀ (a : G), cl a.th a = true
  | .x => rfl
  | .y => rfl
  | .z => rfl

theorem gs_app (l m : List G) : gs (l ++ m) = gs l ++ gs m := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (S.g a :: ·) ih

theorem gs_ne_d (c : List G) (s : List S) (e : S.d :: s = gs c) : False := gs_d c s e.symm

/-! ## The centre of `M` -/

/-- `δ^(3m)` commutes with every generator -/
theorem pass_dsG : ∀ (j : Nat) (a : G) (l : List G), MEq (a :: dsG j ++ l) (dsG j ++ thp j a :: l)
  | 0, _, _ => MEq.refl _
  | j + 1, a, l => MEq.trans (pass_d a _) (meq_left [.y, .x] (pass_dsG j a.th l))

theorem lap_commutes (m : Nat) (a : G) : MEq (dsG (3 * m) ++ [a]) (a :: dsG (3 * m)) := by
  have k := pass_dsG (3 * m) a []
  rw [thp3] at k
  exact MEq.symm (meq_of_eq (app_nil _) |>.symm.trans (k.trans (MEq.refl _)))

/-- the normal strings of `g a` and of `a g` -/
theorem central_nf {g : List G} {a : G} (h : MEq (g ++ [a]) (a :: g)) :
    nf (toG (nf g) ++ [a]) = ins a (nf g) := by
  have k : MEq (toG (nf g) ++ [a]) (a :: toG (nf g)) :=
    MEq.trans (meq_right [a] (MEq.symm (meq_toG_nf g))) (MEq.trans h (meq_left [a] (meq_toG_nf g)))
  exact (meq_nf k).trans (by show ins a (nf (toG (nf g))) = _; rw [nf_toG (nrm_nf g)])

/-- **the centre of `M`, with no citation**: a product of positive length commutes with the three generators exactly
when it is `δ^(3k)` with `k ≥ 1` -/
theorem central_iff (g1 : G) (g' : List G) :
    (∀ a : G, MEq (g1 :: g' ++ [a]) (a :: g1 :: g')) ↔ ∃ k : Nat, MEq (g1 :: g') (dsG (3 * (k + 1))) := by
  constructor
  · intro h
    have hn := nrm_nf (g1 :: g')
    cases nrm_split hn with
    | intro j hj => cases hj with
      | intro c hc =>
        have key : ∀ a : G, nf (c ++ [a]) = ins (thp j a) (gs c) := fun a => by
          have k := central_nf (h a)
          rw [hc.1, toG_ds, ins_ds, app_assoc, nf_dsG] at k
          exact ds_cancel j k
        cases c with
        | nil =>
          have k : [S.g G.x] = [S.g (thp j .x)] := key .x
          have k : thp j .x = .x := (S.g_inj (List.cons.inj k).1).symm
          cases thp_x j k with
          | intro m hm =>
            cases m with
            | zero =>
              have e : nf (g1 :: g') = [] := by rw [hc.1, hm]; rfl
              exact (match ins_cons g1 (nf g') with
                | Or.inl ⟨_, e'⟩ => by
                    have e'' : ins g1 (nf g') = [] := e
                    rw [e'] at e''
                    cases e''
                | Or.inr ⟨_, e'⟩ => by
                    have e'' : ins g1 (nf g') = [] := e
                    rw [e'] at e''
                    cases e'')
            | succ k =>
              refine ⟨k, MEq.trans (meq_toG_nf _) (meq_of_eq ?_)⟩
              rw [hc.1, hm, toG_ds]
              exact app_nil _
        | cons c1 c' =>
          cases snoc_exists c1 c' with
          | intro c'' hs => cases hs with
            | intro cm hs =>
              -- the first test, at the last generator of the chain
              have chn1 : Chn (c'' ++ [cm, cm]) := chn_snoc c'' (hs ▸ hc.2) (cl_self cm)
              have k1 := key cm
              rw [hs, app_assoc] at k1
              have k1 : gs (c'' ++ [cm, cm]) = ins (thp j cm) (gs (c'' ++ [cm])) := by
                rw [← nf_chain chn1]; exact k1
              rw [← hs] at k1
              have k1 : gs (c'' ++ [cm, cm]) = insg (cl (thp j cm) c1) (thp j cm) c1 (gs c') := k1
              cases h1 : cl (thp j cm) c1 with
              | true =>
                rw [h1] at k1
                exact (gs_ne_d _ _ k1.symm).elim
              | false =>
                rw [h1] at k1
                have k1 : gs (c'' ++ [cm, cm]) = gs (thp j cm :: c1 :: c') := k1
                have k1 := gs_inj k1
                have k1' : (c1 :: c') ++ [cm] = thp j cm :: (c1 :: c') := by
                  rw [hs, app_assoc, ← hs]; exact k1
                have ecm : cm = thp j cm := cons_eq_snoc (c1 :: c') k1'.symm
                have ec1 : c1 = thp j cm := (List.cons.inj k1').1
                -- the second test, at `θ(cm)`
                have chn2 : Chn (c'' ++ [cm, cm.th]) := chn_snoc c'' (hs ▸ hc.2) (cl_th_self cm)
                have k2 := key cm.th
                have e2 : (c1 :: c') ++ [cm.th] = c'' ++ [cm, cm.th] := by rw [hs, app_assoc]; rfl
                rw [e2, nf_chain chn2] at k2
                have k2 : gs (c'' ++ [cm, cm.th]) = insg (cl (thp j cm.th) c1) (thp j cm.th) c1 (gs c') := k2
                rw [thp_th, ← ecm, ec1.trans ecm.symm, cl_th_back] at k2
                exact (gs_ne_d _ _ k2.symm).elim
  · intro h a
    cases h with
    | intro k hk =>
      exact MEq.trans (meq_right [a] hk) (MEq.trans (lap_commutes (k + 1) a) (meq_left [a] (MEq.symm hk)))

/-- a central product commutes with every product -/
theorem central_all {g : List G} (h : ∀ a : G, MEq (g ++ [a]) (a :: g)) :
    ∀ (l : List G), MEq (g ++ l) (l ++ g)
  | [] => meq_of_eq (app_nil g)
  | a :: l => by
    have k : MEq (g ++ [a] ++ l) (a :: g ++ l) := meq_right l (h a)
    rw [app_assoc] at k
    exact MEq.trans k (meq_left [a] (central_all h l))

/-! ## Corollary `cor:centre`: steps that commute with every word -/

/-- a step `t1 t2 t3 t4 ...` written in front of a word: `[t1 t2 [t3 t4 [... w]]]` -/
noncomputable def front (x y z : Word) : List (G × G) → Word → Word
  | [], w => w
  | p :: t, w => Word.tri (legW x y z p.1) (legW x y z p.2) (front x y z t w)

/-- a step written behind a word: `[[... [w t1 t2] ...] t(2j-1) t(2j)]` -/
noncomputable def behind (x y z : Word) : List (G × G) → Word → Word
  | [], w => w
  | p :: t, w => behind x y z t (Word.tri w (legW x y z p.1) (legW x y z p.2))

/-- the product a step evaluates to, in front of a word or behind it: `t1 t2 t3 t4 ...` -/
def evF : List (G × G) → List G
  | [] => []
  | p :: t => p.1 :: p.2 :: evF t

/-- `k` laps, `3k` steps of the centre `y x` -/
def laps : Nat → List (G × G)
  | 0 => []
  | k + 1 => (.y, .x) :: (.y, .x) :: (.y, .x) :: laps k

theorem evF_laps : ∀ (k : Nat), evF (laps k) = dsG (3 * k)
  | 0 => rfl
  | k + 1 => congrArg (fun l => G.y :: G.x :: G.y :: G.x :: G.y :: G.x :: l) (evF_laps k)

theorem evF_len : ∀ (t : List (G × G)), (evF t).length = 2 * t.length
  | [] => rfl
  | _ :: t => by
    show (evF t).length + 1 + 1 = 2 * (t.length + 1)
    rw [evF_len t]
    rfl

theorem dsG_len : ∀ (j : Nat), (dsG j).length = 2 * j
  | 0 => rfl
  | j + 1 => by
    show (dsG j).length + 1 + 1 = 2 * (j + 1)
    rw [dsG_len j]
    rfl

section
variable {gA gB gC : G} {x y z : Word}

theorem ev_front (F : Frame gA gB gC x y z) (w : Word) :
    ∀ (t : List (G × G)), (ev gA gB gC (front x y z t w)).1 = evF t ++ (ev gA gB gC w).1
  | [] => rfl
  | p :: t => by
    show (ev gA gB gC (legW x y z p.1)).1 ++ (ev gA gB gC (legW x y z p.2)).1
      ++ (ev gA gB gC (front x y z t w)).1 = _
    rw [ev_legW F, ev_legW F, ev_front F w t]
    rfl

theorem ev_behind (F : Frame gA gB gC x y z) :
    ∀ (t : List (G × G)) (w : Word), (ev gA gB gC (behind x y z t w)).1 = (ev gA gB gC w).1 ++ evF t
  | [], w => (app_nil _).symm
  | p :: t, w => by
    show (ev gA gB gC (behind x y z t (Word.tri w (legW x y z p.1) (legW x y z p.2)))).1 = _
    rw [ev_behind F t]
    show (ev gA gB gC w).1 ++ (ev gA gB gC (legW x y z p.1)).1 ++ (ev gA gB gC (legW x y z p.2)).1
      ++ evF t = _
    rw [ev_legW F, ev_legW F]
    show (ev gA gB gC w).1 ++ [p.1] ++ [p.2] ++ evF t = _
    rw [app_assoc, app_assoc]
    rfl

theorem spelled_front {w : Word} (hw : Spelled x y z w) :
    ∀ (t : List (G × G)), Spelled x y z (front x y z t w)
  | [] => hw
  | p :: t => fun Q hl ht =>
      ht _ _ _ (spelled_legW p.1 Q hl ht) (spelled_legW p.2 Q hl ht) (spelled_front hw t Q hl ht)

theorem spelled_behind : ∀ (t : List (G × G)) {w : Word}, Spelled x y z w → Spelled x y z (behind x y z t w)
  | [], _, hw => hw
  | p :: t, _, hw => spelled_behind t (fun Q hl ht =>
      ht _ _ _ (hw Q hl ht) (spelled_legW p.1 Q hl ht) (spelled_legW p.2 Q hl ht))

/-- a step commutes with a word when, in front of it, it is tied to the same step behind it -/
def Commutes (x y z : Word) (t : List (G × G)) (w : Word) : Prop :=
  TTie x y z (front x y z t w) (behind x y z t w)

theorem commutes_iff (F : Frame gA gB gC x y z) (t : List (G × G)) {w : Word} (hw : Spelled x y z w) :
    Commutes x y z t w ↔ MEq (evF t ++ (ev gA gB gC w).1) ((ev gA gB gC w).1 ++ evF t) := by
  have k := free F (spelled_front hw t) (spelled_behind t hw)
  rw [ev_front F, ev_behind F] at k
  exact k

/-- **Corollary `cor:centre`**: a step commutes with every leg, or equally with every written word, exactly when, in
front of every written word, it is tied to `k ≥ 1` laps -/
theorem step_central (F : Frame gA gB gC x y z) (p : G × G) (t : List (G × G)) :
    ((∀ g : G, Commutes x y z (p :: t) (legW x y z g)) →
      ∀ w : Word, Spelled x y z w → Commutes x y z (p :: t) w) ∧
    ((∀ g : G, Commutes x y z (p :: t) (legW x y z g)) ↔
      ∃ k : Nat, ∀ w : Word, Spelled x y z w → TTie x y z (front x y z (p :: t) w) (front x y z (laps (k + 1)) w)) := by
  have legs : (∀ g : G, Commutes x y z (p :: t) (legW x y z g)) ↔
      ∀ a : G, MEq (evF (p :: t) ++ [a]) (a :: evF (p :: t)) := by
    constructor
    · intro h a
      have k := (commutes_iff F (p :: t) (spelled_legW a)).1 (h a)
      rw [ev_legW F] at k
      exact k
    · intro h g
      apply (commutes_iff F (p :: t) (spelled_legW g)).2
      rw [ev_legW F]
      exact h g
  refine ⟨fun h w hw => (commutes_iff F _ hw).2 (central_all (legs.1 h) _),
    Iff.trans legs (Iff.trans (central_iff p.1 (p.2 :: evF t)) ?_)⟩
  constructor
  · intro h
    cases h with
    | intro k hk =>
      refine ⟨k, fun w hw => ev_tie F (spelled_front hw _) (spelled_front hw _) ?_⟩
      rw [ev_front F, ev_front F, evF_laps]
      exact meq_right _ hk
  · intro h
    cases h with
    | intro k hk =>
      refine ⟨k, ?_⟩
      have e := (tie_ev F (hk x (spelled_legW .x))).1
      rw [ev_front F, ev_front F, evF_laps] at e
      exact meq_cancel_right _ e

/-- a step tied to `k` laps in front of a word has `3k` pairs -/
theorem step_central_len (F : Frame gA gB gC x y z) (t : List (G × G)) (k : Nat)
    (h : TTie x y z (front x y z t x) (front x y z (laps k) x)) : t.length = 3 * k := by
  have e := meq_len (meq_cancel_right _ (by
    have e := (tie_ev F h).1
    rw [ev_front F, ev_front F] at e
    exact e))
  rw [evF_len, evF_laps, dsG_len] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) e

end

#print axioms thp_th
#print axioms th3
#print axioms thp3
#print axioms thp_x
#print axioms toG_ds
#print axioms nrm_ds
#print axioms nf_dsG
#print axioms ins_ds
#print axioms ds_cancel
#print axioms nrm_split
#print axioms snoc_exists
#print axioms chn_snoc
#print axioms cons_eq_snoc
#print axioms cl_th_back
#print axioms gs_app
#print axioms gs_ne_d
#print axioms pass_dsG
#print axioms lap_commutes
#print axioms central_nf
#print axioms central_iff
#print axioms central_all
#print axioms evF_laps
#print axioms evF_len
#print axioms dsG_len
#print axioms ev_front
#print axioms ev_behind
#print axioms spelled_front
#print axioms spelled_behind
#print axioms commutes_iff
#print axioms step_central
#print axioms step_central_len

end Tristar3.Bridge
