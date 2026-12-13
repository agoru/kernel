module

public import Free3

/-!
# Bridge: the normal strings of `M` and the insertion (Lemma `lem:insert`), cancellation (Corollary `cor:cancel`)

**A bridge**, as `Free3`: Lean's core library and inductive types, facts of the model, no axiom.

**The normal strings.** A string of symbols, each a step of the centre `δ` or a generator, with the steps in front
and the generators after them a chain: no two consecutive generators a writing of `δ` (`Nrm`, `Chn`). The empty
string is the absent chain, the base of the recursion (the identity of `M`, which no evaluation reaches).

**The insertion** of a generator `a` passes the steps in front, turning `a` by `θ` (`x -> y -> z -> x`) at each, since
`a δ = δ θ(a)`; at the chain it closes a writing with the chain's first generator, giving one more step, or continues
(`ins`). `nf` inserts the generators of a string one after another, from the last.

**What is proved** (`lem:insert`):
- (1) `ins_wr`: each writing `a1 a2` of `δ`, inserted `a2` first, puts one more step in front of every normal string.
- (2) `nf_app_step`, `meq_nf`: strings equal in `M` have one `nf`; `nf_toG`: `nf` of a normal string's product is that
  string; `meq_toG_nf`: every string is equal in `M` to the product of its `nf`; so `meq_iff_nf`: two strings are equal
  in `M` exactly when they have one `nf`.
- (3) `ins_inj`: two insertions of one generator into normal strings that give one result were into one string.
- `cor:cancel`: `M` cancels on the left (`meq_cancel_left`) and, through `φ`, on the right (`meq_cancel_right`); so the
  free model cancels at the first, middle and last place of the act (`cancel_first`, `cancel_mid`, `cancel_last`).
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## The turn and the writings -/

/-- `θ`: `x -> y -> z -> x`; `a δ = δ θ(a)` -/
def G.th : G → G
  | .x => .y
  | .y => .z
  | .z => .x

/-- `a b` is a writing of `δ` -/
def cl : G → G → Bool
  | .y, .x => true
  | .x, .z => true
  | .z, .y => true
  | .x, .x => false
  | .x, .y => false
  | .y, .y => false
  | .y, .z => false
  | .z, .z => false
  | .z, .x => false

theorem cl_wr : ∀ {p q : G}, cl p q = true → Wr p q
  | .y, .x, _ => Wr.yx
  | .x, .z, _ => Wr.xz
  | .z, .y, _ => Wr.zy

theorem wr_cl {p q : G} (h : Wr p q) : cl p q = true := by cases h <;> rfl

/-- `θ` carries a writing to a writing -/
theorem cl_th : ∀ {a b : G}, cl a b = true → cl a.th b.th = true
  | .y, .x, _ => rfl
  | .x, .z, _ => rfl
  | .z, .y, _ => rfl

/-- after a writing `a c`, `c θ(a)` is a writing -/
theorem cl_next : ∀ {a c : G}, cl a c = true → cl c a.th = true
  | .y, .x, _ => rfl
  | .x, .z, _ => rfl
  | .z, .y, _ => rfl

/-- two writings `a1 a2` and `a2 c` give `c = θ(a1)` -/
theorem cl_partner : ∀ {a1 a2 c : G}, cl a1 a2 = true → cl a2 c = true → c = a1.th
  | .y, .x, .z, _, _ => rfl
  | .x, .z, .y, _, _ => rfl
  | .z, .y, .x, _, _ => rfl

/-- each generator has one partner -/
theorem cl_unique : ∀ {a c c' : G}, cl a c = true → cl a c' = true → c = c'
  | .y, .x, .x, _, _ => rfl
  | .x, .z, .z, _, _ => rfl
  | .z, .y, .y, _, _ => rfl

/-! ## Normal strings -/

set_option genInjectivity false in
/-- a symbol: a step of the centre, or a generator (the injectivity lemmas, whose generated form uses `propext`, are
not generated; `injection` reads the constructors) -/
inductive S : Type where
  | d : S
  | g : G → S

theorem S.g_inj {a b : G} (h : S.g a = S.g b) : a = b := by injection h

/-- the generators of a chain, as symbols -/
def gs : List G → List S
  | [] => []
  | a :: l => .g a :: gs l

/-- the product of a string of symbols, each step written `yx` -/
def toG : List S → List G
  | [] => []
  | .d :: s => .y :: .x :: toG s
  | .g a :: s => a :: toG s

theorem toG_gs : ∀ (c : List G), toG (gs c) = c
  | [] => rfl
  | a :: c => congrArg (a :: ·) (toG_gs c)

theorem gs_inj : ∀ {c c' : List G}, gs c = gs c' → c = c'
  | [], [], _ => rfl
  | a :: c, a' :: c', h => by
    injection h with h1 h2
    injection h1 with h1
    rw [h1, gs_inj h2]

/-- a chain: no two consecutive generators a writing of `δ` -/
inductive Chn : List G → Prop where
  | nil : Chn []
  | one (a : G) : Chn [a]
  | cons (a b : G) {l : List G} : cl a b = false → Chn (b :: l) → Chn (a :: b :: l)

theorem chn_tail : ∀ {a : G} {l : List G}, Chn (a :: l) → Chn l
  | _, _, .one _ => .nil
  | _, _, .cons _ _ _ h => h

/-- a normal string: steps of the centre in front of a chain -/
inductive Nrm : List S → Prop where
  | chain {c : List G} : Chn c → Nrm (gs c)
  | d {s : List S} : Nrm s → Nrm (.d :: s)

/-! ## The insertion -/

def insg : Bool → G → G → List S → List S
  | true, _, _, s => .d :: s
  | false, a, c, s => .g a :: .g c :: s

/-- the insertion of a generator into a string of symbols -/
def ins : G → List S → List S
  | a, [] => [.g a]
  | a, .d :: s => .d :: ins a.th s
  | a, .g c :: s => insg (cl a c) a c s

/-- the normal string of a string: its generators inserted one after another, from the last -/
def nf : List G → List S
  | [] => []
  | a :: l => ins a (nf l)

theorem ins_chain : ∀ {c : G} {l : List G}, Chn (c :: l) → ins c (gs l) = gs (c :: l)
  | _, _, .one _ => rfl
  | _, _, .cons _ _ h _ => by
    show insg _ _ _ _ = _
    rw [h]
    rfl

theorem nrm_ins : ∀ {s : List S}, Nrm s → ∀ (a : G), Nrm (ins a s)
  | _, .d h, a => Nrm.d (nrm_ins h a.th)
  | _, .chain .nil, a => Nrm.chain (Chn.one a)
  | _, .chain (.one c), a => by
    show Nrm (insg (cl a c) a c [])
    cases h : cl a c
    · exact Nrm.chain (Chn.cons a c h (Chn.one c))
    · exact Nrm.d (Nrm.chain Chn.nil)
  | _, .chain (.cons c b hb hc), a => by
    show Nrm (insg (cl a c) a c (gs (b :: _)))
    cases h : cl a c
    · exact Nrm.chain (Chn.cons a c h (Chn.cons c b hb hc))
    · exact Nrm.d (Nrm.chain hc)

theorem nrm_nf : ∀ (l : List G), Nrm (nf l)
  | [] => Nrm.chain Chn.nil
  | a :: l => nrm_ins (nrm_nf l) a

/-- **Lemma `lem:insert` (1)**: a writing `a1 a2` of `δ`, inserted `a2` first and then `a1`, puts one more step in
front of every normal string -/
theorem ins_wr : ∀ {s : List S}, Nrm s → ∀ {a1 a2 : G}, cl a1 a2 = true → ins a1 (ins a2 s) = .d :: s
  | _, .d h, a1, a2, w => by
    show .d :: ins a1.th (ins a2.th _) = _
    rw [ins_wr h (cl_th w)]
  | _, .chain .nil, a1, a2, w => by
    show insg (cl a1 a2) a1 a2 [] = _
    rw [w]
    rfl
  | _, .chain (c := c1 :: c') hc, a1, a2, w => by
    show ins a1 (insg (cl a2 c1) a2 c1 (gs c')) = _
    cases h : cl a2 c1
    · show insg (cl a1 a2) a1 a2 _ = _
      rw [w]
      rfl
    · show .d :: ins a1.th (gs c') = _
      rw [← cl_partner w h, ins_chain hc]

theorem nf_app_step {p q p' q' : G} (hp : Wr p q) (hq : Wr p' q') :
    ∀ (l r : List G), nf (l ++ p :: q :: r) = nf (l ++ p' :: q' :: r)
  | [], r => by
    show ins p (ins q (nf r)) = ins p' (ins q' (nf r))
    rw [ins_wr (nrm_nf r) (wr_cl hp), ins_wr (nrm_nf r) (wr_cl hq)]
  | a :: l, r => congrArg (ins a) (nf_app_step hp hq l r)

/-- **Lemma `lem:insert` (2)**, first half: strings equal in `M` have one normal string -/
theorem meq_nf {a b : List G} (h : MEq a b) : nf a = nf b := by
  induction h with
  | refl => rfl
  | step s => cases s with
    | mk l r hp hq => exact nf_app_step hp hq l r
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nf_chain : ∀ {c : List G}, Chn c → nf c = gs c
  | _, .nil => rfl
  | _, .one _ => rfl
  | _, .cons a b h hc => by
    show ins a (nf (b :: _)) = _
    rw [nf_chain hc]
    show insg _ _ _ _ = _
    rw [h]
    rfl

/-- **Lemma `lem:insert` (2)**, second half: `nf` of a normal string's product is that string -/
theorem nf_toG : ∀ {s : List S}, Nrm s → nf (toG s) = s
  | _, .chain hc => by rw [toG_gs]; exact nf_chain hc
  | _, .d h => by
    show ins .y (ins .x (nf (toG _))) = _
    rw [nf_toG h]
    exact ins_wr h rfl

/-- a generator passes a step of the centre, turned: `a δ = δ θ(a)` in `M` -/
theorem pass_d : ∀ (a : G) (l : List G), MEq (a :: .y :: .x :: l) (.y :: .x :: a.th :: l)
  | .x, l => MEq.trans (MEq.step (Step.mk [.x] l Wr.yx Wr.zy)) (MEq.step (Step.mk [] (.y :: l) Wr.xz Wr.yx))
  | .y, l => MEq.step (Step.mk [.y] l Wr.yx Wr.xz)
  | .z, l => MEq.step (Step.mk [] (.x :: l) Wr.zy Wr.yx)

theorem ins_meq : ∀ {s : List S}, Nrm s → ∀ (a : G), MEq (a :: toG s) (toG (ins a s))
  | _, .d h, a => MEq.trans (pass_d a _) (meq_left [.y, .x] (ins_meq h a.th))
  | _, .chain .nil, _ => MEq.refl _
  | _, .chain (c := c1 :: c') _, a => by
    show MEq (a :: toG (gs (c1 :: c'))) (toG (insg (cl a c1) a c1 (gs c')))
    rw [toG_gs]
    cases h : cl a c1
    · show MEq _ (a :: c1 :: toG (gs c'))
      rw [toG_gs]
      exact MEq.refl _
    · show MEq _ (.y :: .x :: toG (gs c'))
      rw [toG_gs]
      exact MEq.step (Step.mk [] c' (cl_wr h) Wr.yx)

/-- every string is equal in `M` to the product of its normal string -/
theorem meq_toG_nf : ∀ (l : List G), MEq l (toG (nf l))
  | [] => MEq.refl _
  | a :: l => MEq.trans (meq_left [a] (meq_toG_nf l)) (ins_meq (nrm_nf l) a)

/-- **two strings are equal in `M` exactly when they have one normal string** -/
theorem meq_iff_nf {a b : List G} : MEq a b ↔ nf a = nf b :=
  ⟨meq_nf, fun h => MEq.trans (meq_toG_nf a) (h ▸ MEq.symm (meq_toG_nf b))⟩

/-! ## (3) The insertion is injective on normal strings -/

theorem ins_cons : ∀ (a : G) (s : List S), (∃ t, ins a s = .d :: t) ∨ (∃ t, ins a s = .g a :: t)
  | a, [] => Or.inr ⟨[], rfl⟩
  | a, .d :: s => Or.inl ⟨ins a.th s, rfl⟩
  | a, .g c :: s => by
    show (∃ t, insg (cl a c) a c s = _) ∨ (∃ t, insg (cl a c) a c s = _)
    cases cl a c
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

/-- an insertion that gives generators only gives the inserted generator first -/
theorem ins_gs {b : G} {s : List S} {m : List G} (h : ins b s = gs m) : ∃ m', m = b :: m' := by
  cases ins_cons b s with
  | inl e => cases e with
    | intro t e => rw [e] at h; cases m with
      | nil => cases h
      | cons _ _ => cases h
  | inr e => cases e with
    | intro t e => rw [e] at h; cases m with
      | nil => cases h
      | cons c m' => injection h with h1; injection h1 with h1; exact ⟨m', by rw [h1]⟩

/-- a step in front and a chain that closes on the inserted generator give different results -/
theorem ins_mixed {a c1 : G} {c'' : List G} {s : List S} (hc : Chn (c1 :: c'')) (w : cl a c1 = true)
    (h : ins a.th s = gs c'') : False := by
  cases ins_gs h with
  | intro m' e =>
    rw [e] at hc
    cases hc with
    | cons _ _ hf _ => rw [cl_next w] at hf; cases hf

/-- **Lemma `lem:insert` (3)**: two insertions of one generator into normal strings that give one result were into
one string -/
theorem ins_inj : ∀ {s s' : List S}, Nrm s → Nrm s' → ∀ {a : G}, ins a s = ins a s' → s = s'
  | _, _, .d h, .d h', a, e => by
    injection e with _ e
    rw [ins_inj h h' e]
  | _, _, .d _, .chain .nil, _, e => by cases e
  | _, _, .d _, .chain (c := c1 :: c'') hc, a, e => by
    have e : Tristar3.Bridge.S.d :: ins a.th _ = insg (cl a c1) a c1 (gs c'') := e
    cases h : cl a c1
    · rw [h] at e; cases e
    · rw [h] at e; injection e with _ e; exact (ins_mixed hc h e).elim
  | _, _, .chain .nil, .d _, _, e => by cases e
  | _, _, .chain (c := c1 :: c'') hc, .d _, a, e => by
    have e : insg (cl a c1) a c1 (gs c'') = Tristar3.Bridge.S.d :: ins a.th _ := e
    cases h : cl a c1
    · rw [h] at e; cases e
    · rw [h] at e; injection e with _ e; exact (ins_mixed hc h e.symm).elim
  | _, _, .chain .nil, .chain .nil, _, _ => rfl
  | _, _, .chain .nil, .chain (c := c1' :: c'') _, a, e => by
    have e : [Tristar3.Bridge.S.g a] = insg (cl a c1') a c1' (gs c'') := e
    cases h : cl a c1' <;> rw [h] at e
    · cases (List.cons.inj e).2
    · cases (List.cons.inj e).1
  | _, _, .chain (c := c1 :: c'') _, .chain .nil, a, e => by
    have e : insg (cl a c1) a c1 (gs c'') = [Tristar3.Bridge.S.g a] := e
    cases h : cl a c1 <;> rw [h] at e
    · cases (List.cons.inj e).2
    · cases (List.cons.inj e).1
  | _, _, .chain (c := c1 :: c2) _, .chain (c := c1' :: c2') _, a, e => by
    have e : insg (cl a c1) a c1 (gs c2) = insg (cl a c1') a c1' (gs c2') := e
    cases h : cl a c1 <;> cases h' : cl a c1' <;> rw [h, h'] at e
    · exact (List.cons.inj e).2
    · cases (List.cons.inj e).1
    · cases (List.cons.inj e).1
    · rw [cl_unique h h']
      exact congrArg (Tristar3.Bridge.S.g c1' :: ·) (List.cons.inj e).2

/-! ## Corollary `cor:cancel` -/

/-- `M` cancels a generator on the left -/
theorem meq_cancel_cons {a : G} {u v : List G} (h : MEq (a :: u) (a :: v)) : MEq u v :=
  meq_iff_nf.2 (ins_inj (nrm_nf u) (nrm_nf v) (meq_iff_nf.1 h))

/-- `M` cancels on the left -/
theorem meq_cancel_left : ∀ (l : List G) {u v : List G}, MEq (l ++ u) (l ++ v) → MEq u v
  | [], _, _, h => h
  | _ :: l, _, _, h => meq_cancel_left l (meq_cancel_cons h)

theorem wr_phi {p q : G} (h : Wr p q) : Wr q.phi p.phi := by cases h <;> constructor

theorem step_phiL {a b : List G} (h : Step a b) : Step (phiL a) (phiL b) := by
  cases h with
  | mk l r hp hq =>
    rw [phiL_app, phiL_app]
    show Step (phiL r ++ [_] ++ [_] ++ phiL l) (phiL r ++ [_] ++ [_] ++ phiL l)
    repeat rw [app_assoc]
    exact Step.mk (phiL r) (phiL l) (wr_phi hp) (wr_phi hq)

/-- `φ` keeps equality in `M` -/
theorem meq_phiL {a b : List G} (h : MEq a b) : MEq (phiL a) (phiL b) := by
  induction h with
  | refl => exact MEq.refl _
  | step s => exact MEq.step (step_phiL s)
  | symm _ ih => exact MEq.symm ih
  | trans _ _ ih1 ih2 => exact MEq.trans ih1 ih2

/-- `M` cancels on the right, through `φ` -/
theorem meq_cancel_right (l : List G) {u v : List G} (h : MEq (u ++ l) (v ++ l)) : MEq u v := by
  have k := meq_phiL h
  rw [phiL_app, phiL_app] at k
  have k := meq_phiL (meq_cancel_left (phiL l) k)
  rw [phiL_phiL, phiL_phiL] at k
  exact k

section
variable {gA gB gC : G} {x y z : Word}

/-- **Corollary `cor:cancel`, the first place**: `[u c w] ~ [u' c w]` gives `u ~ u'`, at written words -/
theorem cancel_first (F : Frame gA gB gC x y z) {u u' c w : Word} (hu : Spelled x y z u) (hu' : Spelled x y z u')
    (h : TTie x y z (Word.tri u c w) (Word.tri u' c w)) : TTie x y z u u' := by
  have k : MEq ((ev gA gB gC u).1 ++ (ev gA gB gC c).1 ++ (ev gA gB gC w).1)
      ((ev gA gB gC u').1 ++ (ev gA gB gC c).1 ++ (ev gA gB gC w).1) := (tie_ev F h).1
  rw [app_assoc, app_assoc] at k
  exact ev_tie F hu hu' (meq_cancel_right _ k)

/-- **Corollary `cor:cancel`, the last place**: `[u c w] ~ [u c w']` gives `w ~ w'`, at written words -/
theorem cancel_last (F : Frame gA gB gC x y z) {u c w w' : Word} (hw : Spelled x y z w) (hw' : Spelled x y z w')
    (h : TTie x y z (Word.tri u c w) (Word.tri u c w')) : TTie x y z w w' :=
  ev_tie F hw hw' (meq_cancel_left _ (tie_ev F h).1)

/-- the cancellation of the middle place: `[u c w] ~ [u c' w]` gives `c ~ c'`, at written words -/
theorem cancel_mid (F : Frame gA gB gC x y z) {u c c' w : Word} (hc : Spelled x y z c) (hc' : Spelled x y z c')
    (h : TTie x y z (Word.tri u c w) (Word.tri u c' w)) : TTie x y z c c' := by
  have k : MEq ((ev gA gB gC u).1 ++ (ev gA gB gC c).1 ++ (ev gA gB gC w).1)
      ((ev gA gB gC u).1 ++ (ev gA gB gC c').1 ++ (ev gA gB gC w).1) := (tie_ev F h).1
  exact ev_tie F hc hc' (meq_cancel_left _ (meq_cancel_right _ k))

end

#print axioms cl_wr
#print axioms wr_cl
#print axioms cl_th
#print axioms cl_next
#print axioms cl_partner
#print axioms cl_unique
#print axioms S.g_inj
#print axioms toG_gs
#print axioms gs_inj
#print axioms chn_tail
#print axioms ins_chain
#print axioms nrm_ins
#print axioms nrm_nf
#print axioms ins_wr
#print axioms nf_app_step
#print axioms meq_nf
#print axioms nf_chain
#print axioms nf_toG
#print axioms pass_d
#print axioms ins_meq
#print axioms meq_toG_nf
#print axioms meq_iff_nf
#print axioms ins_cons
#print axioms ins_gs
#print axioms ins_mixed
#print axioms ins_inj
#print axioms meq_cancel_cons
#print axioms meq_cancel_left
#print axioms wr_phi
#print axioms step_phiL
#print axioms meq_phiL
#print axioms meq_cancel_right
#print axioms cancel_first
#print axioms cancel_last
#print axioms cancel_mid

end Tristar3.Bridge
