module

public import Q6Count

/-!
# Bridge: the dual braid monoid of three strands embeds in `Q6`

**A bridge**: this file is not a kernel file. It reads two monoids given by strings: `M = <x, y, z | yx = xz = zy>`,
the dual braid monoid of three strands, equality in it `MEq` (`Free3`), and `Q6`, equality in it `QEq` (`Q6Model`).

The *merge* sends `x`, `y`, `z` to `xxz`, `yyx`, `zzy` (`mu`, `muL` on strings).

* `mu_eq`: strings equal in `M` have merges equal in `Q6`: the three writings `yx`, `xz`, `zy` go to one element.
* `run_d`, `run_chn`: the reading of `Q6Model` on the merge of a normal string of `M` (`Nrm`, steps of the centre and
  then a chain): a step of the centre leaves the stack empty, and a chain is pushed letter by letter, since a block
  `a a ρ(a)` of a chain is never followed by a block that starts with `ρ(a)`.
* `mu_inj`, `merge_embeds`: **the merge is one to one from `M` into `Q6`**.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-- the letter after `a` in the writing of the centre that starts with `a`: `yx`, `xz`, `zy` -/
def G.rh : G → G := G.sel .z .x .y

/-- the merge of a letter: `x`, `y`, `z` to `xxz`, `yyx`, `zzy` -/
def mu (a : G) : List G := [a, a, a.rh]

/-- the merge of a string, letter by letter -/
def muL : List G → List G
  | [] => []
  | a :: l => mu a ++ muL l

theorem muL_app : ∀ (a b : List G), muL (a ++ b) = muL a ++ muL b
  | [], _ => rfl
  | g :: a, b => by
    show mu g ++ muL (a ++ b) = mu g ++ muL a ++ muL b
    rw [muL_app a b, app_assoc]

theorem muL_len : ∀ (l : List G), (muL l).length = 3 * l.length
  | [] => rfl
  | _ :: l => congrArg (· + 3) (muL_len l)

/-! ## The merge keeps equality -/

/-- `yyx xxz` and `yyy xxx` are equal in `Q6` -/
theorem mu_yx : QEq (muL [.y, .x]) [.y, .y, .y, .x, .x, .x] := qbw [.y, .y] [] .x .z

/-- `xxx zzz` and `yyy xxx` are equal in `Q6` -/
theorem turn_xz : QEq [.x, .x, .x, .z, .z, .z] [.y, .y, .y, .x, .x, .x] :=
  QEq.trans (qbw [] [.z, .z] .x .z) (QEq.trans (qbw [.y] [.z] .x .z) (qbw [.y, .y] [] .x .z))

/-- `zzz yyy` and `xxx zzz` are equal in `Q6` -/
theorem turn_zy : QEq [.z, .z, .z, .y, .y, .y] [.x, .x, .x, .z, .z, .z] :=
  QEq.trans (qbw [] [.y, .y] .z .y) (QEq.trans (qbw [.x] [.y] .z .y) (qbw [.x, .x] [] .z .y))

theorem mu_xz : QEq (muL [.x, .z]) [.y, .y, .y, .x, .x, .x] := QEq.trans (qbw [.x, .x] [] .z .y) turn_xz

theorem mu_zy : QEq (muL [.z, .y]) [.y, .y, .y, .x, .x, .x] :=
  QEq.trans (qbw [.z, .z] [] .y .x) (QEq.trans turn_zy turn_xz)

theorem mu_wr {p q : G} (h : Wr p q) : QEq (muL [p, q]) [.y, .y, .y, .x, .x, .x] := by
  cases h
  · exact mu_yx
  · exact mu_xz
  · exact mu_zy

theorem mu_step {u v : List G} (h : Step u v) : QEq (muL u) (muL v) := by
  cases h with
  | @mk l r p q p' q' hp hq =>
    show QEq (muL (l ++ ([p, q] ++ r))) (muL (l ++ ([p', q'] ++ r)))
    rw [muL_app, muL_app, muL_app, muL_app]
    exact qeq_left _ (qeq_right _ (QEq.trans (mu_wr hp) (QEq.symm (mu_wr hq))))

/-- strings equal in `M` have merges equal in `Q6` -/
theorem mu_eq {u v : List G} (h : MEq u v) : QEq (muL u) (muL v) := by
  induction h with
  | refl l => exact QEq.refl _
  | step h => exact mu_step h
  | symm _ ih => exact QEq.symm ih
  | trans _ _ ih ih' => exact QEq.trans ih ih'

/-! ## The merge of a normal string, read -/

/-- the cube part after a step of the centre: the reading of `yyx xxz` with an empty stack -/
theorem run_d (q : Pm) : ∃ (q' : Pm) (n n' : Nat), ∀ m, run ⟨[], q, m⟩ (muL [.y, .x]) = ⟨[], q', m + n + n'⟩ := by
  cases q
  all_goals exact ⟨_, _, _, fun _ => rfl⟩

/-- the stack that the merge of a chain leaves on a stack `t`, the letters turned by `q` -/
def pus (q : Pm) : List G → List G → List G
  | t, [] => t
  | t, a :: c => pus q (q.ap a.rh :: q.ap a :: q.ap a :: t) c

theorem ap_rh_ne : ∀ (q : Pm) (a : G), G.same (q.ap a.rh) (q.ap a) = false := by
  intro q a
  cases q <;> cases a <;> rfl

theorem ap_chn_ne : ∀ (q : Pm) {a b : G}, cl a b = false → G.same (q.ap b) (q.ap a.rh) = false := by
  intro q a b h
  cases q <;> cases a <;> cases b <;> first | rfl | cases h

theorem tt_no {a : G} : ∀ {t : List G}, (∀ d r, t = d :: r → G.same a d = false) → tt a t = false
  | [], _ => rfl
  | d :: _, h => tt_other (h d _ rfl) _

/-- a block of the merge pushed: no cube closes when the stack does not start with its first letter -/
theorem run_block (q : Pm) (m : Nat) (a : G) {t : List G} (h : ∀ d r, t = d :: r → G.same (q.ap a) d = false) :
    run ⟨t, q, m⟩ (mu a) = ⟨q.ap a.rh :: q.ap a :: q.ap a :: t, q, m⟩ := by
  show step (step (step ⟨t, q, m⟩ a) a) a.rh = _
  rw [step_f (σ := ⟨t, q, m⟩) (tt_no h)]
  have h2 : tt (q.ap a) (q.ap a :: t) = false := by
    cases t with
    | nil => rfl
    | cons d r =>
      show (G.same (q.ap a) (q.ap a) && G.same (q.ap a) d) = false
      rw [h d r rfl]
      cases G.same (q.ap a) (q.ap a) <;> rfl
  rw [step_f (σ := ⟨q.ap a :: t, q, m⟩) h2]
  exact step_f (σ := ⟨q.ap a :: q.ap a :: t, q, m⟩) (tt_other (ap_rh_ne q a) _)

/-- the merge of a chain, read: each block is pushed -/
theorem run_chn (q : Pm) (m : Nat) : ∀ {c : List G}, Chn c → ∀ {t : List G},
    (∀ a l d r, c = a :: l → t = d :: r → G.same (q.ap a) d = false) →
    run ⟨t, q, m⟩ (muL c) = ⟨pus q t c, q, m⟩
  | _, .nil, _, _ => rfl
  | _, .one a, t, h => by
    show run ⟨t, q, m⟩ (mu a ++ []) = _
    rw [app_nil]
    exact run_block q m a (fun d r e => h a [] d r rfl e)
  | _, .cons a b hab hc, t, h => by
    show run ⟨t, q, m⟩ (mu a ++ muL _) = _
    rw [run_app, run_block q m a (fun d r e => h a _ d r rfl e)]
    refine run_chn q m hc (fun a' l d r e e' => ?_)
    injection e with e1 _
    injection e' with e2 _
    rw [← e1, ← e2]
    exact ap_chn_ne q hab

/-- the merge of a chain, read with an empty stack -/
theorem run_chn0 (q : Pm) (m : Nat) {c : List G} (hc : Chn c) : run ⟨[], q, m⟩ (muL c) = ⟨pus q [] c, q, m⟩ :=
  run_chn q m hc (fun _ _ _ _ _ e => nomatch e)

theorem ap_inj : ∀ (q : Pm) {a b : G}, q.ap a = q.ap b → a = b := by
  intro q a b h
  cases q <;> cases a <;> cases b <;> first | rfl | cases h

theorem pus_inj (q : Pm) : ∀ (c c' : List G) {t t' : List G}, c.length = c'.length → pus q t c = pus q t' c' →
    c = c' ∧ t = t'
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, _, h, _ => Nat.noConfusion h
  | a :: c, a' :: c', _, _, hl, h => by
    have k := pus_inj q c c' (Nat.succ.inj hl) h
    injection k.2 with _ k2
    injection k2 with k3 k4
    injection k4 with _ k5
    exact ⟨by rw [ap_inj q k3, k.1], k5⟩

theorem pus_len (q : Pm) : ∀ (c t : List G), (pus q t c).length = 3 * c.length + t.length
  | [], t => (Nat.zero_add _).symm
  | a :: c, t => by
    show (pus q _ c).length = _
    rw [pus_len q c]
    show 3 * c.length + (t.length + 3) = 3 * c.length + 3 + t.length
    rw [Nat.add_assoc, Nat.add_comm 3 t.length]

theorem dr2_len : ∀ (s : List G), (dr2 s).length ≤ s.length
  | [] => Nat.le_refl _
  | [_] => Nat.zero_le _
  | _ :: _ :: _ => Nat.le_succ_of_le (Nat.le_succ _)

theorem step_len (σ : St) (b : G) : (step σ b).s.length ≤ σ.s.length + 1 := by
  cases h : tt (σ.q.ap b) σ.s with
  | true => rw [step_t h]; exact Nat.le_succ_of_le (dr2_len σ.s)
  | false => rw [step_f h]; exact Nat.le_refl _

/-- the stack grows by at most one letter for each letter read -/
theorem run_len : ∀ (w : List G) (σ : St), (run σ w).s.length ≤ σ.s.length + w.length
  | [], _ => Nat.le_refl _
  | b :: w, σ => by
    refine Nat.le_trans (run_len w (step σ b)) ?_
    refine Nat.le_trans (Nat.add_le_add_right (step_len σ b) w.length) ?_
    show σ.s.length + 1 + w.length ≤ σ.s.length + (w.length + 1)
    rw [Nat.add_assoc, Nat.add_comm 1 w.length]
    exact Nat.le_refl _

/-! ## The merge is one to one -/

/-- a step of the centre in front of a normal string leaves a stack shorter than a chain of the same length -/
theorem d_chn (q : Pm) (m : Nat) {s : List S} {c : List G} (hc : Chn c)
    (hl : (toG (.d :: s)).length = c.length)
    (h : run ⟨[], q, m⟩ (muL (toG (.d :: s))) = run ⟨[], q, m⟩ (muL c)) : False := by
  rw [run_chn0 q m hc] at h
  have e : run ⟨[], q, m⟩ (muL (toG (.d :: s))) = run (run ⟨[], q, m⟩ (muL [.y, .x])) (muL (toG s)) :=
    run_app _ (muL [.y, .x]) (muL (toG s))
  cases run_d q with
  | intro q' hn => cases hn with
    | intro n hn => cases hn with
      | intro n' hn =>
        rw [e, hn m] at h
        have k := run_len (muL (toG s)) ⟨[], q', m + n + n'⟩
        rw [h, muL_len] at k
        have k' : (pus q [] c).length ≤ 0 + 3 * (toG s).length := k
        rw [pus_len, Nat.zero_add, ← hl] at k'
        have k'' : 3 * (toG s).length + 6 ≤ 3 * (toG s).length := k'
        exact absurd (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le 5)) _) k'')
          (Nat.not_succ_le_self _)

theorem nrm_inj : ∀ {s : List S}, Nrm s → ∀ {s' : List S}, Nrm s' → ∀ (q : Pm) (m : Nat),
    (toG s).length = (toG s').length → run ⟨[], q, m⟩ (muL (toG s)) = run ⟨[], q, m⟩ (muL (toG s')) → s = s'
  | _, .chain hc, _, .chain hc', q, m, hl, h => by
    rw [toG_gs, toG_gs] at hl
    rw [toG_gs, toG_gs, run_chn0 q m hc,
      run_chn0 q m hc'] at h
    rw [(pus_inj q _ _ hl (st_s h)).1]
  | _, .chain hc, _, .d hs, q, m, hl, h => by
    rw [toG_gs] at hl h
    exact (d_chn q m hc hl.symm h.symm).elim
  | _, .d hs, _, .chain hc, q, m, hl, h => by
    rw [toG_gs] at hl h
    exact (d_chn q m hc hl h).elim
  | _, .d (s := s) hs, _, .d (s := s') hs', q, m, hl, h => by
    have e : ∀ t, run ⟨[], q, m⟩ (muL (toG (.d :: t))) = run (run ⟨[], q, m⟩ (muL [.y, .x])) (muL (toG t)) :=
      fun t => run_app _ (muL [.y, .x]) (muL (toG t))
    cases run_d q with
    | intro q' hn => cases hn with
      | intro n hn => cases hn with
        | intro n' hn =>
          rw [e, e, hn m] at h
          rw [nrm_inj hs hs' q' (m + n + n') (Nat.succ.inj (Nat.succ.inj hl)) h]

theorem mul3_inj : ∀ {a b : Nat}, 3 * a = 3 * b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | _ + 1, _ + 1, h => congrArg (· + 1) (mul3_inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))

/-- strings whose merges are equal in `Q6` are equal in `M` -/
theorem mu_inj {u v : List G} (h : QEq (muL u) (muL v)) : MEq u v := by
  have k : QEq (muL (toG (nf u))) (muL (toG (nf v))) :=
    QEq.trans (QEq.symm (mu_eq (meq_toG_nf u))) (QEq.trans h (mu_eq (meq_toG_nf v)))
  have l := qeq_len k
  rw [muL_len, muL_len] at l
  exact meq_iff_nf.2 (nrm_inj (nrm_nf u) (nrm_nf v) .e 0 (mul3_inj l) (qeq_iff_nf.1 k))

/-- **the dual braid monoid of three strands embeds in `Q6`** by the merge -/
theorem merge_embeds {u v : List G} : QEq (muL u) (muL v) ↔ MEq u v := ⟨mu_inj, mu_eq⟩

#print axioms muL_app
#print axioms muL_len
#print axioms mu_yx
#print axioms turn_xz
#print axioms turn_zy
#print axioms mu_xz
#print axioms mu_zy
#print axioms mu_wr
#print axioms mu_step
#print axioms mu_eq
#print axioms run_d
#print axioms ap_rh_ne
#print axioms ap_chn_ne
#print axioms tt_no
#print axioms run_block
#print axioms run_chn
#print axioms run_chn0
#print axioms ap_inj
#print axioms pus_inj
#print axioms pus_len
#print axioms dr2_len
#print axioms step_len
#print axioms run_len
#print axioms d_chn
#print axioms nrm_inj
#print axioms mul3_inj
#print axioms mu_inj
#print axioms merge_embeds

end Tristar3.Bridge
