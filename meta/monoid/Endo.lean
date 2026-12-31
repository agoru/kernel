module

public import Group0

/-!
# Bridge: the endomorphisms of the group of `Q6` modulo the sixth power

**A bridge**: this file is not a kernel file. `G0` is the group of `Group0`: the strings of the letters up to `REq`.

An endomorphism of `G0` is given by three strings `f x`, `f y`, `f z` at which the relations of `G0` hold (`Endo f`).

* `invol`: an element whose square is `1` is `1` or a conjugate of the cube of a letter.
* `central`: an element that commutes with `x^3` is a power of `x`.
* `pair_x`: an involution `B` with `x^3 B x^3 = B x^3 B` is the cube of a letter conjugated by a power of `x^2`.
* `endo_class`: **up to conjugation, every endomorphism of `G0` is the identity, the fifth power, the cube or a
  constant**: `f a` is `k a k⁻¹` at every letter `a`, or `k a^5 k⁻¹` at every letter, or `k a^3 k⁻¹` at every letter,
  or `f` has one value at the three letters. `endo_id`, `endo_five`, `endo_three`, `endo_const`: each of these is an
  endomorphism. `endo_apart`: no two of the first three are equal, whatever the conjugations, and none is a constant.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Lists read from both ends -/

theorem snoc_cases : ∀ (l : List Sy), l = [] ∨ ∃ m t, l = m ++ [t]
  | [] => Or.inl rfl
  | s :: l => by
    cases snoc_cases l with
    | inl h => exact Or.inr ⟨[], s, by rw [h]; rfl⟩
    | inr h => cases h with
      | intro m h => cases h with
        | intro t h => exact Or.inr ⟨s :: m, t, by rw [h]; rfl⟩

theorem lenS_app : ∀ (a b : List Sy), (a ++ b).length = a.length + b.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [lenS_app a b, Nat.add_right_comm]

theorem snoc_nil : ∀ {m : List Sy} {t : Sy}, m ++ [t] = [] → False
  | [], _, h => nomatch h
  | _ :: _, _, h => nomatch h

theorem snoc_inj : ∀ {m m' : List Sy} {t t' : Sy}, m ++ [t] = m' ++ [t'] → m = m' ∧ t = t'
  | [], [], _, _, h => by injection h with h; exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by
    injection h with _ h
    exact (snoc_nil h.symm).elim
  | _ :: _, [], _, _, h => by
    injection h with _ h
    exact (snoc_nil h).elim
  | s :: m, s' :: m', _, _, h => by
    injection h with h1 h2
    have k := snoc_inj h2
    exact ⟨by rw [h1, k.1], k.2⟩

theorem appS_assoc : ∀ (a b c : List Sy), a ++ b ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | s :: a, b, c => congrArg (s :: ·) (appS_assoc a b c)

theorem iv_app : ∀ (a b : List Sy), iv (a ++ b) = iv b ++ iv a
  | [], b => by
    show iv b = iv b ++ []
    exact (appS_nil (iv b)).symm
  | (a, e) :: h, b => by
    show iv (h ++ b) ++ [(a, !e)] = iv b ++ (iv h ++ [(a, !e)])
    rw [iv_app h b, appS_assoc]
where
  appS_nil : ∀ (l : List Sy), l ++ [] = l
    | [] => rfl
    | s :: l => congrArg (s :: ·) (appS_nil l)

theorem rd_app_l : ∀ (h : List Sy) {k : List Sy}, rd (h ++ k) = true → rd h = true
  | [], _, _ => rfl
  | [(_, _)], _, _ => rfl
  | (a, e) :: (b, f) :: h, k, H => by
    have q : hd a ((b, f) :: (h ++ k)) = true := rd_hd (e := e) H
    have q' : hd a ((b, f) :: h) = true := q
    exact rd_cons q' (rd_app_l ((b, f) :: h) (rd_tl H))

theorem lenS_mp (p : Pm) : ∀ (h : List Sy), (mp p h).length = h.length
  | [] => rfl
  | _ :: h => congrArg (· + 1) (lenS_mp p h)

theorem lenS_iv : ∀ (h : List Sy), (iv h).length = h.length
  | [] => rfl
  | (a, e) :: h => by
    show (iv h ++ [(a, !e)]).length = h.length + 1
    rw [lenS_app, lenS_iv h]
    rfl

/-- a list that a permutation of order two carries to its inverse is a half and the inverse of its image -/
theorem halves (q : Pm) (hq : Pm.comp q q = .e) : ∀ (n : Nat) (h : List Sy), h.length ≤ n → mp q h = iv h →
    ∃ k, h = k ++ iv (mp q k)
  | _, [], _, _ => ⟨[], rfl⟩
  | 0, _ :: _, hn, _ => absurd hn (Nat.not_succ_le_zero _)
  | n + 1, (a, e) :: l, hn, H => by
    cases snoc_cases l with
    | inl hl =>
      rw [hl] at H
      injection H with H _
      injection H with _ H
      cases e <;> cases H
    | inr hl => cases hl with
      | intro m hl => cases hl with
        | intro t hl =>
          rw [hl] at H
          have e1 : iv ((a, e) :: (m ++ [t])) = (t.1, !t.2) :: (iv m ++ [(a, !e)]) := by
            show iv (m ++ [t]) ++ [(a, !e)] = _
            rw [iv_app]
            rfl
          have e2 : mp q ((a, e) :: (m ++ [t])) = (q.ap a, e) :: (mp q m ++ [(q.ap t.1, t.2)]) := by
            show (q.ap a, e) :: mp q (m ++ [t]) = _
            rw [mp_app]
            rfl
          rw [e1, e2] at H
          injection H with H1 H2
          have H3 := snoc_inj H2
          have ln : m.length ≤ n := by
            rw [hl] at hn
            have hn' : (m ++ [t]).length ≤ n := Nat.le_of_succ_le_succ hn
            rw [lenS_app] at hn'
            exact Nat.le_of_succ_le hn'
          cases halves q hq n m ln H3.1 with
          | intro k hk =>
            refine ⟨(a, e) :: k, ?_⟩
            show (a, e) :: l = (a, e) :: (k ++ (iv (mp q k) ++ [(q.ap a, !e)]))
            rw [hl, ← appS_assoc, ← hk]
            injection H1 with H4 H5
            have t1 : t = (q.ap a, !e) := by
              cases t with
              | mk t1 t2 =>
                have H4' : q.ap a = t1 := H4
                have H5' : e = !t2 := H5
                rw [H4', H5', not_not]
            rw [t1]

theorem pm_sq {q : Pm} (h : Pm.comp q q = .e) : q = .e ∨ ∃ c, q = tau c := by
  cases q
  · exact Or.inl rfl
  · exact Or.inr ⟨.x, rfl⟩
  · exact Or.inr ⟨.y, rfl⟩
  · exact Or.inr ⟨.z, rfl⟩
  · cases h
  · cases h

/-- an element from a list alone -/
def lE (h : List Sy) (H : rd h = true) : El := ⟨h, .e, H⟩

/-- the cube of a letter as an element -/
def tE (c : G) : El := ⟨[], tau c, rfl⟩

/-- an element whose square is `1`, other than `1`: a half `k`, and the cube of a letter `c`, the list being `k` and
the inverse of the image of `k` by the twist at `c` -/
theorem invol {g : El} (hg : E0.mul g g = E0.one) : g = E0.one ∨
    ∃ (k : List Sy) (c : G) (H : rd k = true), g.q = tau c ∧ g.h = k ++ iv (mp (tau c) k) ∧
      g = E0.cj (lE k H) (tE c) := by
  have h1 : ml g.h (mp g.q g.h) = [] := congrArg El.h hg
  have h2 : Pm.comp g.q g.q = .e := congrArg El.q hg
  have h3 : mp g.q g.h = iv g.h := by
    have k := congrArg (ml (iv g.h)) h1
    rw [← ml_assoc _ g.ok (rd_mp _ g.ok), ml_iv_self g.ok, ml_nil (rd_iv g.ok)] at k
    exact k
  cases halves g.q h2 _ g.h (Nat.le_refl _) h3 with
  | intro k hk =>
    have ok := g.ok
    cases pm_sq h2 with
    | inl hq =>
      refine Or.inl ?_
      rw [hq, mp_e] at hk
      rw [hk] at ok
      have p := ml_rd k ok
      rw [ml_self_iv (rd_app_l k ok)] at p
      exact El.ext (hk.trans p.symm) hq
    | inr hq => cases hq with
      | intro c hq =>
        refine Or.inr ?_
        rw [hq] at hk
        rw [hk] at ok
        refine ⟨k, c, rd_app_l k ok, hq, hk, El.ext ?_ ?_⟩
        · rw [hk]
          show _ = ml k (mp .e (ml [] (mp (tau c) (ml (mp .e (iv k)) (mp .e [])))))
          rw [mp_e, mp_e]
          show _ = ml k (mp (tau c) (ml (iv k) []))
          rw [ml_nil (rd_iv (rd_app_l k ok)), mp_iv]
          exact (ml_rd k ok).symm
        · rw [hq]
          cases c <;> rfl

/-! ## The centralizer of `x^3`, and the involutions beside it -/

theorem fix_x {k : List Sy} (H : rd k = true) (h : mp .tx k = k) : k = [] ∨ ∃ e, k = [(.x, e)] := by
  have one : ∀ {a : G}, Pm.tx.ap a = a → a = .x := by
    intro a h
    cases a <;> cases h <;> rfl
  cases k with
  | nil => exact Or.inl rfl
  | cons s r => cases s with
    | mk a e =>
      injection h with h1 h2
      injection h1 with h1
      have ha := one h1
      cases r with
      | nil => exact Or.inr ⟨e, by rw [ha]⟩
      | cons s r => cases s with
        | mk b f =>
          injection h2 with h3 _
          injection h3 with h3
          rw [ha, one h3] at H
          cases H

/-- an element that commutes with `x^3` is a power of `x` -/
theorem central {g : El} (hg : E0.mul g (tE .x) = E0.mul (tE .x) g) :
    (g.h = [] ∨ ∃ e, g.h = [(.x, e)]) ∧ (g.q = .e ∨ g.q = .tx) := by
  constructor
  · have h : ml g.h [] = mp .tx g.h := congrArg El.h hg
    rw [ml_nil g.ok] at h
    exact fix_x g.ok h.symm
  · have h : Pm.comp g.q .tx = Pm.comp .tx g.q := congrArg El.q hg
    cases h' : g.q <;> rw [h'] at h
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases h
    · cases h
    · cases h
    · cases h

theorem app_len_inj : ∀ {a a' b b' : List Sy}, a ++ b = a' ++ b' → a.length = a'.length → a = a'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, _, h => Nat.noConfusion h
  | _ :: a, _ :: a', _, _, h, hl => by
    injection h with h1 h2
    rw [h1, app_len_inj h2 (Nat.succ.inj hl)]

theorem two_inj : ∀ {m n : Nat}, m + m = n + n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => by rw [Nat.add_right_comm] at h; cases h
  | m + 1, 0, h => by rw [Nat.add_right_comm] at h; cases h
  | m + 1, n + 1, h => by
    have k : (m + m) + 1 + 1 = (n + n) + 1 + 1 := by
      have e : ∀ a : Nat, a + 1 + (a + 1) = (a + a) + 1 + 1 := fun a => congrArg (· + 1) (Nat.add_right_comm a 1 a)
      rw [← e, ← e]
      exact h
    exact congrArg (· + 1) (two_inj (Nat.succ.inj (Nat.succ.inj k)))

theorem two_odd : ∀ {m n : Nat}, m + m = n + n + 1 → False
  | 0, _, h => Nat.noConfusion h
  | m + 1, 0, h => by
    have k : (m + m) + 1 + 1 = 0 + 0 + 1 := (congrArg (· + 1) (Nat.add_right_comm m 1 m)).symm.trans h
    exact Nat.noConfusion (Nat.succ.inj k)
  | m + 1, n + 1, h => by
    have e : ∀ a : Nat, a + 1 + (a + 1) = (a + a) + 1 + 1 := fun a => congrArg (· + 1) (Nat.add_right_comm a 1 a)
    rw [e, e] at h
    exact two_odd (Nat.succ.inj (Nat.succ.inj h))

/-- two reduced lists `P`, `W` of one length: what they share in front is cut from the product of the inverse of `P`
and `W`, and one syllable more goes at the cut when the next two are of one letter. If the product is as long as twice
`m` and so are they, they share their first `m` syllables -/
theorem share : ∀ (P W : List Sy), rd P = true → rd W = true → P.length = W.length → ∀ (m : Nat),
    (ml (iv P) W).length = m + m → m ≤ P.length ∧ ∃ c P' W', P = c ++ P' ∧ W = c ++ W' ∧ P'.length = m
  | [], [], _, _, _, m, hm => by
    have h0 : 0 = m := two_inj (m := 0) hm
    rw [← h0]
    exact ⟨Nat.le_refl _, [], [], [], rfl, rfl, rfl⟩
  | [], _ :: _, _, _, h, _, _ => Nat.noConfusion h
  | _ :: _, [], _, _, h, _, _ => Nat.noConfusion h
  | (a, e) :: P, (b, f) :: W, hP, hW, hl, m, hm => by
    have hl' : P.length = W.length := Nat.succ.inj hl
    have cut : ml (iv ((a, e) :: P)) ((b, f) :: W) = ml (iv P) (psh a (!e) ((b, f) :: W)) := ml_app (iv P) _ _
    cases hab : G.same a b with
    | false =>
      have k1 : hd a ((b, f) :: W) = true := by
        show (!(G.same a b)) = true
        rw [hab]
        rfl
      rw [cut, psh_hd _ k1] at hm
      have k2 : rd (iv P ++ (a, !e) :: (b, f) :: W) = true := rd_join (rd_cons k1 hW) (iv P) (rd_iv hP)
      rw [ml_rd _ k2, lenS_app, lenS_iv] at hm
      have k3 : P.length + (W.length + 1 + 1) = m + m := hm
      rw [← hl'] at k3
      have k4 : (P.length + 1) + (P.length + 1) = m + m := (Nat.add_right_comm P.length 1 (P.length + 1)).trans k3
      have k5 : P.length + 1 = m := two_inj k4
      exact ⟨by rw [← k5]; exact Nat.le_refl _, [], _, _, rfl, rfl, k5⟩
    | true =>
      have hb := G.eq_of_same hab
      rw [← hb] at hW hm cut ⊢
      rw [cut, psh_eq] at hm
      by_cases hef : e = f
      · rw [← hef] at hm hW ⊢
        have k1 : cmb a (!e) e W = W := by cases e <;> rfl
        rw [k1] at hm
        have k := share P W (rd_tl hP) (rd_tl hW) hl' m hm
        refine ⟨Nat.le_succ_of_le k.1, ?_⟩
        cases k.2 with
        | intro c k => cases k with
          | intro P' k => cases k with
            | intro W' k => exact ⟨(a, e) :: c, P', W', by rw [k.1]; rfl, by rw [k.2.1]; rfl, k.2.2⟩
      · have k1 : cmb a (!e) f W = (a, e) :: W := by
          cases e <;> cases f
          · exact (hef rfl).elim
          · rfl
          · rfl
          · exact (hef rfl).elim
        rw [k1] at hm
        have k2 : rd (iv P ++ [(a, e)]) = true := by
          have q : rd ((a, !e) :: P) = true := rd_cons (rd_hd hP) (rd_tl hP)
          have q' := rd_iv q
          change rd (iv P ++ [(a, !(!e))]) = true at q'
          rw [not_not] at q'
          exact q'
        rw [ml_rd _ (rd_join (rd_cons (rd_hd hW) (rd_tl hW)) (iv P) k2), lenS_app, lenS_iv, hl'] at hm
        exact (two_odd hm.symm).elim

/-- an involution `B`, not `1`, with `x^3 B x^3 = B x^3 B` is the cube of a letter conjugated by a power of `x^2` -/
theorem pair_x {B : El} (h2 : E0.mul B B = E0.one) (h1 : B = E0.one → False)
    (h : E0.mul (tE .x) (E0.mul B (tE .x)) = E0.mul B (E0.mul (tE .x) B)) :
    ∃ (k : List Sy) (c : G) (H : rd k = true), (k = [] ∨ ∃ e, k = [(.x, e)]) ∧ B = E0.cj (lE k H) (tE c) := by
  cases invol h2 with
  | inl k => exact (h1 k).elim
  | inr k => cases k with
    | intro k hk => cases hk with
      | intro c hk => cases hk with
        | intro H hk =>
          refine ⟨k, c, H, ?_, hk.2.2⟩
          have e1 : mp .tx (ml B.h []) = ml B.h (mp B.q (ml [] (mp .tx B.h))) := congrArg El.h h
          rw [ml_nil B.ok] at e1
          have e2 : ml (iv B.h) (mp .tx B.h) = mp B.q (mp .tx B.h) := by
            have q := congrArg (ml (iv B.h)) e1
            rw [← ml_assoc _ B.ok (rd_mp _ (rd_ml [] (rd_mp _ B.ok))), ml_iv_self B.ok] at q
            exact q
          have ln : B.h.length = k.length + k.length := by rw [hk.2.1, lenS_app, lenS_iv, lenS_mp]
          have s := share B.h (mp .tx B.h) B.ok (rd_mp _ B.ok) (lenS_mp _ _).symm k.length (by
            rw [e2, lenS_mp, lenS_mp, ln])
          cases s.2 with
          | intro d s => cases s with
            | intro P' s => cases s with
              | intro W' s =>
                have dl : d.length = k.length := by
                  have q := congrArg List.length s.1
                  rw [ln, lenS_app, s.2.2] at q
                  exact (add_cancel_r _ q).symm
                have dk : d = k := app_len_inj (s.1.symm.trans hk.2.1) dl
                have dk' : d = mp .tx k := by
                  have q := s.2.1
                  rw [hk.2.1, mp_app] at q
                  exact app_len_inj q.symm (dl.trans (lenS_mp _ _).symm)
                exact fix_x H (dk'.symm.trans dk)

/-! ## The endomorphisms, on elements -/

/-- three elements at which the relations of `G0` hold -/
def Hom (F : G → El) : Prop :=
  (∀ a b, E0.pr [F b, F a, F a, F a] = E0.pr [F a, F a, F a, F (G.tws a b)]) ∧
    ∀ a, E0.pr [F a, F a, F a, F a, F a, F a] = E0.one

/-- the cube of an element -/
def cube (g : El) : El := E0.pr [g, g, g]

/-- the fifth power of an element -/
def fifthp (g : El) : El := E0.pr [g, g, g, g, g]

/-- one value at the three letters, or a conjugate of the identity, of the fifth power or of the cube -/
def Res (F : G → El) : Prop :=
  (∀ a b, F a = F b) ∨ ∃ K, (∀ a, F a = E0.cj K (lt a)) ∨ (∀ a, F a = E0.cj K (fifthp (lt a))) ∨
    (∀ a, F a = E0.cj K (cube (lt a)))

theorem hom_cj (K : El) {F : G → El} (h : Hom F) : Hom (fun a => E0.cj K (F a)) := by
  constructor
  · intro a b
    have k := congrArg (E0.cj K) (h.1 a b)
    rw [Gp.cj_pr, Gp.cj_pr] at k
    exact k
  · intro a
    have k := congrArg (E0.cj K) (h.2 a)
    rw [Gp.cj_pr, Gp.cj_one] at k
    exact k

theorem cube_cj (K g : El) : cube (E0.cj K g) = E0.cj K (cube g) := (E0.cj_pr K [g, g, g]).symm

theorem res_cj (K : El) {F : G → El} (h : Res (fun a => E0.cj K (F a))) : Res F := by
  have back : ∀ (L : El) {a b : El}, E0.cj K a = E0.cj L b → a = E0.cj (E0.mul (E0.inv K) L) b := by
    intro L a b e
    have k := congrArg (E0.cj (E0.inv K)) e
    rw [Gp.cj_cj, Gp.cj_cj, E0.inv_mul] at k
    rw [← k]
    show a = E0.mul E0.one (E0.mul a (E0.mul (E0.inv E0.one) E0.one))
    rw [E0.one_mul, E0.inv_mul, E0.mul_one]
  cases h with
  | inl h => exact Or.inl (fun a b => E0.cj_inj K (h a b))
  | inr h => cases h with
    | intro L h =>
      refine Or.inr ⟨E0.mul (E0.inv K) L, ?_⟩
      cases h with
      | inl h => exact Or.inl (fun a => back L (h a))
      | inr h => cases h with
        | inl h => exact Or.inr (Or.inl (fun a => back L (h a)))
        | inr h => exact Or.inr (Or.inr (fun a => back L (h a)))

theorem self_cube (g : El) : E0.mul g (cube g) = E0.mul (cube g) g := by
  show E0.pr [g, g, g, g] = E0.mul (E0.pr [g, g, g]) g
  rw [← E0.pr_one g, ← Gp.pr_app, E0.pr_one]
  rfl

/-- the relation at the cube of `F a` -/
theorem rel_c {F : G → El} (h : Hom F) (a b : G) :
    E0.mul (F b) (cube (F a)) = E0.mul (cube (F a)) (F (G.tws a b)) := by
  have k := h.1 a b
  have e : E0.pr [F a, F a, F a, F (G.tws a b)] = E0.mul (E0.pr [F a, F a, F a]) (E0.pr [F (G.tws a b)]) :=
    E0.pr_app [F a, F a, F a] [F (G.tws a b)]
  rw [e, E0.pr_one] at k
  exact k

theorem cube_sq {F : G → El} (h : Hom F) (a : G) : E0.mul (cube (F a)) (cube (F a)) = E0.one :=
  (E0.pr_app [F a, F a, F a] [F a, F a, F a]).symm.trans (h.2 a)

/-- a relation `u t = t v` read at the cubes of `u` and `v` -/
theorem rel_cube {u v t : El} (h : E0.mul u t = E0.mul t v) : E0.mul (cube u) t = E0.mul t (cube v) := by
  have s1 : E0.pr [u, u, u, t] = E0.pr [u, u, t, v] := E0.rp [u, u] [] (u := [u, t]) (v := [t, v]) (by
    show E0.mul u (E0.mul t E0.one) = E0.mul t (E0.mul v E0.one)
    rw [E0.mul_one, E0.mul_one, h])
  have s2 : E0.pr [u, u, t, v] = E0.pr [u, t, v, v] := E0.rp [u] [v] (u := [u, t]) (v := [t, v]) (by
    show E0.mul u (E0.mul t E0.one) = E0.mul t (E0.mul v E0.one)
    rw [E0.mul_one, E0.mul_one, h])
  have s3 : E0.pr [u, t, v, v] = E0.pr [t, v, v, v] := E0.rp [] [v, v] (u := [u, t]) (v := [t, v]) (by
    show E0.mul u (E0.mul t E0.one) = E0.mul t (E0.mul v E0.one)
    rw [E0.mul_one, E0.mul_one, h])
  have e : E0.mul (cube u) t = E0.pr [u, u, u, t] := by
    have k := E0.pr_app [u, u, u] [t]
    rw [E0.pr_one] at k
    exact k.symm
  exact e.trans (s1.trans (s2.trans s3))

/-- the relation solved for its second letter, at an involution `t` -/
theorem solve {u v t : El} (h : E0.mul u t = E0.mul t v) (ht : E0.mul t t = E0.one) : v = E0.mul t (E0.mul u t) := by
  rw [h, ← E0.assoc, ht, E0.one_mul]

/-- where the cubes at `x` and `y` are `x^3` and `y^3` -/
theorem endo1 {F : G → El} (h : Hom F) (hx : cube (F .x) = tE .x) (hy : cube (F .y) = tE .y) :
    (∀ a, F a = lt a) ∨ (∀ a, F a = fifthp (lt a)) ∨ (∀ a, F a = cube (lt a)) := by
  have hc : E0.mul (F .x) (tE .x) = E0.mul (tE .x) (F .x) := by
    have k := self_cube (F .x)
    rw [hx] at k
    exact k
  have hz : F .z = E0.mul (tE .y) (E0.mul (F .x) (tE .y)) := by
    have k := rel_c h .y .x
    rw [hy] at k
    exact solve k rfl
  have hy' : F .y = E0.mul (tE .x) (E0.mul (F .z) (tE .x)) := by
    have k := rel_c h .x .z
    rw [hx] at k
    exact solve k rfl
  have all : ∀ (P : G → El), F .x = P .x → E0.mul (tE .y) (E0.mul (P .x) (tE .y)) = P .z →
      E0.mul (tE .x) (E0.mul (P .z) (tE .x)) = P .y → ∀ a, F a = P a := by
    intro P e1 e2 e3 a
    have ez : F .z = P .z := by rw [hz, e1, e2]
    cases a with
    | x => exact e1
    | y => rw [hy', ez, e3]
    | z => exact ez
  have c := central hc
  cases c.1 with
  | inl c1 => cases c.2 with
    | inl c2 =>
      have e : F .x = E0.one := El.ext c1 c2
      rw [e] at hx
      exact nomatch congrArg El.q hx
    | inr c2 =>
      have e : F .x = cube (lt .x) := El.ext c1 c2
      exact Or.inr (Or.inr (all (fun a => cube (lt a)) e rfl rfl))
  | inr c1 => cases c1 with
    | intro s c1 => cases c.2 with
      | inl c2 =>
        have e : F .x = ⟨[(.x, s)], .e, rfl⟩ := El.ext c1 c2
        rw [e] at hx
        exact nomatch congrArg El.q hx
      | inr c2 =>
        have e : F .x = ⟨[(.x, s)], .tx, rfl⟩ := El.ext c1 c2
        cases s with
        | true => exact Or.inl (all lt e rfl rfl)
        | false => exact Or.inr (Or.inl (all (fun a => fifthp (lt a)) e rfl rfl))

theorem res_of {F : G → El}
    (h : (∀ a, F a = lt a) ∨ (∀ a, F a = fifthp (lt a)) ∨ (∀ a, F a = cube (lt a))) : Res F := by
  have one : ∀ g, E0.cj E0.one g = g := by
    intro g
    show E0.mul E0.one (E0.mul g (E0.mul (E0.inv E0.one) E0.one)) = g
    rw [E0.one_mul, E0.inv_mul, E0.mul_one]
  refine Or.inr ⟨E0.one, ?_⟩
  cases h with
  | inl h => exact Or.inl (fun a => (h a).trans (one _).symm)
  | inr h => cases h with
    | inl h => exact Or.inr (Or.inl (fun a => (h a).trans (one _).symm))
    | inr h => exact Or.inr (Or.inr (fun a => (h a).trans (one _).symm))

theorem braid {F : G → El} (h : Hom F) :
    E0.mul (cube (F .x)) (E0.mul (cube (F .y)) (cube (F .x))) =
      E0.mul (cube (F .y)) (E0.mul (cube (F .x)) (cube (F .y))) := by
  have k1 := solve (rel_cube (rel_c h .x .y)) (cube_sq h .x)
  have k2 := solve (rel_cube (rel_c h .y .x)) (cube_sq h .y)
  exact k1.symm.trans k2

/-- where the cubes at `x` and `y` are equal, the three letters have one value -/
theorem endo_eq {F : G → El} (h : Hom F) (e : cube (F .x) = cube (F .y)) : ∀ a b, F a = F b := by
  have h1 : F .z = F .x := by
    have k := rel_c h .y .x
    rw [← e, self_cube] at k
    exact (E0.cancel_l k).symm
  have h2 : F .z = F .y := by
    have k := rel_c h .x .y
    rw [e, self_cube] at k
    exact (E0.cancel_l k).symm
  have h3 : F .x = F .y := h1.symm.trans h2
  intro a b
  cases a <;> cases b
  · rfl
  · exact h3
  · exact h1.symm
  · exact h3.symm
  · rfl
  · exact h2.symm
  · exact h1
  · exact h2
  · rfl

/-- where the cube at `x` is `x^3` -/
theorem endo2 {F : G → El} (h : Hom F) (hx : cube (F .x) = tE .x) : Res F := by
  have hb := braid h
  have h1 : cube (F .y) = E0.one → False := by
    intro e
    rw [hx, e] at hb
    exact nomatch congrArg El.q hb
  rw [hx] at hb
  cases pair_x (cube_sq h .y) h1 hb with
  | intro k hk => cases hk with
    | intro c hk => cases hk with
      | intro H hk =>
        refine res_cj (E0.inv (lE k H)) ?_
        have h' := hom_cj (E0.inv (lE k H)) h
        have ey : cube (E0.cj (E0.inv (lE k H)) (F .y)) = tE c := by
          have q := E0.cj_back (E0.inv (lE k H)) (tE c)
          rw [Gp.inv_inv] at q
          rw [cube_cj, hk.2]
          exact q
        have ex : cube (E0.cj (E0.inv (lE k H)) (F .x)) = tE .x := by
          rw [cube_cj, hx]
          cases hk.1 with
          | inl hk => cases hk; rfl
          | inr hk => cases hk with
            | intro e hk => cases hk; cases e <;> rfl
        cases c with
        | x => exact Or.inl (endo_eq h' (ex.trans ey.symm))
        | y => exact res_of (endo1 h' ex ey)
        | z =>
          refine res_cj (tE .x) (res_of (endo1 (hom_cj (tE .x) h') ?_ ?_))
          · rw [cube_cj, ex]; rfl
          · rw [cube_cj, ey]; rfl

/-- every triple of elements at which the relations hold -/
theorem endo3 {F : G → El} (h : Hom F) : Res F := by
  cases invol (cube_sq h .x) with
  | inl e =>
    have hb := braid h
    rw [e, E0.one_mul, E0.one_mul, E0.mul_one, cube_sq h .y] at hb
    exact Or.inl (endo_eq h (e.trans hb.symm))
  | inr hk => cases hk with
    | intro k hk => cases hk with
      | intro c hk => cases hk with
        | intro H hk =>
          refine res_cj (E0.inv (lE k H)) ?_
          have h' := hom_cj (E0.inv (lE k H)) h
          have ex : cube (E0.cj (E0.inv (lE k H)) (F .x)) = tE c := by
            have q := E0.cj_back (E0.inv (lE k H)) (tE c)
            rw [Gp.inv_inv] at q
            rw [cube_cj, hk.2.2]
            exact q
          cases c with
          | x => exact endo2 h' ex
          | y =>
            refine res_cj (tE .z) (endo2 (hom_cj (tE .z) h') ?_)
            rw [cube_cj, ex]
            rfl
          | z =>
            refine res_cj (tE .y) (endo2 (hom_cj (tE .y) h') ?_)
            rw [cube_cj, ex]
            rfl

/-! ## The endomorphisms, on strings -/

/-- a string for each letter, put in the letters of a string -/
def sub (f : G → List G) (w : List G) : List G := w.flatMap f

/-- an endomorphism of `G0`: a string for each letter, at which every relation holds -/
def EndoG (f : G → List G) : Prop := ∀ u v : List G, RRel u v → REq (sub f u) (sub f v)

theorem elt_sub (f : G → List G) : ∀ (w : List G), elt (sub f w) = E0.pr (w.map (fun a => elt (f a)))
  | [] => rfl
  | a :: w => by
    show elt (f a ++ sub f w) = E0.mul (elt (f a)) (E0.pr (w.map (fun a => elt (f a))))
    rw [elt_app, elt_sub f w]

/-- an endomorphism carries strings equal in `G0` to strings equal in `G0` -/
theorem endo_req {f : G → List G} (h : EndoG f) {u v : List G} (k : REq u v) : REq (sub f u) (sub f v) := by
  have app : ∀ (a b : List G), sub f (a ++ b) = sub f a ++ sub f b := by
    intro a
    induction a with
    | nil => intro b; rfl
    | cons c a ih =>
      intro b
      show f c ++ sub f (a ++ b) = f c ++ sub f a ++ sub f b
      rw [ih, app_assoc]
  induction k with
  | refl l => exact REq.refl _
  | rel l r k =>
    rw [app, app, app, app]
    exact req_app (REq.refl _) (req_app (h _ _ k) (REq.refl _))
  | symm _ ih => exact REq.symm ih
  | trans _ _ ih ih' => exact REq.trans ih ih'

theorem endo_hom {f : G → List G} : EndoG f ↔ Hom (fun a => elt (f a)) := by
  constructor
  · intro h
    constructor
    · intro a b
      have k := req_elt (h _ _ (RRel.cube a b))
      rw [elt_sub, elt_sub] at k
      exact k
    · intro a
      have k := req_elt (h _ _ (RRel.lap a))
      rw [elt_sub, elt_sub] at k
      exact k
  · intro h u v k
    refine req_iff.2 ?_
    rw [elt_sub, elt_sub]
    cases k with
    | cube a b => exact h.1 a b
    | lap a => exact h.2 a

theorem elt_cj {k k' : List G} (h : REq (k ++ k') []) (w : List G) :
    elt (k ++ (w ++ k')) = E0.cj (elt k) (elt w) := by
  have e : elt k' = E0.inv (elt k) := E0.inv_uniq (by rw [← elt_app, req_elt h]; rfl)
  rw [elt_app, elt_app, e]
  show _ = E0.mul (elt k) (E0.mul (elt w) (E0.mul (E0.inv (elt k)) E0.one))
  rw [E0.mul_one]

/-- **the endomorphisms of `G0`**: up to conjugation, the identity, the fifth power, the cube, or a constant -/
theorem endo_class {f : G → List G} (h : EndoG f) :
    (∀ a b, REq (f a) (f b)) ∨ ∃ k k', REq (k ++ k') [] ∧
      ((∀ a, REq (f a) (k ++ ([a] ++ k'))) ∨ (∀ a, REq (f a) (k ++ ([a, a, a, a, a] ++ k'))) ∨
        (∀ a, REq (f a) (k ++ ([a, a, a] ++ k')))) := by
  cases endo3 (endo_hom.1 h) with
  | inl e => exact Or.inl (fun a b => req_iff.2 (e a b))
  | inr e => cases e with
    | intro K e =>
      have kk : REq (st K ++ st (E0.inv K)) [] := req_iff.2 (by rw [elt_app, elt_st, elt_st, E0.mul_inv]; rfl)
      refine Or.inr ⟨st K, st (E0.inv K), kk, ?_⟩
      have rd : ∀ (w : List G) (g : El), elt w = E0.cj K g → ∀ u, elt u = g → REq w (st K ++ (u ++ st (E0.inv K))) :=
        fun w g e u e' => req_iff.2 (by rw [elt_cj kk, elt_st, e', e])
      cases e with
      | inl e => exact Or.inl (fun a => rd _ _ (e a) [a] (E0.pr_one _))
      | inr e => cases e with
        | inl e => exact Or.inr (Or.inl (fun a => rd _ _ (e a) [a, a, a, a, a] rfl))
        | inr e => exact Or.inr (Or.inr (fun a => rd _ _ (e a) [a, a, a] rfl))

theorem hom_lt : Hom lt := by
  constructor
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a
    cases a <;> rfl

theorem hom_five : Hom (fun a => fifthp (lt a)) := by
  constructor
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a
    cases a <;> rfl

theorem hom_three : Hom (fun a => cube (lt a)) := by
  constructor
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a
    cases a <;> rfl

theorem hom_same {F F' : G → El} (e : ∀ a, F a = F' a) (h : Hom F') : Hom F := by
  constructor
  · intro a b
    rw [e, e, e]
    exact h.1 a b
  · intro a
    rw [e]
    exact h.2 a

/-- each conjugate of the identity is an endomorphism -/
theorem endo_id {k k' : List G} (h : REq (k ++ k') []) : EndoG (fun a => k ++ ([a] ++ k')) :=
  endo_hom.2 (hom_same (fun a => (elt_cj h [a]).trans (congrArg _ (E0.pr_one (lt a)))) (hom_cj (elt k) hom_lt))

/-- each conjugate of the fifth power is an endomorphism -/
theorem endo_five {k k' : List G} (h : REq (k ++ k') []) : EndoG (fun a => k ++ ([a, a, a, a, a] ++ k')) :=
  endo_hom.2 (hom_same (fun a => elt_cj h [a, a, a, a, a]) (hom_cj (elt k) hom_five))

/-- each conjugate of the cube is an endomorphism -/
theorem endo_three {k k' : List G} (h : REq (k ++ k') []) : EndoG (fun a => k ++ ([a, a, a] ++ k')) :=
  endo_hom.2 (hom_same (fun a => elt_cj h [a, a, a]) (hom_cj (elt k) hom_three))

/-- one string whose sixth power is empty in `G0`, at the three letters, is an endomorphism -/
theorem endo_const {w : List G} (h : REq (w ++ (w ++ (w ++ (w ++ (w ++ (w ++ [])))))) []) : EndoG (fun _ => w) := by
  intro u v k
  cases k with
  | cube a b => exact REq.refl _
  | lap a => exact h

/-! ## The three kinds are different -/

theorem req_lz {u v : List G} (h : REq u v) : lz u = lz v := by
  induction h with
  | refl l => rfl
  | rel l r h =>
    rw [lz_app, lz_app, lz_app, lz_app]
    cases h <;> rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem lz_cj {k k' : List G} (h : REq (k ++ k') []) (w : List G) : lz (k ++ (w ++ k')) = lz w := by
  have e := req_lz h
  rw [lz_app] at e
  rw [lz_app, lz_app]
  revert e
  cases lz k <;> cases lz k' <;> cases lz w <;> intro e <;> cases e <;> rfl

/-- the conjugates of the identity, of the fifth power and of the cube are three kinds of endomorphisms, and none is a
constant: at conjugations `k`, `l`, a value at the letter `a` of one kind is not that of another, and two letters have
two values -/
theorem endo_apart {k k' l l' : List G} (h : REq (k ++ k') []) (h' : REq (l ++ l') []) (a : G) :
    (REq (k ++ ([a] ++ k')) (l ++ ([a, a, a, a, a] ++ l')) → False) ∧
    (REq (k ++ ([a] ++ k')) (l ++ ([a, a, a] ++ l')) → False) ∧
    (REq (k ++ ([a, a, a, a, a] ++ k')) (l ++ ([a, a, a] ++ l')) → False) ∧
    (REq (k ++ ([.x] ++ k')) (k ++ ([.y] ++ k')) → False) ∧
    (REq (k ++ ([.x, .x, .x, .x, .x] ++ k')) (k ++ ([.y, .y, .y, .y, .y] ++ k')) → False) ∧
    (REq (k ++ ([.x, .x, .x] ++ k')) (k ++ ([.y, .y, .y] ++ k')) → False) := by
  have two : ∀ {u v : List G}, REq (k ++ (u ++ k')) (k ++ (v ++ k')) → elt u = elt v := by
    intro u v e
    have q := req_elt e
    rw [elt_cj h, elt_cj h] at q
    exact E0.cj_inj _ q
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have q := req_lz e
    rw [lz_cj h, lz_cj h'] at q
    exact nomatch q
  · have q := req_lz e
    rw [lz_cj h, lz_cj h'] at q
    exact nomatch q
  · have q := req_lz e
    rw [lz_cj h, lz_cj h'] at q
    exact nomatch q
  · exact nomatch congrArg El.q (two e)
  · exact nomatch congrArg El.q (two e)
  · exact nomatch congrArg El.q (two e)

#print axioms snoc_cases
#print axioms lenS_app
#print axioms snoc_nil
#print axioms snoc_inj
#print axioms appS_assoc
#print axioms iv_app
#print axioms rd_app_l
#print axioms lenS_mp
#print axioms lenS_iv
#print axioms halves
#print axioms pm_sq
#print axioms invol
#print axioms fix_x
#print axioms central
#print axioms app_len_inj
#print axioms two_inj
#print axioms two_odd
#print axioms share
#print axioms pair_x
#print axioms hom_cj
#print axioms cube_cj
#print axioms res_cj
#print axioms self_cube
#print axioms rel_c
#print axioms cube_sq
#print axioms rel_cube
#print axioms solve
#print axioms endo1
#print axioms res_of
#print axioms braid
#print axioms endo_eq
#print axioms endo2
#print axioms endo3
#print axioms elt_sub
#print axioms endo_req
#print axioms endo_hom
#print axioms elt_cj
#print axioms endo_class
#print axioms hom_lt
#print axioms hom_five
#print axioms hom_three
#print axioms hom_same
#print axioms endo_id
#print axioms endo_five
#print axioms endo_three
#print axioms endo_const
#print axioms req_lz
#print axioms lz_cj
#print axioms endo_apart

end Tristar3.Bridge
