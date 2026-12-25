module

public import Q6Count

/-!
# Bridge: the group of `Q6` modulo the sixth power, its elements and their product

**A bridge**: this file is not a kernel file. `G0` is the group of the prelude modulo `L`, the sixth power of a letter:
strings of the letters, with the six cube clauses and `a^6 = 1` (`REq`).

* `Gp`: a group on a type, its laws as equations; `Gp.pr`, the product of a list, so that a relation is used inside a
  product by `Gp.rp`.
* `Sy`: a syllable `(a, e)`, the power `a^2` (`e = false`) or `a^4` (`e = true`), of order three. A list of syllables is
  reduced (`rd`) when no two neighbours have one letter: these are the elements of the free product of three groups of
  order three, `ml` and `iv` their product and inverse (`psh`, one syllable put in front).
* `El`: an element of `G0`, a reduced list `h` with a permutation `q` of the letters: `h` times the product of cubes
  that acts as `q`. `E0`: `El` is a group.
* `elt`: the element of a string; `st`: a string of an element. `req_st`, `req_elt`: **two strings are equal in `G0`
  exactly when they have one element** (`req_iff`), and every element is one of a string (`elt_st`).
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Groups, and products of lists -/

set_option genInjectivity false in
/-- a group on a type: its product, unit and inverse, and its laws -/
structure Gp (α : Type) where
  mul : α → α → α
  one : α
  inv : α → α
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

namespace Gp
variable {α : Type} (g : Gp α)

/-- the product of a list -/
def pr (l : List α) : α := l.foldr g.mul g.one

theorem pr_app : ∀ (l m : List α), g.pr (l ++ m) = g.mul (g.pr l) (g.pr m)
  | [], m => (g.one_mul _).symm
  | a :: l, m => by
    show g.mul a (g.pr (l ++ m)) = g.mul (g.mul a (g.pr l)) (g.pr m)
    rw [pr_app l m, g.assoc]

theorem pr_one (a : α) : g.pr [a] = a := g.mul_one a

/-- a relation used inside a product -/
theorem rp (l r : List α) {u v : List α} (h : g.pr u = g.pr v) : g.pr (l ++ (u ++ r)) = g.pr (l ++ (v ++ r)) := by
  rw [pr_app, pr_app, pr_app, pr_app, h]

theorem cancel_l {a b c : α} (h : g.mul a b = g.mul a c) : b = c := by
  have k := congrArg (g.mul (g.inv a)) h
  rw [← g.assoc, ← g.assoc, g.inv_mul, g.one_mul, g.one_mul] at k
  exact k

theorem cancel_r {a b c : α} (h : g.mul b a = g.mul c a) : b = c := by
  have k := congrArg (fun t => g.mul t (g.inv a)) h
  change g.mul (g.mul b a) (g.inv a) = g.mul (g.mul c a) (g.inv a) at k
  rw [g.assoc, g.assoc, g.mul_inv, g.mul_one, g.mul_one] at k
  exact k

/-- a relation taken out of a product -/
theorem pr_cancel (l r : List α) {u v : List α} (h : g.pr (l ++ (u ++ r)) = g.pr (l ++ (v ++ r))) :
    g.pr u = g.pr v := by
  rw [pr_app, pr_app, pr_app, pr_app] at h
  exact g.cancel_r (g.cancel_l h)

theorem inv_uniq {a b : α} (h : g.mul a b = g.one) : b = g.inv a := g.cancel_l (a := a) (by rw [h, g.mul_inv])

/-- the conjugate `k a k⁻¹` -/
def cj (k a : α) : α := g.pr [k, a, g.inv k]

theorem cj_mul (k a b : α) : g.cj k (g.mul a b) = g.mul (g.cj k a) (g.cj k b) := by
  show g.mul k (g.mul (g.mul a b) (g.mul (g.inv k) g.one)) =
    g.mul (g.mul k (g.mul a (g.mul (g.inv k) g.one))) (g.mul k (g.mul b (g.mul (g.inv k) g.one)))
  rw [g.mul_one, g.assoc, g.assoc, g.assoc, ← g.assoc (g.inv k) k, g.inv_mul, g.one_mul]

theorem cj_one (k : α) : g.cj k g.one = g.one := by
  show g.mul k (g.mul g.one (g.mul (g.inv k) g.one)) = g.one
  rw [g.one_mul, g.mul_one, g.mul_inv]

theorem cj_pr (k : α) : ∀ (l : List α), g.cj k (g.pr l) = g.pr (l.map (g.cj k))
  | [] => g.cj_one k
  | a :: l => by
    show g.cj k (g.mul a (g.pr l)) = g.mul (g.cj k a) (g.pr (l.map (g.cj k)))
    rw [cj_mul, cj_pr k l]

theorem cj_cj (k l a : α) : g.cj k (g.cj l a) = g.cj (g.mul k l) a := by
  have e : g.inv (g.mul k l) = g.mul (g.inv l) (g.inv k) := (g.inv_uniq (by
    rw [g.assoc, ← g.assoc l, g.mul_inv, g.one_mul, g.mul_inv])).symm
  show g.mul k (g.mul (g.mul l (g.mul a (g.mul (g.inv l) g.one))) (g.mul (g.inv k) g.one)) =
    g.mul (g.mul k l) (g.mul a (g.mul (g.inv (g.mul k l)) g.one))
  rw [e, g.mul_one, g.mul_one, g.mul_one, g.assoc, g.assoc, g.assoc]

theorem inv_inv (k : α) : g.inv (g.inv k) = k := (g.inv_uniq (g.inv_mul k)).symm

theorem cj_back (k a : α) : g.cj k (g.cj (g.inv k) a) = a := by
  rw [cj_cj, g.mul_inv]
  show g.mul g.one (g.mul a (g.mul (g.inv g.one) g.one)) = a
  rw [g.one_mul, g.inv_mul, g.mul_one]

theorem cj_inj (k : α) {a b : α} (h : g.cj k a = g.cj k b) : a = b := by
  have e := congrArg (g.cj (g.inv k)) h
  have b' : ∀ c, g.cj (g.inv k) (g.cj k c) = c := fun c => by
    have := g.cj_back (g.inv k) c
    rw [g.inv_inv] at this
    exact this
  rw [b', b'] at e
  exact e

#print axioms pr_app
#print axioms pr_one
#print axioms rp
#print axioms cancel_l
#print axioms cancel_r
#print axioms pr_cancel
#print axioms inv_uniq
#print axioms cj_mul
#print axioms cj_one
#print axioms cj_pr
#print axioms cj_cj
#print axioms inv_inv
#print axioms cj_back
#print axioms cj_inj

end Gp

/-! ## Reduced lists of syllables -/

/-- a syllable: a letter `a` and `false` for `a^2`, `true` for `a^4` -/
abbrev Sy : Type := G × Bool

/-- two syllables of one letter, `(a, e)` and `(a, f)`, in front of `r` -/
def cmb (a : G) : Bool → Bool → List Sy → List Sy
  | true, true, r => (a, false) :: r
  | false, false, r => (a, true) :: r
  | true, false, r => r
  | false, true, r => r

/-- a syllable put in front of a list -/
def psh (a : G) (e : Bool) : List Sy → List Sy
  | [] => [(a, e)]
  | (c, f) :: r => cond (G.same a c) (cmb a e f r) ((a, e) :: (c, f) :: r)

/-- the list does not start with the letter `a` -/
def hd (a : G) : List Sy → Bool
  | [] => true
  | (c, _) :: _ => !(G.same a c)

/-- reduced: no two neighbours of one letter -/
def rd : List Sy → Bool
  | [] => true
  | (a, _) :: r => hd a r && rd r

theorem rd_cons {a : G} {e : Bool} {r : List Sy} (h : hd a r = true) (k : rd r = true) : rd ((a, e) :: r) = true := by
  show (hd a r && rd r) = true
  rw [h, k]
  rfl

theorem rd_hd {a : G} {e : Bool} {r : List Sy} (h : rd ((a, e) :: r) = true) : hd a r = true := and_l h
theorem rd_tl {s : Sy} {r : List Sy} (h : rd (s :: r) = true) : rd r = true := and_r (a := hd s.1 r) h

theorem psh_hd {a : G} (e : Bool) : ∀ {r : List Sy}, hd a r = true → psh a e r = (a, e) :: r
  | [], _ => rfl
  | (c, f) :: r, h => by
    show cond (G.same a c) _ _ = _
    rw [not_t h]
    rfl

theorem psh_eq (a : G) (e f : Bool) (r : List Sy) : psh a e ((a, f) :: r) = cmb a e f r := by
  show cond (G.same a a) _ _ = _
  rw [G.same_self]
  rfl

theorem hd_or : ∀ (a : G) (r : List Sy), hd a r = true ∨ ∃ f r', r = (a, f) :: r'
  | _, [] => Or.inl rfl
  | a, (c, f) :: r => by
    cases h : G.same a c with
    | true => exact Or.inr ⟨f, r, by rw [G.eq_of_same h]⟩
    | false =>
      refine Or.inl ?_
      show (!(G.same a c)) = true
      rw [h]
      rfl

theorem rd_psh (a : G) (e : Bool) {r : List Sy} (h : rd r = true) : rd (psh a e r) = true := by
  cases hd_or a r with
  | inl k => rw [psh_hd e k]; exact rd_cons k h
  | inr k => cases k with
    | intro f k => cases k with
      | intro r' k =>
        rw [k] at h ⊢
        rw [psh_eq]
        cases e <;> cases f
        · exact rd_cons (rd_hd h) (rd_tl h)
        · exact rd_tl h
        · exact rd_tl h
        · exact rd_cons (rd_hd h) (rd_tl h)

/-- two syllables of one letter put in front, one after the other: `a^2 a^2 = a^4`, `a^4 a^4 = a^2` -/
theorem psh_same (a : G) (e : Bool) {r : List Sy} (h : rd r = true) : psh a e (psh a e r) = psh a (!e) r := by
  cases hd_or a r with
  | inl k => rw [psh_hd e k, psh_hd (!e) k, psh_eq]; cases e <;> rfl
  | inr k => cases k with
    | intro f k => cases k with
      | intro r' k =>
        rw [k] at h ⊢
        rw [psh_eq, psh_eq]
        cases e <;> cases f
        · exact psh_eq a false true r'
        · exact psh_hd false (rd_hd h)
        · exact psh_hd true (rd_hd h)
        · exact psh_eq a true false r'

/-- a syllable and its inverse -/
theorem psh_opp (a : G) (e : Bool) {r : List Sy} (h : rd r = true) : psh a (!e) (psh a e r) = r := by
  cases hd_or a r with
  | inl k => rw [psh_hd e k, psh_eq]; cases e <;> rfl
  | inr k => cases k with
    | intro f k => cases k with
      | intro r' k =>
        rw [k] at h ⊢
        rw [psh_eq]
        cases e <;> cases f
        · exact psh_eq a true true r'
        · exact psh_hd true (rd_hd h)
        · exact psh_hd false (rd_hd h)
        · exact psh_eq a false false r'

/-- the product of two lists -/
def ml : List Sy → List Sy → List Sy
  | [], k => k
  | (a, e) :: h, k => psh a e (ml h k)

theorem rd_ml : ∀ (h : List Sy) {k : List Sy}, rd k = true → rd (ml h k) = true
  | [], _, hk => hk
  | (a, e) :: h, _, hk => rd_psh a e (rd_ml h hk)

theorem ml_app : ∀ (h k l : List Sy), ml (h ++ k) l = ml h (ml k l)
  | [], _, _ => rfl
  | (a, e) :: h, k, l => congrArg (psh a e) (ml_app h k l)

theorem ml_psh (a : G) (e : Bool) {h : List Sy} (hh : rd h = true) {k : List Sy} (hk : rd k = true) :
    ml (psh a e h) k = psh a e (ml h k) := by
  cases hd_or a h with
  | inl p => rw [psh_hd e p]; rfl
  | inr p => cases p with
    | intro f p => cases p with
      | intro r p =>
        rw [p] at hh ⊢
        rw [psh_eq]
        have hr := rd_ml r hk
        cases e <;> cases f
        · exact (psh_same a false hr).symm
        · exact (psh_opp a true hr).symm
        · exact (psh_opp a false hr).symm
        · exact (psh_same a true hr).symm

theorem ml_assoc : ∀ (h : List Sy) {k l : List Sy}, rd k = true → rd l = true → ml (ml h k) l = ml h (ml k l)
  | [], _, _, _, _ => rfl
  | (a, e) :: h, k, l, hk, hl => by
    show ml (psh a e (ml h k)) l = psh a e (ml h (ml k l))
    rw [ml_psh a e (rd_ml h hk) hl, ml_assoc h hk hl]

theorem rd_app_r : ∀ (h : List Sy) {k : List Sy}, rd (h ++ k) = true → rd k = true
  | [], _, H => H
  | _ :: h, _, H => rd_app_r h (rd_tl H)

/-- where a reduced list is cut, the product of the two parts is the list -/
theorem ml_rd : ∀ (h : List Sy) {k : List Sy}, rd (h ++ k) = true → ml h k = h ++ k
  | [], _, _ => rfl
  | (a, e) :: h, k, H => by
    show psh a e (ml h k) = (a, e) :: (h ++ k)
    rw [ml_rd h (rd_tl H)]
    exact psh_hd e (rd_hd H)

theorem ml_nil {h : List Sy} (hh : rd h = true) : ml h [] = h := by
  have k := ml_rd h (k := [])
  rw [app_nilS] at k
  exact k hh
where
  app_nilS : ∀ {l : List Sy}, l ++ [] = l
    | [] => rfl
    | _ :: _ => congrArg _ app_nilS

/-- the inverse of a list: its syllables inverted, in the other order -/
def iv : List Sy → List Sy
  | [] => []
  | (a, e) :: h => iv h ++ [(a, !e)]

theorem not_not : ∀ (e : Bool), (!(!e)) = e
  | true => rfl
  | false => rfl

theorem ml_iv_self : ∀ {h : List Sy}, rd h = true → ml (iv h) h = []
  | [], _ => rfl
  | (a, e) :: h, H => by
    show ml (iv h ++ [(a, !e)]) ((a, e) :: h) = []
    rw [ml_app]
    show ml (iv h) (psh a (!e) ((a, e) :: h)) = []
    rw [← psh_hd e (rd_hd H), psh_opp a e (rd_tl H)]
    exact ml_iv_self (rd_tl H)

theorem hd_app {a : G} {s : Sy} : ∀ (k : List Sy) {r : List Sy}, hd a (k ++ [s]) = true → hd a (k ++ s :: r) = true
  | [], _, h => h
  | _ :: _, _, h => h

/-- two reduced lists that share a syllable, joined at it -/
theorem rd_join {s : Sy} {r : List Sy} (hr : rd (s :: r) = true) : ∀ (k : List Sy), rd (k ++ [s]) = true →
    rd (k ++ s :: r) = true
  | [], _ => hr
  | (_, _) :: k, h => rd_cons (hd_app k (rd_hd h)) (rd_join hr k (rd_tl h))

theorem same_symm : ∀ (a b : G), G.same a b = G.same b a := by
  intro a b
  cases a <;> cases b <;> rfl

theorem rd_iv : ∀ {h : List Sy}, rd h = true → rd (iv h) = true
  | [], _ => rfl
  | [(_, _)], _ => rfl
  | (a, e) :: (b, f) :: h, H => by
    show rd (iv h ++ [(b, !f)] ++ [(a, !e)]) = true
    have k : rd (iv h ++ [(b, !f)]) = true := rd_iv (rd_tl H)
    have j : hd b [(a, !e)] = true := by
      show (!(G.same b a)) = true
      rw [same_symm b a]
      exact rd_hd H
    have q : iv h ++ [(b, !f)] ++ [(a, !e)] = iv h ++ (b, !f) :: [(a, !e)] := app_assocS (iv h) _ _
    rw [q]
    exact rd_join (rd_cons j rfl) (iv h) k
where
  app_assocS : ∀ (a b c : List Sy), a ++ b ++ c = a ++ (b ++ c)
    | [], _, _ => rfl
    | s :: a, b, c => congrArg (s :: ·) (app_assocS a b c)

theorem ml_self_iv {h : List Sy} (H : rd h = true) : ml h (iv h) = [] := by
  have gen : ∀ (h k : List Sy), rd k = true → ml h (ml (iv h) k) = k := by
    intro h
    induction h with
    | nil => intro k _; rfl
    | cons s h ih =>
      intro k hk
      show psh s.1 s.2 (ml h (ml (iv h ++ [(s.1, !s.2)]) k)) = k
      rw [ml_app]
      show psh s.1 s.2 (ml h (ml (iv h) (psh s.1 (!s.2) k))) = k
      rw [ih _ (rd_psh _ _ hk)]
      have p := psh_opp s.1 (!s.2) hk
      rw [not_not] at p
      exact p
  have p := gen h [] rfl
  rw [ml_nil (rd_iv H)] at p
  exact p

/-! ## The permutations act on the lists -/

/-- a permutation of the letters read on a list -/
def mp (p : Pm) : List Sy → List Sy
  | [] => []
  | (a, e) :: h => (p.ap a, e) :: mp p h

theorem same_ap : ∀ (p : Pm) (a b : G), G.same (p.ap a) (p.ap b) = G.same a b := by
  intro p a b
  cases p <;> cases a <;> cases b <;> rfl

theorem hd_mp (p : Pm) (a : G) : ∀ (h : List Sy), hd (p.ap a) (mp p h) = hd a h
  | [] => rfl
  | (c, _) :: _ => congrArg (!·) (same_ap p a c)

theorem rd_mp (p : Pm) : ∀ {h : List Sy}, rd h = true → rd (mp p h) = true
  | [], _ => rfl
  | (a, _) :: h, H => rd_cons ((hd_mp p a h).trans (rd_hd H)) (rd_mp p (rd_tl H))

theorem mp_psh (p : Pm) (a : G) (e : Bool) : ∀ (h : List Sy), mp p (psh a e h) = psh (p.ap a) e (mp p h)
  | [] => rfl
  | (c, f) :: r => by
    show mp p (cond (G.same a c) (cmb a e f r) ((a, e) :: (c, f) :: r)) =
      cond (G.same (p.ap a) (p.ap c)) (cmb (p.ap a) e f (mp p r)) ((p.ap a, e) :: (p.ap c, f) :: mp p r)
    rw [same_ap]
    cases G.same a c
    · rfl
    · cases e <;> cases f <;> rfl

theorem mp_ml (p : Pm) : ∀ (h k : List Sy), mp p (ml h k) = ml (mp p h) (mp p k)
  | [], _ => rfl
  | (a, e) :: h, k => by
    show mp p (psh a e (ml h k)) = psh (p.ap a) e (ml (mp p h) (mp p k))
    rw [mp_psh, mp_ml p h k]

theorem mp_comp (p q : Pm) : ∀ (h : List Sy), mp (Pm.comp p q) h = mp p (mp q h)
  | [] => rfl
  | (a, e) :: h => by
    show ((Pm.comp p q).ap a, e) :: mp (Pm.comp p q) h = (p.ap (q.ap a), e) :: mp p (mp q h)
    rw [ap_comp, mp_comp p q h]

theorem mp_e : ∀ (h : List Sy), mp .e h = h
  | [] => rfl
  | s :: h => congrArg (s :: ·) (mp_e h)

theorem mp_app (p : Pm) : ∀ (h k : List Sy), mp p (h ++ k) = mp p h ++ mp p k
  | [], _ => rfl
  | (a, e) :: h, k => congrArg ((p.ap a, e) :: ·) (mp_app p h k)

theorem mp_iv (p : Pm) : ∀ (h : List Sy), mp p (iv h) = iv (mp p h)
  | [] => rfl
  | (a, e) :: h => by
    show mp p (iv h ++ [(a, !e)]) = iv (mp p h) ++ [(p.ap a, !e)]
    rw [mp_app, mp_iv p h]
    rfl

/-- the inverse of a permutation -/
def ip : Pm → Pm
  | .e => .e
  | .tx => .tx
  | .ty => .ty
  | .tz => .tz
  | .tn => .tm
  | .tm => .tn

theorem ip_l : ∀ (p : Pm), Pm.comp (ip p) p = .e := by
  intro p
  cases p <;> rfl

theorem ip_r : ∀ (p : Pm), Pm.comp p (ip p) = .e := by
  intro p
  cases p <;> rfl

theorem comp_assoc : ∀ (p q r : Pm), Pm.comp (Pm.comp p q) r = Pm.comp p (Pm.comp q r) := by
  intro p q r
  cases p <;> cases q <;> cases r <;> rfl

theorem comp_e : ∀ (p : Pm), Pm.comp p .e = p := by
  intro p
  cases p <;> rfl

theorem e_comp : ∀ (p : Pm), Pm.comp .e p = p := by
  intro p
  cases p <;> rfl

/-! ## The group -/

set_option genInjectivity false in
/-- an element of `G0`: a reduced list of syllables, and the permutation of the cubes behind it -/
structure El : Type where
  h : List Sy
  q : Pm
  ok : rd h = true

theorem El.ext : ∀ {g k : El}, g.h = k.h → g.q = k.q → g = k
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

/-- the product -/
def El.mul (g k : El) : El := ⟨ml g.h (mp g.q k.h), Pm.comp g.q k.q, rd_ml _ (rd_mp _ k.ok)⟩

/-- the inverse -/
def El.inv (g : El) : El := ⟨mp (ip g.q) (iv g.h), ip g.q, rd_mp _ (rd_iv g.ok)⟩

/-- the unit -/
def El.one : El := ⟨[], .e, rfl⟩

/-- the group of `Q6` modulo the sixth power -/
def E0 : Gp El where
  mul := El.mul
  one := El.one
  inv := El.inv
  assoc g k l := El.ext (by
    show ml (ml g.h (mp g.q k.h)) (mp (Pm.comp g.q k.q) l.h) = ml g.h (mp g.q (ml k.h (mp k.q l.h)))
    rw [mp_comp, mp_ml, ml_assoc _ (rd_mp _ k.ok) (rd_mp _ (rd_mp _ l.ok))]) (comp_assoc _ _ _)
  one_mul g := El.ext (mp_e g.h) (e_comp g.q)
  mul_one g := El.ext (ml_nil g.ok) (comp_e g.q)
  inv_mul g := El.ext (by
    show ml (mp (ip g.q) (iv g.h)) (mp (ip g.q) g.h) = []
    rw [← mp_ml, ml_iv_self g.ok]
    rfl) (ip_l g.q)
  mul_inv g := El.ext (by
    show ml g.h (mp g.q (mp (ip g.q) (iv g.h))) = []
    rw [← mp_comp, ip_r, mp_e, ml_self_iv g.ok]) (ip_r g.q)

/-! ## Strings, their equality in `G0`, and their elements -/

/-- the relations of `G0`: the cube clause, and the sixth power of a letter with the empty string -/
inductive RRel : List G → List G → Prop where
  | cube (a b : G) : RRel [b, a, a, a] [a, a, a, G.tws a b]
  | lap (a : G) : RRel [a, a, a, a, a, a] []

/-- equality in `G0`: the least congruence on strings that holds the relations -/
inductive REq : List G → List G → Prop where
  | refl (l : List G) : REq l l
  | rel (l r : List G) {u v : List G} : RRel u v → REq (l ++ (u ++ r)) (l ++ (v ++ r))
  | symm {a b : List G} : REq a b → REq b a
  | trans {a b c : List G} : REq a b → REq b c → REq a c

/-- a letter as an element: `a = a^4 a^3` -/
def lt (a : G) : El := ⟨[(a, true)], tau a, rfl⟩

/-- the element of a string -/
def elt (w : List G) : El := E0.pr (w.map lt)

theorem map_app {α β : Type} (f : α → β) : ∀ (u v : List α), (u ++ v).map f = u.map f ++ v.map f
  | [], _ => rfl
  | a :: u, v => congrArg (f a :: ·) (map_app f u v)

theorem elt_app (u v : List G) : elt (u ++ v) = E0.mul (elt u) (elt v) := by
  show E0.pr ((u ++ v).map lt) = _
  rw [map_app, Gp.pr_app]
  rfl

theorem rrel_elt {u v : List G} (h : RRel u v) : elt u = elt v := by
  cases h with
  | cube a b => cases a <;> cases b <;> rfl
  | lap a => cases a <;> rfl

/-- strings equal in `G0` have one element -/
theorem req_elt {u v : List G} (h : REq u v) : elt u = elt v := by
  induction h with
  | refl l => rfl
  | rel l r h => rw [elt_app, elt_app, elt_app, elt_app, rrel_elt h]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- the string of a list of syllables -/
def sh : List Sy → List G
  | [] => []
  | (a, false) :: h => a :: a :: sh h
  | (a, true) :: h => a :: a :: a :: a :: sh h

/-- a string of an element -/
def st (g : El) : List G := sh g.h ++ bw g.q

theorem req_of_eq {a b : List G} (h : a = b) : REq a b := h ▸ REq.refl a

theorem req_app {a a' b b' : List G} (h : REq a a') (k : REq b b') : REq (a ++ b) (a' ++ b') := by
  have left : ∀ (m : List G) {a b : List G}, REq a b → REq (m ++ a) (m ++ b) := by
    intro m a b h
    induction h with
    | refl l => exact REq.refl _
    | @rel l r u v h =>
      have e := REq.rel (m ++ l) r h
      rw [app_assoc, app_assoc] at e
      exact e
    | symm _ ih => exact REq.symm ih
    | trans _ _ ih ih' => exact REq.trans ih ih'
  have right : ∀ (m : List G) {a b : List G}, REq a b → REq (a ++ m) (b ++ m) := by
    intro m a b h
    induction h with
    | refl l => exact REq.refl _
    | @rel l r u v h =>
      have e := REq.rel l (r ++ m) h
      rw [app_assoc, app_assoc, app_assoc, app_assoc]
      exact e
    | symm _ ih => exact REq.symm ih
    | trans _ _ ih ih' => exact REq.trans ih ih'
  exact REq.trans (right b h) (left a' k)

/-- the sixth power of a letter taken off or put in -/
theorem rlap (l r : List G) (a : G) : REq (l ++ (a :: a :: a :: a :: a :: a :: r)) (l ++ r) := REq.rel l r (RRel.lap a)

/-- a cube passed: `aaa b = c aaa`, `c` the twist of `b` by `a` -/
theorem rpass (l r : List G) (a b : G) : REq (l ++ (a :: a :: a :: b :: r)) (l ++ (G.tws a b :: a :: a :: a :: r)) := by
  have h := REq.symm (REq.rel l r (RRel.cube a (G.tws a b)))
  rw [G.tws_tws] at h
  exact h

theorem tau_ap_tws : ∀ (a b : G), (tau a).ap b = G.tws a b := by
  intro a b
  cases a <;> rfl

/-- a cube passed over a list of syllables -/
theorem cube_sh (a : G) : ∀ (h : List Sy) (l r : List G),
    REq (l ++ (a :: a :: a :: (sh h ++ r))) (l ++ (sh (mp (tau a) h) ++ (a :: a :: a :: r)))
  | [], l, r => REq.refl _
  | (b, false) :: h, l, r => by
    have k := cube_sh a h (l ++ [G.tws a b, G.tws a b]) r
    rw [app_assoc, app_assoc] at k
    have p := REq.trans (rpass l (b :: (sh h ++ r)) a b) (REq.trans (by
      have q := rpass (l ++ [G.tws a b]) (sh h ++ r) a b
      rw [app_assoc, app_assoc] at q
      exact q) k)
    show REq _ (l ++ (sh ((((tau a).ap b), false) :: mp (tau a) h) ++ (a :: a :: a :: r)))
    rw [tau_ap_tws]
    exact p
  | (b, true) :: h, l, r => by
    have k := cube_sh a h (l ++ [G.tws a b, G.tws a b, G.tws a b, G.tws a b]) r
    rw [app_assoc, app_assoc] at k
    have q1 := rpass (l ++ [G.tws a b]) (b :: b :: (sh h ++ r)) a b
    have q2 := rpass (l ++ [G.tws a b, G.tws a b]) (b :: (sh h ++ r)) a b
    have q3 := rpass (l ++ [G.tws a b, G.tws a b, G.tws a b]) (sh h ++ r) a b
    rw [app_assoc, app_assoc] at q1 q2 q3
    have p := REq.trans (rpass l (b :: b :: b :: (sh h ++ r)) a b) (REq.trans q1 (REq.trans q2 (REq.trans q3 k)))
    show REq _ (l ++ (sh ((((tau a).ap b), true) :: mp (tau a) h) ++ (a :: a :: a :: r)))
    rw [tau_ap_tws]
    exact p

/-- `a^4` in front of the string of a list is the string of `(a, true)` put in front -/
theorem req_psh (a : G) : ∀ (h : List Sy) (r : List G), REq (a :: a :: a :: a :: (sh h ++ r)) (sh (psh a true h) ++ r)
  | [], _ => REq.refl _
  | (c, f) :: h, r => by
    show REq _ (sh (cond (G.same a c) (cmb a true f h) ((a, true) :: (c, f) :: h)) ++ r)
    cases k : G.same a c with
    | false => exact REq.refl _
    | true =>
      have e := G.eq_of_same k
      rw [← e]
      cases f
      · exact rlap [] (sh h ++ r) a
      · exact rlap [] (a :: a :: (sh h ++ r)) a

theorem qeq_req {u v : List G} (h : QEq u v) : REq u v := by
  induction h with
  | refl l => exact REq.refl l
  | step h =>
    cases h with
    | mk l r h =>
      rw [app_assoc, app_assoc]
      cases h with
      | cube a b => exact REq.rel l r (RRel.cube a b)
      | sq a b => exact REq.trans (rlap l r a) (REq.symm (rlap l r b))
  | symm _ ih => exact REq.symm ih
  | trans _ _ ih ih' => exact REq.trans ih ih'

theorem req_x6p : ∀ (n : Nat) (r : List G), REq (x6p n ++ r) r
  | 0, r => REq.refl r
  | n + 1, r => by
    show REq (x6 ++ x6p n ++ r) r
    rw [app_assoc]
    exact REq.trans (rlap [] _ .x) (req_x6p n r)

/-- a letter in front of the string of an element -/
theorem req_letter (a : G) (g : El) : REq (a :: st g) (st (E0.mul (lt a) g)) := by
  have h1 : REq (a :: st g) (a :: a :: a :: a :: (a :: a :: a :: (sh g.h ++ bw g.q))) :=
    REq.symm (rlap [] (a :: st g) a)
  have h2 := cube_sh a g.h [a, a, a, a] (bw g.q)
  have h3 : REq (a :: a :: a :: bw g.q) (bw (Pm.comp (tau a) g.q)) :=
    REq.trans (qeq_req (cc_bw a g.q)) (req_x6p _ _)
  have h4 := req_psh a (mp (tau a) g.h) (bw (Pm.comp (tau a) g.q))
  exact REq.trans h1 (REq.trans h2 (REq.trans
    (req_app (REq.refl [a, a, a, a]) (req_app (REq.refl (sh (mp (tau a) g.h))) h3)) h4))

/-- every string is equal in `G0` to the string of its element -/
theorem req_st : ∀ (w : List G), REq w (st (elt w))
  | [] => REq.refl _
  | a :: w => REq.trans (req_app (REq.refl [a]) (req_st w)) (req_letter a (elt w))

/-- **two strings are equal in `G0` exactly when they have one element** -/
theorem req_iff {u v : List G} : REq u v ↔ elt u = elt v :=
  ⟨req_elt, fun h => REq.trans (req_st u) (h ▸ REq.symm (req_st v))⟩

theorem elt_sh : ∀ (h : List Sy) (r : List G), elt (sh h ++ r) = E0.mul (elt (sh h)) (elt r) := fun h r => elt_app (sh h) r

theorem elt_bw : ∀ (q : Pm), elt (bw q) = ⟨[], q, rfl⟩ := by
  intro q
  cases q <;> rfl

theorem elt_shh : ∀ {h : List Sy} (H : rd h = true), elt (sh h) = ⟨h, .e, H⟩
  | [], _ => rfl
  | (a, e) :: h, H => by
    have k := elt_shh (rd_tl H)
    have p : elt (sh ((a, e) :: h)) = E0.mul ⟨[(a, e)], .e, rfl⟩ (elt (sh h)) := by
      cases e
      · refine (elt_app [a, a] (sh h)).trans (congrArg (E0.mul · _) ?_)
        cases a <;> rfl
      · refine (elt_app [a, a, a, a] (sh h)).trans (congrArg (E0.mul · _) ?_)
        cases a <;> rfl
    rw [p, k]
    refine El.ext ?_ rfl
    show psh a e (mp .e h) = (a, e) :: h
    rw [mp_e, psh_hd e (rd_hd H)]

/-- every element is the element of its string -/
theorem elt_st (g : El) : elt (st g) = g := by
  show elt (sh g.h ++ bw g.q) = g
  rw [elt_sh, elt_shh g.ok, elt_bw]
  exact El.ext (ml_nil g.ok) (e_comp g.q)

#print axioms rd_cons
#print axioms rd_hd
#print axioms rd_tl
#print axioms psh_hd
#print axioms psh_eq
#print axioms hd_or
#print axioms rd_psh
#print axioms psh_same
#print axioms psh_opp
#print axioms rd_ml
#print axioms ml_app
#print axioms ml_psh
#print axioms ml_assoc
#print axioms rd_app_r
#print axioms ml_rd
#print axioms ml_nil
#print axioms not_not
#print axioms ml_iv_self
#print axioms hd_app
#print axioms rd_join
#print axioms same_symm
#print axioms rd_iv
#print axioms ml_self_iv
#print axioms same_ap
#print axioms hd_mp
#print axioms rd_mp
#print axioms mp_psh
#print axioms mp_ml
#print axioms mp_comp
#print axioms mp_e
#print axioms mp_app
#print axioms mp_iv
#print axioms ip_l
#print axioms ip_r
#print axioms comp_assoc
#print axioms comp_e
#print axioms e_comp
#print axioms El.ext
#print axioms map_app
#print axioms elt_app
#print axioms rrel_elt
#print axioms req_elt
#print axioms req_of_eq
#print axioms req_app
#print axioms rlap
#print axioms rpass
#print axioms tau_ap_tws
#print axioms cube_sh
#print axioms req_psh
#print axioms qeq_req
#print axioms req_x6p
#print axioms req_letter
#print axioms req_st
#print axioms req_iff
#print axioms elt_sh
#print axioms elt_bw
#print axioms elt_shh
#print axioms elt_st

end Tristar3.Bridge
