module

public import Quandle

/-!
# Bridge: one invariant decides the ties of the core with the clauses of any involutory quandle

**A bridge**: this file is not a kernel file. `X` is an involutory quandle and `k = 2 j + 1` an odd exponent, as in
`Quandle`. The invariant of a string of letters has three parts.

* `hh`: a reduced word in the free product of the cyclic groups of order `k`, one with a generator `s_a` at each letter
  `a`: a list of syllables `(a, e)`, the `e`-th power of the inverse of `s_a`, with `1 ≤ e < k` and neighbours at
  different letters. A letter `a` in front of a string twists the letters of the syllables by `tw a` and multiplies by
  one more inverse of `s_a` (`act`).
* `PE`: equality in the group of the quandle, with the generators `t_a`, `t_a t_a = 1` and `t_a t_b t_a = t_(tw a b)`,
  which acts on the letters.
* the length.

So `Psi` is equality in the free product extended by the group of the quandle, beside the length. The tie `KD` with no
premise is that equality.

* `psi_of_kd`: tied words have one invariant: a `k`-th power acts as a twist (`acts_kth`), a `2k`-th power as nothing.
* `norm_str`: beside laps, a string is the string of its syllables followed by `k`-th powers.
* `psi_iff`: **two words are tied exactly when the invariant agrees at them**.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
namespace Qn

/-- the syllables: a letter and an exponent -/
abbrev Hy (X : Type) : Type := List (X × Nat)

section
variable {X : Type} (q : Qd X) (j : Nat)

/-- a new syllable in front; at the exponent one the groups are trivial -/
def nw : Nat → X → Hy X → Hy X
  | 0, _, h => h
  | _ + 1, a, h => (a, 1) :: h

/-- one more inverse of `s_a` in front of a reduced word -/
def mulL (a : X) : Hy X → Hy X
  | [] => nw j a []
  | (b, e) :: h => cond (q.same a b) (cond (Nat.beq (e + 1) (kk j)) h ((a, e + 1) :: h)) (nw j a ((b, e) :: h))

/-- the twist of the letters of the syllables -/
def mpH (a : X) : Hy X → Hy X
  | [] => []
  | (b, e) :: h => (q.tw a b, e) :: mpH a h

/-- a letter in front of a string, on the syllables -/
def act (a : X) (h : Hy X) : Hy X := mulL q j a (mpH q a h)

/-- a string in front of another, on the syllables -/
def acts : List X → Hy X → Hy X
  | [], h => h
  | a :: s, h => act q j a (acts s h)

/-- the syllables of a string -/
def hh (s : List X) : Hy X := acts q j s []

/-- equality in the group of the quandle: the least congruence on strings with `t_a t_a = 1`, `t_a t_b t_a = t_(tw a b)` -/
inductive PE : List X → List X → Prop where
  | refl (s : List X) : PE s s
  | sq (l r : List X) (a : X) : PE (l ++ ([a, a] ++ r)) (l ++ r)
  | cj (l r : List X) (a b : X) : PE (l ++ ([a, b, a] ++ r)) (l ++ ([q.tw a b] ++ r))
  | symm {s t : List X} : PE s t → PE t s
  | trans {s t r : List X} : PE s t → PE t r → PE s r

/-- the invariant agrees at two strings: one reduced word, one element of the group of the quandle, one length -/
def Psi (s t : List X) : Prop := hh q j s = hh q j t ∧ PE q s t ∧ s.length = t.length

/-- the head of a reduced word is not at `a` -/
def nh (a : X) : Hy X → Prop
  | [] => True
  | (b, _) :: _ => q.same a b = false

/-- reduced: exponents from one to `k - 1`, neighbours at different letters -/
def Red : Hy X → Prop
  | [] => True
  | (a, e) :: h => ((∃ i, e = i + 1) ∧ e < kk j) ∧ nh q a h ∧ Red h

/-! ## Reduced words: the twists and the products -/

variable {q j}

theorem tw_inj {c a b : X} (h : q.tw c a = q.tw c b) : a = b := by
  have k := congrArg (q.tw c) h
  rw [q.invol, q.invol] at k
  exact k

theorem same_tw (c a b : X) : q.same (q.tw c a) (q.tw c b) = q.same a b := by
  cases h : q.same a b with
  | true => rw [q.same_eq h, q.same_self]
  | false =>
    cases k : q.same (q.tw c a) (q.tw c b) with
    | false => rfl
    | true =>
      rw [tw_inj (q.same_eq k), q.same_self] at h
      exact Bool.noConfusion h

theorem mpH_mpH (a : X) : ∀ h : Hy X, mpH q a (mpH q a h) = h
  | [] => rfl
  | (b, e) :: h => by
    show (q.tw a (q.tw a b), e) :: mpH q a (mpH q a h) = _
    rw [q.invol, mpH_mpH a h]

theorem mpH_tw (a b : X) : ∀ h : Hy X, mpH q (q.tw a b) h = mpH q a (mpH q b (mpH q a h))
  | [] => rfl
  | (c, e) :: h => by
    show (q.tw (q.tw a b) c, e) :: mpH q (q.tw a b) h = (q.tw a (q.tw b (q.tw a c)), e) :: _
    rw [q.dist, mpH_tw a b h]

theorem mpH_nw (c a : X) (h : Hy X) : mpH q c (nw j a h) = nw j (q.tw c a) (mpH q c h) := by
  cases j <;> rfl

theorem mpH_mulL (c a : X) : ∀ h : Hy X, mpH q c (mulL q j a h) = mulL q j (q.tw c a) (mpH q c h)
  | [] => mpH_nw c a []
  | (b, e) :: h => by
    show mpH q c (cond (q.same a b) _ _) = cond (q.same (q.tw c a) (q.tw c b)) _ _
    rw [same_tw]
    cases q.same a b with
    | true =>
      show mpH q c (cond (Nat.beq (e + 1) (kk j)) _ _) = cond (Nat.beq (e + 1) (kk j)) _ _
      cases Nat.beq (e + 1) (kk j) <;> rfl
    | false => exact mpH_nw c a _

theorem nh_mpH (c a : X) : ∀ {h : Hy X}, nh q a h → nh q (q.tw c a) (mpH q c h)
  | [], _ => trivial
  | (b, e) :: h, k => by
    show q.same (q.tw c a) (q.tw c b) = false
    rw [same_tw]
    exact k

theorem red_mpH (c : X) : ∀ {h : Hy X}, Red q j h → Red q j (mpH q c h)
  | [], _ => trivial
  | (_, _) :: _, ⟨e, n, r⟩ => ⟨e, nh_mpH c _ n, red_mpH c r⟩

theorem same_false {a b : X} (h : q.same a b = false) : q.same b a = false := by
  cases k : q.same b a with
  | false => rfl
  | true =>
    rw [q.same_eq k, q.same_self] at h
    exact Bool.noConfusion h

theorem nat_beq : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq n

theorem red_nw (a : X) {h : Hy X} (r : Red q j h) (n : nh q a h) : Red q j (nw j a h) := by
  cases j with
  | zero => exact r
  | succ j => exact ⟨⟨⟨0, rfl⟩, Nat.succ_lt_succ (Nat.succ_le_of_lt (Nat.zero_lt_succ _))⟩, n, r⟩

theorem red_mulL (a : X) : ∀ {h : Hy X}, Red q j h → Red q j (mulL q j a h)
  | [], r => red_nw a r trivial
  | (b, e) :: h, r => by
    show Red q j (cond (q.same a b) (cond (Nat.beq (e + 1) (kk j)) h ((a, e + 1) :: h)) (nw j a ((b, e) :: h)))
    cases s : q.same a b with
    | false => exact red_nw a r s
    | true =>
      obtain ⟨⟨_, l⟩, n, r'⟩ := r
      show Red q j (cond (Nat.beq (e + 1) (kk j)) h ((a, e + 1) :: h))
      cases t : Nat.beq (e + 1) (kk j) with
      | true => exact r'
      | false =>
        refine ⟨⟨⟨e, rfl⟩, Nat.lt_of_le_of_ne l (fun i => ?_)⟩, ?_, r'⟩
        · have i' : e + 1 = kk j := i
          rw [i', nat_beq] at t
          exact Bool.noConfusion t
        · rw [q.same_eq s]
          exact n

theorem red_act (a : X) {h : Hy X} (r : Red q j h) : Red q j (act q j a h) := red_mulL a (red_mpH a r)

theorem red_acts : ∀ (s : List X) {h : Hy X}, Red q j h → Red q j (acts q j s h)
  | [], _, r => r
  | a :: s, _, r => red_act a (red_acts s r)

theorem acts_app : ∀ (s t : List X) (h : Hy X), acts q j (s ++ t) h = acts q j s (acts q j t h)
  | [], _, _ => rfl
  | a :: s, t, h => congrArg (act q j a) (acts_app s t h)

/-! ## A `k`-th power acts as a twist -/

/-- the product by the inverse of `s_a`, `n` times -/
def itL (q : Qd X) (j : Nat) (a : X) : Nat → Hy X → Hy X
  | 0, h => h
  | n + 1, h => mulL q j a (itL q j a n h)

theorem itL_add (a : X) (h : Hy X) (m : Nat) : ∀ n : Nat, itL q j a (n + m) h = itL q j a n (itL q j a m h)
  | 0 => congrArg (itL q j a · h) (Nat.zero_add m)
  | n + 1 => by
    rw [Nat.succ_add]
    exact congrArg (mulL q j a) (itL_add a h m n)

theorem beq_lt {a b : Nat} (h : a < b) : Nat.beq a b = false := by
  cases k : Nat.beq a b with
  | false => rfl
  | true =>
    rw [Nat.eq_of_beq_eq_true k] at h
    exact absurd h (Nat.lt_irrefl b)

/-- in front of a word whose head is not at `a`, the products count the exponent -/
theorem itL_new (a : X) {h : Hy X} (n : nh q a h) : ∀ i : Nat, i + 1 < kk j → itL q j a (i + 1) h = (a, i + 1) :: h
  | 0, l => by
    show mulL q j a h = _
    cases j with
    | zero => exact absurd l (Nat.lt_irrefl 1)
    | succ j =>
      cases h with
      | nil => rfl
      | cons p h =>
        obtain ⟨b, e⟩ := p
        have n' : q.same a b = false := n
        show cond (q.same a b) _ _ = _
        rw [n']
        rfl
  | i + 1, l => by
    show mulL q j a (itL q j a (i + 1) h) = _
    rw [itL_new a n i (Nat.lt_of_succ_lt l)]
    show cond (q.same a a) (cond (Nat.beq (i + 1 + 1) (kk j)) h ((a, i + 1 + 1) :: h)) _ = _
    rw [q.same_self, beq_lt l]
    rfl

theorem itL_k_new (a : X) {h : Hy X} (n : nh q a h) : itL q j a (kk j) h = h := by
  cases j with
  | zero =>
    show mulL q 0 a h = h
    cases h with
    | nil => rfl
    | cons p h =>
      obtain ⟨b, e⟩ := p
      have n' : q.same a b = false := n
      show cond (q.same a b) _ _ = _
      rw [n']
      rfl
  | succ j =>
    have e : kk (j + 1) = (j + 1 + j + 1) + 1 := rfl
    show mulL q (j + 1) a (itL q (j + 1) a (j + 1 + j + 1) h) = h
    rw [itL_new a n (j + 1 + j) (e ▸ Nat.lt_succ_self _)]
    show cond (q.same a a) (cond (Nat.beq (j + 1 + j + 1 + 1) (kk (j + 1))) h _) _ = _
    rw [q.same_self, ← e, nat_beq]
    rfl

/-- `k` products by the inverse of `s_a` keep a reduced word -/
theorem itL_k (a : X) : ∀ {h : Hy X}, Red q j h → itL q j a (kk j) h = h
  | [], _ => itL_k_new a trivial
  | (b, e) :: h, r => by
    cases s : q.same a b with
    | false => exact itL_k_new a s
    | true =>
      obtain ⟨⟨⟨i, ei⟩, l⟩, n, _⟩ := r
      have ab := q.same_eq s
      rw [← ab] at n
      rw [← ab, ei]
      rw [ei] at l
      rw [← itL_new a n i l, ← itL_add, Nat.add_comm, itL_add, itL_k_new a n]

/-- the twist, `n` times -/
def itM (q : Qd X) (a : X) : Nat → Hy X → Hy X
  | 0, h => h
  | n + 1, h => mpH q a (itM q a n h)

theorem mpH_itL (a : X) (h : Hy X) : ∀ n : Nat, mpH q a (itL q j a n h) = itL q j a n (mpH q a h)
  | 0 => rfl
  | n + 1 => by
    show mpH q a (mulL q j a (itL q j a n h)) = _
    rw [mpH_mulL, q.self, mpH_itL a h n]
    rfl

theorem acts_rp (a : X) (h : Hy X) : ∀ n : Nat, acts q j (rp a n) h = itL q j a n (itM q a n h)
  | 0 => rfl
  | n + 1 => by
    show mulL q j a (mpH q a (acts q j (rp a n) h)) = mulL q j a (itL q j a n (mpH q a (itM q a n h)))
    rw [acts_rp a h n, mpH_itL]

theorem itM_two (a : X) (h : Hy X) : ∀ n : Nat, itM q a (n + n) h = h
  | 0 => rfl
  | n + 1 => by
    have e : n + 1 + (n + 1) = (n + n) + 1 + 1 := congrArg (· + 1) (Nat.add_right_comm n 1 n)
    rw [e]
    show mpH q a (mpH q a (itM q a (n + n) h)) = h
    rw [mpH_mpH, itM_two a h n]

/-- a `k`-th power acts as the twist of its letter -/
theorem acts_kth (a : X) {h : Hy X} (r : Red q j h) : acts q j (rp a (kk j)) h = mpH q a h := by
  rw [acts_rp]
  have e : itM q a (kk j) h = mpH q a h := congrArg (mpH q a) (itM_two a h j)
  rw [e, itL_k a (red_mpH a r)]

theorem acts_lap (a : X) {h : Hy X} (r : Red q j h) : acts q j (rp a (kk j + kk j)) h = h := by
  rw [rp_add, acts_app, acts_kth a r, acts_kth a (red_mpH a r), mpH_mpH]

/-- a string undoes another on the reduced words -/
theorem acts_right_inverse : ∀ s : List X, ∃ t, ∀ h : Hy X, Red q j h → acts q j s (acts q j t h) = h
  | [] => ⟨[], fun _ _ => rfl⟩
  | a :: s => by
    obtain ⟨t, k⟩ := acts_right_inverse s
    refine ⟨t ++ rp a (j + j + kk j), fun h r => ?_⟩
    show act q j a (acts q j s (acts q j (t ++ rp a (j + j + kk j)) h)) = h
    rw [acts_app, k _ (red_acts _ r)]
    have e : act q j a (acts q j (rp a (j + j + kk j)) h) = acts q j (a :: rp a (j + j + kk j)) h := rfl
    rw [e, lap_eq, acts_lap a r]

theorem act_inj {a : X} {h h' : Hy X} (r : Red q j h) (r' : Red q j h') (e : act q j a h = act q j a h') : h = h' := by
  have g : ∀ {h : Hy X}, Red q j h → acts q j (rp a (j + j + kk j)) (act q j a h) = h := fun {h} r => by
    have e : acts q j (rp a (j + j + kk j)) (act q j a h) = acts q j (rp a (j + j + kk j) ++ [a]) h := by
      rw [acts_app]
      rfl
    rw [e, lap_eq', acts_lap a r]
  rw [← g r, e, g r']

theorem acts_inj : ∀ (s : List X) {h h' : Hy X}, Red q j h → Red q j h' → acts q j s h = acts q j s h' → h = h'
  | [], _, _, _, _, e => e
  | _ :: s, _, _, r, r', e => acts_inj s r r' (act_inj (red_acts s r) (red_acts s r') e)

/-! ## The group of the quandle -/

theorem pe_of_eq {s t : List X} (h : s = t) : PE q s t := h ▸ .refl s

theorem pe_ctx (l r : List X) {s t : List X} (h : PE q s t) : PE q (l ++ (s ++ r)) (l ++ (t ++ r)) := by
  induction h with
  | refl s => exact .refl _
  | sq l' r' a =>
    have k := PE.sq (q := q) (l ++ l') (r' ++ r) a
    rw [ap_as, ap_as] at k
    rw [ap_as, ap_as, ap_as]
    exact k
  | cj l' r' a b =>
    have k := PE.cj (q := q) (l ++ l') (r' ++ r) a b
    rw [ap_as, ap_as] at k
    rw [ap_as, ap_as, ap_as, ap_as]
    exact k
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

/-- a string backwards: its inverse in the group of the quandle -/
def bk : List X → List X
  | [] => []
  | a :: s => bk s ++ [a]

theorem pe_bkl : ∀ s : List X, PE q (bk s ++ s) []
  | [] => .refl _
  | a :: s => by
    show PE q ((bk s ++ [a]) ++ (a :: s)) []
    rw [ap_as]
    exact .trans (.sq (bk s) s a) (pe_bkl s)

theorem pe_bkr : ∀ s : List X, PE q (s ++ bk s) []
  | [] => .refl _
  | a :: s => by
    have k := pe_ctx [a] [a] (pe_bkr s)
    rw [ap_as] at k
    exact .trans k (.sq [] [] a)

theorem pe_cl {l s t : List X} (h : PE q (l ++ s) (l ++ t)) : PE q s t := by
  have g : ∀ s, PE q (bk l ++ (l ++ s)) s := fun s => by
    have k := pe_ctx [] s (pe_bkl (q := q) l)
    rw [← ap_as]
    exact k
  have k := pe_ctx (bk l) [] h
  rw [ap_nil, ap_nil] at k
  exact .trans (.symm (g s)) (.trans k (g t))

theorem pe_cr {r s t : List X} (h : PE q (s ++ r) (t ++ r)) : PE q s t := by
  have g : ∀ s, PE q ((s ++ r) ++ bk r) s := fun s => by
    have k := pe_ctx s [] (pe_bkr (q := q) r)
    rw [ap_nil, ap_nil, ap_nil] at k
    rw [ap_as]
    exact k
  exact .trans (.symm (g s)) (.trans (pe_ctx [] (bk r) h) (g t))

/-- an even power is the unit of the group of the quandle, an odd one its letter -/
theorem pe_even (a : X) : ∀ n : Nat, PE q (rp a (n + n)) []
  | 0 => .refl _
  | n + 1 => by
    have e : n + 1 + (n + 1) = (n + n) + 1 + 1 := congrArg (· + 1) (Nat.add_right_comm n 1 n)
    rw [e]
    exact .trans (.sq [] _ a) (pe_even a n)

theorem pe_odd (a : X) (n : Nat) : PE q (rp a (kk n)) [a] := by
  have k := pe_ctx [a] [] (pe_even (q := q) a n)
  rw [ap_nil] at k
  exact k

/-! ## Tied words have one invariant -/

/-- the action on every reduced word, the element of the group of the quandle and the length agree -/
def Ag (q : Qd X) (j : Nat) (s t : List X) : Prop :=
  (∀ h : Hy X, Red q j h → acts q j s h = acts q j t h) ∧ PE q s t ∧ s.length = t.length

theorem nat_cl : ∀ (a : Nat) {b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | a + 1, b, c, h => nat_cl a (Nat.succ.inj ((Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))))

theorem nat_cr {a b c : Nat} (h : b + a = c + a) : b = c :=
  nat_cl a ((Nat.add_comm a b).trans (h.trans (Nat.add_comm c a)))

theorem len_app : ∀ (s t : List X), (s ++ t).length = s.length + t.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: s, t => (congrArg (· + 1) (len_app s t)).trans (Nat.succ_add _ _).symm

theorem len_rp (a : X) : ∀ n : Nat, (rp a n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_rp a n)

theorem ag_ctx (l r : List X) {s t : List X} (h : Ag q j s t) : Ag q j (l ++ (s ++ r)) (l ++ (t ++ r)) :=
  ⟨fun g rg => by rw [acts_app, acts_app, acts_app, acts_app, h.1 _ (red_acts r rg)], pe_ctx l r h.2.1, by
    rw [len_app, len_app, len_app, len_app, h.2.2]⟩

/-- the invariant at the clause -/
theorem ag_tab (a b : X) : Ag q j (b :: rp a (kk j)) (rp a (kk j) ++ [q.tw a b]) := by
  refine ⟨fun h r => ?_, ?_, ?_⟩
  · rw [acts_app]
    show act q j b (acts q j (rp a (kk j)) h) = acts q j (rp a (kk j)) (act q j (q.tw a b) h)
    rw [acts_kth a r, acts_kth a (red_act _ r)]
    show mulL q j b (mpH q b (mpH q a h)) = mpH q a (mulL q j (q.tw a b) (mpH q (q.tw a b) h))
    rw [mpH_mulL, q.invol, mpH_tw, mpH_mpH]
  · have k1 := pe_ctx [b] [] (pe_odd (q := q) a j)
    have k2 := pe_ctx [] [q.tw a b] (pe_odd (q := q) a j)
    have k3 := PE.cj (q := q) [a] [] a b
    have k4 := PE.sq (q := q) [] [b, a] a
    rw [ap_nil] at k1
    exact .trans k1 (.trans (.symm k4) (.trans k3 (.symm k2)))
  · rw [len_app, len_rp]
    show (rp a (kk j)).length + 1 = _
    rw [len_rp]
    rfl

theorem ag_lap (a b : X) : Ag q j (rp a (kk j + kk j)) (rp b (kk j + kk j)) :=
  ⟨fun h r => by rw [acts_lap a r, acts_lap b r], .trans (pe_even a _) (.symm (pe_even b _)), by
    rw [len_rp, len_rp]⟩

/-- a common front is cancelled -/
theorem ag_cl {l s t : List X} (g : Ag q j (l ++ s) (l ++ t)) : Ag q j s t := by
  refine ⟨fun h r => ?_, pe_cl g.2.1, ?_⟩
  · have k := g.1 h r
    rw [acts_app, acts_app] at k
    exact acts_inj l (red_acts _ r) (red_acts _ r) k
  · have k := g.2.2
    rw [len_app, len_app] at k
    exact nat_cl _ k

/-- a common back is cancelled -/
theorem ag_cr {r s t : List X} (g : Ag q j (s ++ r) (t ++ r)) : Ag q j s t := by
  refine ⟨fun h rh => ?_, pe_cr g.2.1, ?_⟩
  · obtain ⟨r', hr⟩ := acts_right_inverse (q := q) (j := j) r
    have k := g.1 (acts q j r' h) (red_acts r' rh)
    rw [acts_app, acts_app, hr h rh] at k
    exact k
  · have k := g.2.2
    rw [len_app, len_app] at k
    exact nat_cr k

/-- tied words agree -/
theorem ag_of_kd {u v : Wd X} (h : KD q j [] u v) : Ag q j (st u) (st v) := by
  induction h with
  | carry a c _ ih => exact ag_ctx _ _ ih
  | pullF _ ih => exact ag_cl (ag_cl ih)
  | pullB _ ih => exact ag_cr ih
  | meet _ _ ih ih' =>
    exact ⟨fun h r => (ih.1 h r).trans (ih'.1 h r).symm, .trans ih.2.1 (.symm ih'.2.1), ih.2.2.trans ih'.2.2.symm⟩
  | nest a b l d e =>
    have k : st (.tri (.tri a b l) d e) = st (.tri a (.tri b l d) e) := by
      show (st a ++ (st b ++ st l)) ++ (st d ++ st e) = st a ++ ((st b ++ (st l ++ st d)) ++ st e)
      rw [ap_as, ap_as, ap_as, ap_as]
    rw [k]
    exact ⟨fun _ _ => rfl, .refl _, rfl⟩
  | tab a b w =>
    have e1 : st (.tri (.lf b) (.lf a) (fr a j w)) = [] ++ ((b :: rp a (kk j)) ++ st w) := by
      show [b] ++ ([a] ++ st (fr a j w)) = _
      rw [st_fr]
      rfl
    have e2 : st (fr a j (.tri (.lf a) (.lf (q.tw a b)) w)) = [] ++ ((rp a (kk j) ++ [q.tw a b]) ++ st w) := by
      have e : rp a (kk j) = rp a (j + j) ++ [a] := (rp_snoc a (j + j)).symm
      rw [st_fr, e, ap_as, ap_as]
      rfl
    rw [e1, e2]
    exact ag_ctx [] _ (ag_tab a b)
  | lap a b w =>
    rw [st_fr, st_fr]
    exact ag_ctx [] _ (ag_lap a b)
  | prem h => cases h

/-- **tied words have one invariant** -/
theorem psi_of_kd {u v : Wd X} (h : KD q j [] u v) : Psi q j (st u) (st v) :=
  have k := ag_of_kd h
  ⟨k.1 [] trivial, k.2⟩

/-! ## Strings beside laps -/

/-- two strings tied when laps are put in front of them -/
def ML (q : Qd X) (j : Nat) (z : X) (s t : List X) : Prop := ∃ m n, TS q j [] (lp j z m ++ s) (lp j z n ++ t)

variable {z : X}

theorem ml_ts {s t : List X} (h : TS q j [] s t) : ML q j z s t := ⟨0, 0, h⟩

theorem ml_of_eq {s t : List X} (h : s = t) : ML q j z s t := ml_ts (ts_of_eq h)

theorem ml_symm {s t : List X} : ML q j z s t → ML q j z t s
  | ⟨m, n, h⟩ => ⟨n, m, ts_symm h⟩

theorem ml_trans {s t r : List X} : ML q j z s t → ML q j z t r → ML q j z s r
  | ⟨m, n, h⟩, ⟨m', n', h'⟩ => by
    refine ⟨m' + m, n + n', ?_⟩
    rw [lp_add, lp_add, ap_as, ap_as]
    refine ts_trans (ts_l _ h) (ts_trans ?_ (ts_l _ h'))
    rw [← ap_as, ← ap_as, ← lp_add, ← lp_add, Nat.add_comm]
    exact ts_refl _

theorem ml_ctx (l r : List X) {s t : List X} : ML q j z s t → ML q j z (l ++ (s ++ r)) (l ++ (t ++ r))
  | ⟨m, n, h⟩ => ⟨m, n, by
    have g : ∀ (n : Nat) (s : List X), TS q j [] (lp j z n ++ (l ++ (s ++ r))) (l ++ ((lp j z n ++ s) ++ r)) :=
      fun n s => by
        have k := ts_r (s ++ r) (lp_str (q := q) (j := j) (P := []) z l n)
        rw [ap_as, ap_as] at k
        rw [ap_as]
        exact k
    exact ts_trans (g m s) (ts_trans (ts_ctx l r h) (ts_symm (g n t)))⟩

theorem ml_l (l : List X) {s t : List X} (h : ML q j z s t) : ML q j z (l ++ s) (l ++ t) := by
  have k := ml_ctx l [] h
  rw [ap_nil, ap_nil] at k
  exact k

theorem ml_r (r : List X) {s t : List X} (h : ML q j z s t) : ML q j z (s ++ r) (t ++ r) := ml_ctx [] r h

/-- a lap of any letter is nothing beside laps -/
theorem ml_lap (a : X) (s : List X) : ML q j z (rp a (kk j + kk j) ++ s) s :=
  ⟨0, 1, by
    show TS q j [] (rp a (kk j + kk j) ++ s) ((rp z (kk j + kk j) ++ []) ++ s)
    rw [ap_nil]
    exact ts_r s (ts_lap a z)⟩

theorem ml_laps (a : X) (s : List X) : ∀ n : Nat, ML q j z (rp a (n * (kk j + kk j)) ++ s) s
  | 0 => by
    rw [Nat.zero_mul]
    exact ml_of_eq rfl
  | n + 1 => by
    rw [Nat.succ_mul, Nat.add_comm, rp_add, ap_as]
    exact ml_trans (ml_lap a _) (ml_laps a s n)

/-- the string of a list of syllables: `(a, e)` as `a^(e (k+1))` -/
def sh (j : Nat) : Hy X → List X
  | [] => []
  | (a, e) :: h => rp a (e * (kk j + 1)) ++ sh j h

/-- the `k`-th powers of the letters of a string -/
def ks (j : Nat) : List X → List X
  | [] => []
  | a :: s => rp a (kk j) ++ ks j s

theorem ks_app : ∀ (s t : List X), ks j (s ++ t) = ks j s ++ ks j t
  | [], _ => rfl
  | a :: s, t => by
    show _ ++ ks j (s ++ t) = (_ ++ ks j s) ++ ks j t
    rw [ks_app s t, ap_as]

/-- a `k`-th power passes the string of a list of syllables and twists it -/
theorem ts_sh (a : X) : ∀ h : Hy X, TS q j [] (rp a (kk j) ++ sh j h) (sh j (mpH q a h) ++ rp a (kk j))
  | [] => ts_of_eq (ap_nil _)
  | (b, e) :: h => by
    have g : ∀ n : Nat, TS q j [] (rp a (kk j) ++ rp b n) (rp (q.tw a b) n ++ rp a (kk j)) := by
      intro n
      induction n with
      | zero => exact ts_of_eq (ap_nil _)
      | succ n ih =>
        have k := ts_r (rp b n) (ts_pass (q := q) (j := j) (P := []) a b)
        rw [ap_as] at k
        exact ts_trans k (ts_l [q.tw a b] ih)
    show TS q j [] (rp a (kk j) ++ (rp b _ ++ sh j h)) ((rp (q.tw a b) _ ++ sh j (mpH q a h)) ++ rp a (kk j))
    rw [← ap_as, ap_as (rp (q.tw a b) _)]
    refine ts_trans (ts_r _ (g _)) ?_
    rw [ap_as]
    exact ts_l _ (ts_sh a h)

theorem kk_mul (j : Nat) : kk j * (kk j + 1) = (j + 1) * (kk j + kk j) := by
  have e : kk j + 1 = (j + 1) + (j + 1) := (congrArg (· + 1) (Nat.add_right_comm j 1 j)).symm
  rw [e, Nat.mul_add (kk j) (j + 1), Nat.mul_add (j + 1) (kk j), Nat.mul_comm (kk j) (j + 1)]

/-- `a^(k+1)` in front of the string of a list of syllables: the product by the inverse of `s_a` -/
theorem ml_mulL (a : X) (h : Hy X) : ML q j z (rp a (kk j + 1) ++ sh j h) (sh j (mulL q j a h)) := by
  have one : ∀ h : Hy X, ML q j z (rp a (kk j + 1) ++ sh j h) (sh j (nw j a h)) := by
    intro h
    cases j with
    | zero => exact ml_lap a _
    | succ j =>
      refine ml_of_eq ?_
      show _ = rp a (1 * (kk (j + 1) + 1)) ++ sh (j + 1) h
      rw [Nat.one_mul]
  cases h with
  | nil => exact one []
  | cons p h =>
    obtain ⟨b, e⟩ := p
    show ML q j z _ (sh j (cond (q.same a b) (cond (Nat.beq (e + 1) (kk j)) h ((a, e + 1) :: h)) (nw j a ((b, e) :: h))))
    cases s : q.same a b with
    | false => exact one _
    | true =>
      have g : rp a (kk j + 1) ++ sh j ((b, e) :: h) = rp a ((e + 1) * (kk j + 1)) ++ sh j h := by
        rw [← q.same_eq s, Nat.succ_mul, Nat.add_comm (e * _), rp_add a (e * (kk j + 1)) (kk j + 1), ap_as]
        rfl
      show ML q j z _ (sh j (cond (Nat.beq (e + 1) (kk j)) h ((a, e + 1) :: h)))
      rw [g]
      cases t : Nat.beq (e + 1) (kk j) with
      | false => exact ml_of_eq rfl
      | true =>
        rw [Nat.eq_of_beq_eq_true t, kk_mul]
        exact ml_laps a _ _

/-- **a string is, beside laps, the string of its syllables and the `k`-th powers of its letters** -/
theorem norm_str : ∀ s : List X, ML q j z s (sh j (hh q j s) ++ ks j s)
  | [] => ml_of_eq rfl
  | a :: s => by
    have e : rp a (kk j + 1) ++ (rp a (kk j) ++ (sh j (hh q j s) ++ ks j s)) =
        rp a (kk j + kk j) ++ ([a] ++ (sh j (hh q j s) ++ ks j s)) := by
      rw [← ap_as, ← ap_as (rp a (kk j + kk j)), ← rp_add, rp_snoc]
      exact congrArg (rp a · ++ _) (Nat.add_right_comm (kk j) 1 (kk j))
    have k1 : ML q j z (a :: s) ([a] ++ (sh j (hh q j s) ++ ks j s)) := ml_l [a] (norm_str s)
    have k2 := ml_symm (ml_lap (q := q) (j := j) (z := z) a ([a] ++ (sh j (hh q j s) ++ ks j s)))
    rw [← e] at k2
    have k3 := ml_ctx (z := z) (rp a (kk j + 1)) (ks j s) (ml_ts (ts_sh (q := q) (j := j) a (hh q j s)))
    rw [ap_as, ap_as] at k3
    have k4 := ml_r (rp a (kk j) ++ ks j s) (ml_mulL (q := q) (j := j) (z := z) a (mpH q a (hh q j s)))
    rw [ap_as] at k4
    exact ml_trans k1 (ml_trans k2 (ml_trans k3 k4))

/-- strings equal in the group of the quandle have `k`-th powers tied beside laps -/
theorem ml_pe {s t : List X} (h : PE q s t) : ML q j z (ks j s) (ks j t) := by
  induction h with
  | refl s => exact ml_of_eq rfl
  | sq l r a =>
    rw [ks_app, ks_app, ks_app]
    refine ml_l _ ?_
    show ML q j z ((rp a (kk j) ++ (rp a (kk j) ++ [])) ++ ks j r) (ks j r)
    rw [ap_nil, ← rp_add]
    exact ml_lap a _
  | cj l r a b =>
    rw [ks_app, ks_app, ks_app, ks_app]
    refine ml_ctx _ _ ?_
    show ML q j z (rp a (kk j) ++ (rp b (kk j) ++ (rp a (kk j) ++ []))) (rp (q.tw a b) (kk j) ++ [])
    have k := ts_sh (q := q) (j := j) a [(b, 1)]
    have g : ∀ n : Nat, TS q j [] (rp a (kk j) ++ rp b n) (rp (q.tw a b) n ++ rp a (kk j)) := by
      intro n
      induction n with
      | zero => exact ts_of_eq (ap_nil _)
      | succ n ih =>
        have k := ts_r (rp b n) (ts_pass (q := q) (j := j) (P := []) a b)
        rw [ap_as] at k
        exact ts_trans k (ts_l [q.tw a b] ih)
    rw [ap_nil, ap_nil]
    have k1 := ts_r (rp a (kk j)) (g (kk j))
    rw [ap_as, ap_as, ← rp_add] at k1
    refine ml_trans (ml_ts k1) ?_
    have k2 := ml_l (z := z) (rp (q.tw a b) (kk j)) (ml_lap (q := q) (j := j) (z := z) a [])
    rw [ap_nil, ap_nil] at k2
    exact k2
  | symm _ ih => exact ml_symm ih
  | trans _ _ ih ih' => exact ml_trans ih ih'

/-! ## The invariant decides the ties -/

theorem len_lp (z : X) : ∀ n : Nat, (lp j z n).length = n * (kk j + kk j)
  | 0 => (Nat.zero_mul _).symm
  | n + 1 => by
    show (rp z (kk j + kk j) ++ lp j z n).length = _
    rw [len_app, len_rp, len_lp z n, Nat.succ_mul, Nat.add_comm]

theorem ts_len {s t : List X} (z : X) (h : TS q j [] s t) : s.length = t.length := by
  cases o : od s with
  | true =>
    obtain ⟨u, eu⟩ := st_ex o
    obtain ⟨v, ev⟩ := st_ex (h.1.symm.trans o)
    have k := (ag_of_kd (h.2 [] [] u v (by rw [ap_nil]; exact eu) (by rw [ap_nil]; exact ev))).2.2
    rw [eu, ev] at k
    exact k
  | false =>
    have o1 : od (z :: s) = true := by
      show (!(od s)) = true
      rw [o]
      rfl
    have o2 : od (z :: t) = true := by
      show (!(od t)) = true
      rw [← h.1, o]
      rfl
    obtain ⟨u, eu⟩ := st_ex o1
    obtain ⟨v, ev⟩ := st_ex o2
    have k := (ag_of_kd (h.2 [z] [] u v (by rw [ap_nil]; exact eu) (by rw [ap_nil]; exact ev))).2.2
    rw [eu, ev] at k
    exact Nat.succ.inj k

/-- words with one invariant are tied -/
theorem kd_of_psi {u v : Wd X} (h : Psi q j (st u) (st v)) : KD q j [] u v := by
  obtain ⟨e, p, l⟩ := h
  have z : X := hd u
  have k : ML q j z (st u) (st v) := by
    refine ml_trans (norm_str (st u)) (ml_symm (ml_trans (norm_str (st v)) ?_))
    rw [e]
    exact ml_l _ (ml_symm (ml_pe p))
  obtain ⟨m, n, k⟩ := k
  have g := ts_len z k
  rw [len_app, len_app, len_lp, len_lp, l] at g
  have i := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) (nat_cr g)
  rw [i] at k
  exact kd_of_ts (lp_cancel z n k)

/-- **one invariant**: over any involutory quandle and at any odd exponent, the core with the table of clauses derives a
tie of two words exactly when the invariant agrees at their strings -/
theorem psi_iff {u v : Wd X} : KD q j [] u v ↔ Psi q j (st u) (st v) := ⟨psi_of_kd, kd_of_psi⟩

end

#print axioms tw_inj
#print axioms same_tw
#print axioms mpH_mpH
#print axioms mpH_tw
#print axioms mpH_nw
#print axioms mpH_mulL
#print axioms nh_mpH
#print axioms red_mpH
#print axioms same_false
#print axioms nat_beq
#print axioms red_nw
#print axioms red_mulL
#print axioms red_act
#print axioms red_acts
#print axioms acts_app
#print axioms itL_add
#print axioms beq_lt
#print axioms itL_new
#print axioms itL_k_new
#print axioms itL_k
#print axioms mpH_itL
#print axioms acts_rp
#print axioms itM_two
#print axioms acts_kth
#print axioms acts_lap
#print axioms acts_right_inverse
#print axioms act_inj
#print axioms acts_inj
#print axioms pe_of_eq
#print axioms pe_ctx
#print axioms pe_bkl
#print axioms pe_bkr
#print axioms pe_cl
#print axioms pe_cr
#print axioms pe_even
#print axioms pe_odd
#print axioms nat_cl
#print axioms nat_cr
#print axioms len_app
#print axioms len_rp
#print axioms ag_ctx
#print axioms ag_tab
#print axioms ag_lap
#print axioms ag_cl
#print axioms ag_cr
#print axioms ag_of_kd
#print axioms psi_of_kd
#print axioms ml_ts
#print axioms ml_of_eq
#print axioms ml_symm
#print axioms ml_trans
#print axioms ml_ctx
#print axioms ml_l
#print axioms ml_r
#print axioms ml_lap
#print axioms ml_laps
#print axioms ks_app
#print axioms ts_sh
#print axioms kk_mul
#print axioms ml_mulL
#print axioms norm_str
#print axioms ml_pe
#print axioms len_lp
#print axioms ts_len
#print axioms kd_of_psi
#print axioms psi_iff

end Qn

end Tristar3.Bridge
