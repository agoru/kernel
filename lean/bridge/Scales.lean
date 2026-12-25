module

public import Invariant
public import Premise
public import Solvable

/-!
# Bridge: the power maps that keep the relations, and why the exponent is three

**A bridge**: this file is not a kernel file. The scale map `sc m` writes each letter `a` of a string as `a^m`. `ME` is
equality in the monoid of an involutory quandle `X` at the odd exponent `k = 2 j + 1`: the least congruence on strings
with the clauses `b a^k = a^k (tw a b)` and `a^(2k) = b^(2k)`.

* `keeps_iff`: **where some `tw a b` is not `b`, the scale map at `m` keeps the relations exactly when `m` is odd or a
  multiple of `2k`** (`Keeps`). At the other `m` it breaks each clause with `tw a b` not `b` (`breaks`).
* `sc_lap`: `m` and `m + 2k` give one map up to laps; `sc_sc`: the maps compose as their exponents multiply; `dual_iff`:
  `m` and `2k - m` are kept together, and `keeps_kk`: `k` is its own dual.
* `low_iff`: where some `tw a b` is not `b`, the dual pairs are given by their lower members `1, 3, ..., k - 2`, so there
  are `(k - 1) / 2` of them, and `one_pair`: **there is then exactly one dual pair exactly when `k = 3`**.
* `pow_level`: every odd power is a level: it carries ties to ties. `pow_inj`: it is one to one on the classes when the
  exponent has an inverse modulo `2k`; `pow_heap`: at an odd multiple of `k` it identifies two words exactly when they
  have one length and one element of the group of the quandle.
* At the three letters and the exponent three: `qeq_iff`: `Q6` is the case; `pow_one_three`: at `m = 6 n + 1` and
  `6 n + 5` the map is one to one on `Q6`; `pow_heap_three`: at `m = 6 n + 3` it identifies exactly what the heap
  identifies, one length and one permutation of the letters.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
namespace Qn

/-- the scale map: each letter `a` written as `a^m` -/
def sc {X : Type} (m : Nat) (s : List X) : List X := s.flatMap (fun a => rp a m)

/-- equality in the monoid of the quandle at the exponent `k`: the least congruence with the two families of relations -/
inductive ME {X : Type} (q : Qd X) (j : Nat) : List X → List X → Prop where
  | refl (s : List X) : ME q j s s
  | tab (l r : List X) (a b : X) : ME q j (l ++ ((b :: rp a (kk j)) ++ r)) (l ++ ((rp a (kk j) ++ [q.tw a b]) ++ r))
  | lap (l r : List X) (a b : X) : ME q j (l ++ (rp a (kk j + kk j) ++ r)) (l ++ (rp b (kk j + kk j) ++ r))
  | symm {s t : List X} : ME q j s t → ME q j t s
  | trans {s t r : List X} : ME q j s t → ME q j t r → ME q j s r

/-- the scale map at `m` keeps the relations of the monoid -/
def Keeps {X : Type} (q : Qd X) (j m : Nat) : Prop := ∀ s t : List X, ME q j s t → ME q j (sc m s) (sc m t)

section
variable {X : Type} {q : Qd X} {j : Nat}

/-! ## The scale maps -/

theorem sc_app (m : Nat) : ∀ (s t : List X), sc m (s ++ t) = sc m s ++ sc m t
  | [], _ => rfl
  | a :: s, t => by
    show _ ++ sc m (s ++ t) = (_ ++ sc m s) ++ sc m t
    rw [sc_app m s t, ap_as]

theorem sc_rp (m : Nat) (a : X) : ∀ n : Nat, sc m (rp a n) = rp a (n * m)
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | n + 1 => by
    show rp a m ++ sc m (rp a n) = _
    rw [sc_rp m a n, ← rp_add, Nat.succ_mul, Nat.add_comm]

/-- the maps compose as their exponents multiply -/
theorem sc_sc (m n : Nat) : ∀ s : List X, sc m (sc n s) = sc (n * m) s
  | [] => rfl
  | a :: s => by
    show sc m (rp a n ++ sc n s) = _
    rw [sc_app, sc_rp, sc_sc m n s]
    rfl

theorem len_sc (m : Nat) : ∀ s : List X, (sc m s).length = s.length * m
  | [] => (Nat.zero_mul m).symm
  | a :: s => by
    show (rp a m ++ sc m s).length = _
    rw [len_app, len_rp, len_sc m s, Nat.add_comm]
    exact (Nat.succ_mul _ _).symm

/-! ## The monoid -/

theorem me_of_eq {s t : List X} (h : s = t) : ME q j s t := h ▸ .refl s

theorem me_ctx (l r : List X) {s t : List X} (h : ME q j s t) : ME q j (l ++ (s ++ r)) (l ++ (t ++ r)) := by
  have e : ∀ l' x r' : List X, l ++ ((l' ++ (x ++ r')) ++ r) = (l ++ l') ++ (x ++ (r' ++ r)) := fun l' x r' => by
    rw [ap_as, ap_as, ap_as]
  induction h with
  | refl s => exact .refl _
  | tab l' r' a b => rw [e, e]; exact .tab _ _ a b
  | lap l' r' a b => rw [e, e]; exact .lap _ _ a b
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

theorem me_l (l : List X) {s t : List X} (h : ME q j s t) : ME q j (l ++ s) (l ++ t) := by
  have k := me_ctx l [] h
  rw [ap_nil, ap_nil] at k
  exact k

theorem me_r (r : List X) {s t : List X} (h : ME q j s t) : ME q j (s ++ r) (t ++ r) := me_ctx [] r h

theorem me_tab (a b : X) : ME q j (b :: rp a (kk j)) (rp a (kk j) ++ [q.tw a b]) := by
  have k := ME.tab (q := q) (j := j) [] [] a b
  rw [ap_nil, ap_nil] at k
  exact k

theorem me_lap (a b : X) : ME q j (rp a (kk j + kk j)) (rp b (kk j + kk j)) := by
  have k := ME.lap (q := q) (j := j) [] [] a b
  rw [ap_nil, ap_nil] at k
  exact k

/-- a power passes a `k`-th power and is twisted -/
theorem me_pw (a b : X) : ∀ n : Nat, ME q j (rp b n ++ rp a (kk j)) (rp a (kk j) ++ rp (q.tw a b) n)
  | 0 => me_of_eq (ap_nil _).symm
  | n + 1 => by
    have k := me_l [b] (me_pw a b n)
    have k' := me_r (rp (q.tw a b) n) (me_tab (q := q) (j := j) a b)
    rw [ap_as] at k'
    exact .trans k k'

/-- a lap passes a string -/
theorem me_cen (z : X) : ∀ s : List X, ME q j (rp z (kk j + kk j) ++ s) (s ++ rp z (kk j + kk j))
  | [] => me_of_eq (ap_nil _)
  | c :: s => by
    have one : ME q j (rp z (kk j + kk j) ++ [c]) (c :: rp z (kk j + kk j)) := by
      have k1 := me_tab (q := q) (j := j) z c
      have k2 := me_tab (q := q) (j := j) z (q.tw z c)
      rw [q.invol] at k2
      rw [rp_add, ap_as]
      refine .symm (.trans (me_r (rp z (kk j)) k1) ?_)
      rw [ap_as]
      exact me_l _ k2
    have k := me_r s one
    rw [ap_as] at k
    exact .trans k (me_l [c] (me_cen z s))

theorem me_laps (z : X) (s : List X) : ∀ n : Nat,
    ME q j (rp z (n * (kk j + kk j)) ++ s) (s ++ rp z (n * (kk j + kk j)))
  | 0 => by
    rw [Nat.zero_mul]
    exact me_of_eq (ap_nil _).symm
  | n + 1 => by
    rw [Nat.succ_mul, rp_add, ap_as, ← ap_as]
    refine .trans (me_of_eq (ap_as _ _ _)) (.trans (me_l _ (me_cen z s)) ?_)
    rw [← ap_as, ← ap_as]
    exact me_r _ (me_laps z s n)

theorem me_lapn (a b : X) : ∀ n : Nat, ME q j (rp a (n * (kk j + kk j))) (rp b (n * (kk j + kk j)))
  | 0 => by
    rw [Nat.zero_mul]
    exact .refl _
  | n + 1 => by
    rw [Nat.succ_mul, rp_add a (kk j + kk j), rp_add b (kk j + kk j)]
    exact .trans (me_r _ (me_lapn a b n)) (me_l _ (me_lap a b))

/-- equal strings of the monoid have one invariant -/
theorem ag_of_me {s t : List X} (h : ME q j s t) : Ag q j s t := by
  induction h with
  | refl s => exact ⟨fun _ _ => rfl, .refl _, rfl⟩
  | tab l r a b => exact ag_ctx l r (ag_tab a b)
  | lap l r a b => exact ag_ctx l r (ag_lap a b)
  | symm _ ih => exact ⟨fun h r => (ih.1 h r).symm, .symm ih.2.1, ih.2.2.symm⟩
  | trans _ _ ih ih' => exact ⟨fun h r => (ih.1 h r).trans (ih'.1 h r), .trans ih.2.1 ih'.2.1, ih.2.2.trans ih'.2.2⟩

/-! ## The scale maps that keep the relations -/

theorem keeps_of {m : Nat}
    (ht : ∀ a b, ME q j (sc m (b :: rp a (kk j))) (sc m (rp a (kk j) ++ [q.tw a b])))
    (hl : ∀ a b, ME q j (sc m (rp a (kk j + kk j))) (sc m (rp b (kk j + kk j)))) : Keeps q j m := by
  intro s t h
  induction h with
  | refl s => exact .refl _
  | tab l r a b =>
    rw [sc_app, sc_app, sc_app m l, sc_app m _ r]
    exact me_ctx _ _ (ht a b)
  | lap l r a b =>
    rw [sc_app, sc_app, sc_app m l, sc_app m _ r]
    exact me_ctx _ _ (hl a b)
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

theorem lap_sc (m : Nat) (a b : X) : ME q j (sc m (rp a (kk j + kk j))) (sc m (rp b (kk j + kk j))) := by
  rw [sc_rp, sc_rp, Nat.mul_comm]
  exact me_lapn a b m

theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem kk_mul_l (i n : Nat) : kk i * n = i * (n + n) + n := by
  show (i + i + 1) * n = _
  rw [Nat.succ_mul, add_mul', Nat.mul_add]

/-- at an odd exponent the relations are kept -/
theorem keeps_odd (i : Nat) : Keeps q j (kk i) := by
  refine keeps_of (fun a b => ?_) (fun a b => lap_sc _ a b)
  show ME q j (rp b (kk i) ++ sc (kk i) (rp a (kk j))) _
  rw [sc_app, sc_rp, Nat.mul_comm, kk_mul_l, rp_add]
  show ME q j _ (_ ++ (rp (q.tw a b) (kk i) ++ []))
  rw [ap_nil, ← ap_as]
  refine .trans (me_r _ (.symm (me_laps a _ i))) ?_
  rw [ap_as, ap_as]
  exact me_l _ (me_pw a b _)

/-- at a multiple of `2k` the relations are kept: the map sends every letter to one power -/
theorem keeps_mul (i : Nat) : Keeps q j (i * (kk j + kk j)) := by
  refine keeps_of (fun a b => ?_) (fun a b => lap_sc _ a b)
  rw [sc_app]
  show ME q j (rp b _ ++ sc _ (rp a (kk j))) (sc _ (rp a (kk j)) ++ (rp (q.tw a b) _ ++ []))
  rw [ap_nil]
  exact .trans (me_laps b _ i) (me_l _ (me_lapn b _ i))

/-- laps act as nothing -/
theorem acts_laps (a : X) {h : Hy X} (r : Red q j h) : ∀ n : Nat, acts q j (rp a (n * (kk j + kk j))) h = h
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | n + 1 => by rw [Nat.succ_mul, rp_add, acts_app, acts_lap a r, acts_laps a r n]

theorem parts : ∀ m : Nat, (∃ n, m = n + n) ∨ ∃ n, m = kk n
  | 0 => .inl ⟨0, rfl⟩
  | m + 1 => match parts m with
    | .inl ⟨n, h⟩ => .inr ⟨n, congrArg (· + 1) h⟩
    | .inr ⟨n, h⟩ => .inl ⟨n + 1, by
      rw [h]
      exact (congrArg (· + 1) (Nat.add_right_comm n 1 n)).symm⟩

/-- the remainder by `k` -/
theorem rem (j : Nat) : ∀ m : Nat, ∃ d r, m = r + d * kk j ∧ r < kk j
  | 0 => ⟨0, 0, by rw [Nat.zero_mul], Nat.zero_lt_succ _⟩
  | m + 1 => by
    obtain ⟨d, r, e, l⟩ := rem j m
    cases t : Nat.beq (r + 1) (kk j) with
    | true =>
      refine ⟨d + 1, 0, ?_, Nat.zero_lt_succ _⟩
      rw [e, Nat.zero_add, Nat.succ_mul, Nat.add_right_comm, Nat.eq_of_beq_eq_true t, Nat.add_comm]
    | false =>
      refine ⟨d, r + 1, ?_, Nat.lt_of_le_of_ne l (fun i => ?_)⟩
      · rw [e, Nat.add_right_comm]
      · have i' : r + 1 = kk j := i
        rw [i', nat_beq] at t
        exact Bool.noConfusion t

theorem itL_mul (a : X) {h : Hy X} (r : Red q j h) : ∀ d : Nat, itL q j a (d * kk j) h = h
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | d + 1 => by rw [Nat.succ_mul, itL_add, itL_k a r, itL_mul a r d]

theorem od_mul (a : X) (j : Nat) : ∀ d : Nat, od (rp a (d * kk j)) = od (rp a d)
  | 0 => by rw [Nat.zero_mul]
  | d + 1 => by
    rw [Nat.succ_mul, rp_add, od_app, od_mul a j d, od_rpk]
    show (od (rp a d) != true) = !(od (rp a d))
    cases od (rp a d) <;> rfl

/-- the action of an even power of a letter in front of nothing -/
theorem acts_even (a : X) (n : Nat) : acts q j (rp a (n + n)) [] = itL q j a (n + n) [] := by
  rw [acts_rp, itM_two]

/-- **at any other exponent each clause that moves a letter is broken** -/
theorem breaks {a b : X} (hab : q.tw a b ≠ b) {m : Nat}
    (h : ME q j (sc m (b :: rp a (kk j))) (sc m (rp a (kk j) ++ [q.tw a b]))) :
    (∃ i, m = kk i) ∨ ∃ i, m = i * (kk j + kk j) := by
  cases parts m with
  | inr k => exact .inl k
  | inl k =>
    obtain ⟨n, en⟩ := k
    refine .inr ?_
    have g := (ag_of_me h).1 [] trivial
    rw [sc_app] at g
    change acts q j (rp b m ++ sc m (rp a (kk j))) [] = acts q j (sc m (rp a (kk j)) ++ (rp (q.tw a b) m ++ [])) [] at g
    have lapid : ∀ h : Hy X, Red q j h → acts q j (sc m (rp a (kk j))) h = h := by
      intro h r
      have e : kk j * m = n * (kk j + kk j) := by rw [en, Nat.mul_add, Nat.mul_add, Nat.mul_comm]
      rw [sc_rp, e, acts_laps a r]
    rw [ap_nil, acts_app, acts_app, lapid _ (red_acts (h := []) _ trivial), lapid [] trivial, en, acts_even, acts_even] at g
    obtain ⟨d, r, e, l⟩ := rem j (n + n)
    rw [e, itL_add, itL_add, itL_mul b (h := []) trivial, itL_mul (q.tw a b) (h := []) trivial] at g
    cases r with
    | succ i =>
      rw [itL_new b (h := []) trivial i l, itL_new (q.tw a b) (h := []) trivial i l] at g
      injection g with g1 _
      injection g1 with g2 _
      exact absurd g2.symm hab
    | zero =>
      rw [Nat.zero_add] at e
      have o := od_mul a j d
      rw [← e, od_rp2] at o
      cases parts d with
      | inr k =>
        obtain ⟨i, ei⟩ := k
        rw [ei, od_rpk] at o
        exact Bool.noConfusion o
      | inl k =>
        obtain ⟨i, ei⟩ := k
        refine ⟨i, ?_⟩
        rw [en, e, ei, add_mul', Nat.mul_add]

/-- **the scale maps that keep the relations**: the odd exponents and the multiples of `2k` -/
theorem keeps_iff {a b : X} (hab : q.tw a b ≠ b) {m : Nat} :
    Keeps q j m ↔ (∃ i, m = kk i) ∨ ∃ i, m = i * (kk j + kk j) :=
  ⟨fun h => breaks hab (h _ _ (me_tab a b)), fun h => by
    cases h with
    | inl h =>
      obtain ⟨i, e⟩ := h
      rw [e]
      exact keeps_odd i
    | inr h =>
      obtain ⟨i, e⟩ := h
      rw [e]
      exact keeps_mul i⟩

/-! ## Modulo laps: the constant, the self-dual exponent and the dual pairs -/

/-- the exponents `m + 2k` and `m` give one map, up to one lap for each letter -/
theorem sc_lap (z : X) (m : Nat) : ∀ s : List X,
    ME q j (sc (m + (kk j + kk j)) s) (sc m s ++ rp z (s.length * (kk j + kk j)))
  | [] => by
    show ME q j [] ([] ++ rp z (0 * _))
    rw [Nat.zero_mul]
    exact .refl _
  | a :: s => by
    show ME q j (rp a (m + (kk j + kk j)) ++ sc _ s) ((rp a m ++ sc m s) ++ rp z ((s.length + 1) * _))
    rw [rp_add a (kk j + kk j) m, ap_as, ap_as, Nat.succ_mul, rp_add z (kk j + kk j)]
    refine me_l _ (.trans (me_l _ (sc_lap z m s)) (.trans (me_cen a _) ?_))
    rw [ap_as]
    exact me_l _ (me_l _ (me_lap a z))

/-- two exponents that add to `2k` are kept together -/
theorem dual_iff {a b : X} (hab : q.tw a b ≠ b) {m n : Nat} (h : m + n = kk j + kk j) :
    Keeps q j m ↔ Keeps q j n := by
  have g : ∀ {m n : Nat}, m + n = kk j + kk j → Keeps q j m → Keeps q j n := by
    intro m n h k
    cases (keeps_iff hab).1 k with
    | inl k =>
      obtain ⟨i, ei⟩ := k
      cases parts n with
      | inr l =>
        obtain ⟨i', ei'⟩ := l
        rw [ei']
        exact keeps_odd i'
      | inl l =>
        obtain ⟨i', ei'⟩ := l
        have o := congrArg (fun n => od (rp a n)) h
        change od (rp a (m + n)) = od (rp a (kk j + kk j)) at o
        rw [rp_add, od_app, ei, ei', od_rpk, od_rp2, od_rp2] at o
        exact Bool.noConfusion o
    | inr k =>
      obtain ⟨i, ei⟩ := k
      cases i with
      | zero =>
        rw [Nat.zero_mul] at ei
        rw [ei, Nat.zero_add] at h
        have k := keeps_mul (q := q) (j := j) 1
        rw [Nat.one_mul, ← h] at k
        exact k
      | succ i =>
        rw [Nat.succ_mul] at ei
        have e : n = 0 := by
          rw [ei, Nat.add_right_comm] at h
          have h' : (i * (kk j + kk j) + n) + (kk j + kk j) = 0 + (kk j + kk j) := h.trans (Nat.zero_add _).symm
          exact Nat.eq_zero_of_add_eq_zero_left (nat_cr h')
        rw [e]
        have k := keeps_mul (q := q) (j := j) 0
        rw [Nat.zero_mul] at k
        exact k
  exact ⟨g h, g ((Nat.add_comm n m).trans h)⟩

/-- `k` is its own dual, and it is kept -/
theorem keeps_kk : Keeps q j (kk j) := keeps_odd j

/-- the lower member of a dual pair: an exponent from `1` to `k - 1` that is kept -/
def Low (q : Qd X) (j m : Nat) : Prop := 1 ≤ m ∧ m < kk j ∧ Keeps q j m

theorem kk_lt {i j : Nat} : kk i < kk j ↔ i < j := by
  constructor
  · intro h
    cases Nat.lt_or_ge i j with
    | inl k => exact k
    | inr k => exact absurd (Nat.lt_of_lt_of_le h (Nat.succ_le_succ (Nat.add_le_add k k))) (Nat.lt_irrefl _)
  · intro h
    exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h i) (Nat.add_le_add_left (Nat.le_of_lt h) j))

/-- **the dual pairs**: their lower members are the `j = (k - 1) / 2` numbers `2 i + 1` with `i < j` -/
theorem low_iff {a b : X} (hab : q.tw a b ≠ b) {m : Nat} : Low q j m ↔ ∃ i, i < j ∧ m = kk i := by
  constructor
  · intro ⟨p, l, k⟩
    cases (keeps_iff hab).1 k with
    | inl k =>
      obtain ⟨i, ei⟩ := k
      rw [ei] at l
      exact ⟨i, kk_lt.1 l, ei⟩
    | inr k =>
      obtain ⟨i, ei⟩ := k
      cases i with
      | zero =>
        rw [ei, Nat.zero_mul] at p
        exact absurd p (Nat.not_succ_le_zero 0)
      | succ i =>
        rw [ei, Nat.succ_mul, ← Nat.add_assoc] at l
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) l) (Nat.lt_irrefl _)
  · intro ⟨i, l, e⟩
    rw [e]
    exact ⟨Nat.succ_le_succ (Nat.zero_le _), kk_lt.2 l, keeps_odd i⟩

/-- **why three**: where some involution moves a letter, there is exactly one dual pair exactly at the exponent three -/
theorem one_pair {a b : X} (hab : q.tw a b ≠ b) :
    (∃ m, Low q j m ∧ ∀ n, Low q j n → n = m) ↔ kk j = 3 := by
  constructor
  · intro ⟨m, lm, u⟩
    obtain ⟨i, l, _⟩ := (low_iff hab).1 lm
    match j, l, u with
    | 0, l, _ => exact absurd l (Nat.not_lt_zero i)
    | 1, _, _ => rfl
    | j + 2, _, u =>
      have h1 := u 1 ((low_iff hab).2 ⟨0, Nat.zero_lt_succ _, rfl⟩)
      have h3 := u 3 ((low_iff hab).2 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _), rfl⟩)
      exact Nat.noConfusion (Nat.succ.inj (h3.trans h1.symm))
  · intro h
    match j, h with
    | 0, h => exact Nat.noConfusion (Nat.succ.inj h)
    | 1, _ =>
      refine ⟨1, (low_iff hab).2 ⟨0, Nat.zero_lt_succ _, rfl⟩, fun n l => ?_⟩
      obtain ⟨i, l, e⟩ := (low_iff hab).1 l
      cases i with
      | zero => exact e
      | succ i => exact absurd (Nat.lt_of_succ_lt_succ l) (Nat.not_lt_zero i)
    | j + 2, h =>
      have e : kk (j + 2) = (j + 1 + (j + 2)) + 1 + 1 := congrArg (· + 1) (Nat.add_right_comm (j + 1) 1 (j + 2))
      rw [e] at h
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))

/-! ## The odd powers on the classes -/

/-- strings with one invariant in every context, beside the words: the ties -/
theorem kd_ag {u v : Wd X} : KD q j [] u v ↔ Ag q j (st u) (st v) :=
  ⟨ag_of_kd, fun h => kd_of_psi ⟨h.1 [] trivial, h.2⟩⟩

theorem st_sW (i : Nat) : ∀ u : Wd X, st (sW i u) = sc (kk i) (st u)
  | .lf a => by
    show st (fr a i (.lf a)) = rp a (kk i) ++ []
    rw [st_fr, ap_nil]
    exact rp_snoc a (i + i)
  | .tri u c v => by
    show st (sW i u) ++ (st (sW i c) ++ st (sW i v)) = sc (kk i) (st u ++ (st c ++ st v))
    rw [st_sW i u, st_sW i c, st_sW i v, sc_app, sc_app]

theorem ag_sW (i : Nat) {u v : Wd X} (h : KD q j [] u v) : Ag q j (sc (kk i) (st u)) (sc (kk i) (st v)) := by
  have g : ∀ {s t : List X}, ME q j s t → Ag q j (sc (kk i) s) (sc (kk i) t) := fun h => ag_of_me (keeps_odd i _ _ h)
  induction h with
  | @carry u v a c _ ih =>
    show Ag q j (sc _ (st a ++ (st u ++ st c))) (sc _ (st a ++ (st v ++ st c)))
    rw [sc_app, sc_app, sc_app, sc_app]
    exact ag_ctx _ _ ih
  | @pullF a b u v _ ih =>
    change Ag q j (sc _ (st a ++ (st b ++ st u))) (sc _ (st a ++ (st b ++ st v))) at ih
    rw [sc_app, sc_app, sc_app, sc_app] at ih
    exact ag_cl (ag_cl ih)
  | @pullB a b u v _ ih =>
    change Ag q j (sc _ (st u ++ (st a ++ st b))) (sc _ (st v ++ (st a ++ st b))) at ih
    rw [sc_app _ (st u), sc_app _ (st v)] at ih
    exact ag_cr ih
  | meet _ _ ih ih' =>
    exact ⟨fun h r => (ih.1 h r).trans (ih'.1 h r).symm, .trans ih.2.1 (.symm ih'.2.1), ih.2.2.trans ih'.2.2.symm⟩
  | nest a b l d e =>
    have k : st (.tri (.tri a b l) d e) = st (.tri a (.tri b l d) e) := by
      show (st a ++ (st b ++ Qn.st l)) ++ (st d ++ st e) = st a ++ ((st b ++ (st l ++ st d)) ++ st e)
      rw [ap_as, ap_as, ap_as, ap_as]
    rw [k]
    exact ⟨fun _ _ => rfl, .refl _, rfl⟩
  | tab a b w =>
    refine g ?_
    have e1 : st (.tri (.lf b) (.lf a) (fr a j w)) = [] ++ ((b :: rp a (kk j)) ++ st w) := by
      show [b] ++ ([a] ++ st (fr a j w)) = _
      rw [st_fr]
      rfl
    have e2 : st (fr a j (.tri (.lf a) (.lf (q.tw a b)) w)) = [] ++ ((rp a (kk j) ++ [q.tw a b]) ++ st w) := by
      have e : rp a (kk j) = rp a (j + j) ++ [a] := (rp_snoc a (j + j)).symm
      rw [st_fr, e, ap_as, ap_as]
      rfl
    rw [e1, e2]
    exact .tab [] _ a b
  | lap a b w =>
    refine g ?_
    rw [st_fr, st_fr]
    exact .lap [] _ a b
  | prem h => cases h

/-- **every odd power is a level**: it carries ties to ties -/
theorem pow_level (i : Nat) {u v : Wd X} (h : KD q j [] u v) : KD q j [] (sW i u) (sW i v) := by
  refine kd_ag.2 ?_
  rw [st_sW, st_sW]
  exact ag_sW i h

theorem od_len : ∀ {s t : List X}, s.length = t.length → od s = od t
  | [], [], _ => rfl
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e
  | _ :: _, _ :: _, e => congrArg (!·) (od_len (Nat.succ.inj e))

/-- two strings where the invariant agrees are empty, or the strings of two words behind one string -/
theorem ag_odd {s t : List X} (h : Ag q j s t) :
    (s = [] ∧ t = []) ∨ ∃ (r : List X) (u v : Wd X), st u = r ++ s ∧ st v = r ++ t ∧ Ag q j (st u) (st v) := by
  cases k : od s with
  | true =>
    have k' : od t = true := (od_len h.2.2).symm.trans k
    obtain ⟨u, eu⟩ := st_ex k
    obtain ⟨v, ev⟩ := st_ex k'
    exact .inr ⟨[], u, v, eu, ev, by rw [eu, ev]; exact h⟩
  | false =>
    cases s with
    | nil =>
      cases t with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons b t => exact Nat.noConfusion h.2.2
    | cons a s =>
      have h' := ag_ctx [a] [] h
      rw [ap_nil, ap_nil] at h'
      have o1 : od (a :: a :: s) = true := by
        show (!(od (a :: s))) = true
        rw [k]
        rfl
      have o2 : od (a :: t) = true := (od_len h'.2.2).symm.trans o1
      obtain ⟨u, eu⟩ := st_ex o1
      obtain ⟨v, ev⟩ := st_ex o2
      exact .inr ⟨[a], u, v, eu, ev, by rw [eu, ev]; exact h'⟩

/-- an odd power carries one invariant to one invariant, at every string -/
theorem ag_sc (i : Nat) {s t : List X} (h : Ag q j s t) : Ag q j (sc (kk i) s) (sc (kk i) t) := by
  cases ag_odd h with
  | inl e =>
    rw [e.1, e.2]
    exact ⟨fun _ _ => rfl, .refl _, rfl⟩
  | inr e =>
    obtain ⟨r, u, v, eu, ev, k⟩ := e
    have k := ag_sW i (kd_ag.2 k)
    rw [eu, ev, sc_app, sc_app] at k
    exact ag_cl k

theorem ag_laps (m n : Nat) (s : List X) (z : X) :
    Ag q j (sc (m + n * (kk j + kk j)) s) (sc m s ++ rp z (s.length * n * (kk j + kk j))) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_mul]
    show Ag q j (sc m s) (sc m s ++ [])
    rw [ap_nil]
    exact ⟨fun _ _ => rfl, .refl _, rfl⟩
  | succ n ih =>
    have k := ag_of_me (sc_lap (q := q) (j := j) z (m + n * (kk j + kk j)) s)
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have k' := ag_ctx [] (rp z (s.length * (kk j + kk j))) ih
    change Ag q j (_ ++ _) ((_ ++ _) ++ _) at k'
    rw [ap_as, ← rp_add, ← add_mul'] at k'
    exact ⟨fun h r => (k.1 h r).trans (k'.1 h r), .trans k.2.1 k'.2.1, k.2.2.trans k'.2.2⟩

/-- **an odd power whose exponent has an inverse modulo `2k` is one to one on the classes** -/
theorem ag_sc_inj {i i' n : Nat} (e : kk i * kk i' = 1 + n * (kk j + kk j)) {s t : List X} :
    Ag q j (sc (kk i) s) (sc (kk i) t) ↔ Ag q j s t := by
  refine ⟨fun h => ?_, ag_sc i⟩
  have k := ag_sc i' h
  rw [sc_sc, sc_sc, e] at k
  have one : ∀ s : List X, sc 1 s = s := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih => exact congrArg (a :: ·) ih
  have l : s.length = t.length := by
    have l := h.2.2
    rw [len_sc, len_sc] at l
    exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) l
  cases s with
  | nil =>
    cases t with
    | nil => exact ⟨fun _ _ => rfl, .refl _, rfl⟩
    | cons b t => exact Nat.noConfusion l
  | cons z s =>
    have a := ag_laps (q := q) (j := j) 1 n (z :: s) z
    have b := ag_laps (q := q) (j := j) 1 n t z
    rw [one] at a b
    rw [← l] at b
    exact ag_cr ⟨fun h r => (a.1 h r).symm.trans ((k.1 h r).trans (b.1 h r)),
      .trans (.symm a.2.1) (.trans k.2.1 b.2.1), a.2.2.symm.trans (k.2.2.trans b.2.2)⟩

theorem pow_inj {i i' n : Nat} (e : kk i * kk i' = 1 + n * (kk j + kk j)) {u v : Wd X} :
    KD q j [] (sW i u) (sW i v) ↔ KD q j [] u v := by
  refine Iff.trans kd_ag (Iff.trans ?_ kd_ag.symm)
  rw [st_sW, st_sW]
  exact ag_sc_inj e

/-- the twists of the letters of a string, one after another -/
def mpS (q : Qd X) : List X → Hy X → Hy X
  | [], h => h
  | a :: s, h => mpH q a (mpS q s h)

theorem mpS_app : ∀ (s t : List X) (h : Hy X), mpS q (s ++ t) h = mpS q s (mpS q t h)
  | [], _, _ => rfl
  | a :: s, t, h => congrArg (mpH q a) (mpS_app s t h)

theorem mpS_pe {s t : List X} (h : PE q s t) : ∀ g : Hy X, mpS q s g = mpS q t g := by
  induction h with
  | refl s => exact fun _ => rfl
  | sq l r a =>
    intro g
    rw [mpS_app, mpS_app, mpS_app]
    exact congrArg (mpS q l) (mpH_mpH a _)
  | cj l r a b =>
    intro g
    rw [mpS_app, mpS_app, mpS_app, mpS_app]
    exact congrArg (mpS q l) (mpH_tw a b _).symm
  | symm _ ih => exact fun g => (ih g).symm
  | trans _ _ ih ih' => exact fun g => (ih g).trans (ih' g)

theorem red_mpS : ∀ (s : List X) {h : Hy X}, Red q j h → Red q j (mpS q s h)
  | [], _, r => r
  | a :: s, _, r => red_mpH a (red_mpS s r)

/-- the powers at an odd multiple of `k` act as twists -/
theorem acts_heap (i : Nat) {h : Hy X} (r : Red q j h) : ∀ s : List X, acts q j (sc (kk i * kk j) s) h = mpS q s h
  | [] => rfl
  | a :: s => by
    show acts q j (rp a (kk i * kk j) ++ sc (kk i * kk j) s) h = mpH q a (mpS q s h)
    rw [acts_app, acts_heap i r s, kk_mul_l, rp_add, acts_app, acts_kth a (red_mpS s r),
      acts_laps a (red_mpH a (red_mpS s r))]

theorem pe_odds (i : Nat) : ∀ s : List X, PE q (sc (kk i) s) s
  | [] => .refl _
  | a :: s => by
    have k1 := pe_ctx [] (sc (kk i) s) (pe_odd (q := q) a i)
    have k2 := pe_ctx [a] [] (pe_odds i s)
    rw [ap_nil, ap_nil] at k2
    exact .trans k1 k2

/-- **a power at an odd multiple of `k` identifies two strings exactly when they have one length and one element of the
group of the quandle** -/
theorem ag_heap {i m : Nat} (e : kk m = kk i * kk j) {s t : List X} :
    Ag q j (sc (kk m) s) (sc (kk m) t) ↔ PE q s t ∧ s.length = t.length := by
  constructor
  · intro h
    refine ⟨.trans (.symm (pe_odds m s)) (.trans h.2.1 (pe_odds m t)), ?_⟩
    have l := h.2.2
    rw [len_sc, len_sc] at l
    exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) l
  · intro ⟨p, l⟩
    refine ⟨fun h r => ?_, .trans (pe_odds m s) (.trans p (.symm (pe_odds m t))), by rw [len_sc, len_sc, l]⟩
    rw [e, acts_heap i r, acts_heap i r, mpS_pe p]

theorem pow_heap {i m : Nat} (e : kk m = kk i * kk j) {u v : Wd X} :
    KD q j [] (sW m u) (sW m v) ↔ PE q (st u) (st v) ∧ (st u).length = (st v).length := by
  refine Iff.trans kd_ag ?_
  rw [st_sW, st_sW]
  exact ag_heap e

end

#print axioms sc_app
#print axioms sc_rp
#print axioms sc_sc
#print axioms len_sc
#print axioms me_of_eq
#print axioms me_ctx
#print axioms me_l
#print axioms me_r
#print axioms me_tab
#print axioms me_lap
#print axioms me_pw
#print axioms me_cen
#print axioms me_laps
#print axioms me_lapn
#print axioms ag_of_me
#print axioms keeps_of
#print axioms lap_sc
#print axioms add_mul'
#print axioms kk_mul_l
#print axioms keeps_odd
#print axioms keeps_mul
#print axioms acts_laps
#print axioms parts
#print axioms rem
#print axioms itL_mul
#print axioms od_mul
#print axioms acts_even
#print axioms breaks
#print axioms keeps_iff
#print axioms sc_lap
#print axioms dual_iff
#print axioms keeps_kk
#print axioms kk_lt
#print axioms low_iff
#print axioms one_pair
#print axioms kd_ag
#print axioms st_sW
#print axioms ag_sW
#print axioms pow_level
#print axioms od_len
#print axioms ag_odd
#print axioms ag_sc
#print axioms ag_laps
#print axioms ag_sc_inj
#print axioms pow_inj
#print axioms mpS_app
#print axioms mpS_pe
#print axioms red_mpS
#print axioms acts_heap
#print axioms pe_odds
#print axioms ag_heap
#print axioms pow_heap

end Qn

open Tristar3 Qn

/-! ## The three letters and the exponent three -/

theorem qeq_of_kd {u v : Wd G} (h : KD qd3 1 [] u v) : QEq (Qn.st u) (Qn.st v) := by
  induction h with
  | carry a c _ ih => exact qeq_app (QEq.refl _) (qeq_app ih (QEq.refl _))
  | pullF _ ih => exact qeq_cancel_left _ (qeq_cancel_left _ ih)
  | pullB _ ih => exact qeq_cancel_right _ ih
  | meet _ _ ih ih' => exact QEq.trans ih (QEq.symm ih')
  | nest a b l d e =>
    refine qeq_of_eq ?_
    show (Qn.st a ++ (Qn.st b ++ Qn.st l)) ++ (Qn.st d ++ Qn.st e) = Qn.st a ++ ((Qn.st b ++ (Qn.st l ++ Qn.st d)) ++ Qn.st e)
    rw [ap_as, ap_as, ap_as, ap_as]
  | tab a b w => exact qfw [] (Qn.st w) a b
  | lap a b w => exact QEq.step (QStep.mk [] (Qn.st w) (QRel.sq a b))
  | prem h => cases h

/-- **`Q6` is the case of the three letters and the exponent three**: two strings are equal in it exactly when the
invariant agrees at them -/
theorem qeq_iff {s t : List G} : QEq s t ↔ Ag qd3 1 s t := by
  constructor
  · intro h
    induction h with
    | refl s => exact ⟨fun _ _ => rfl, .refl _, rfl⟩
    | step h =>
      cases h with
      | mk l r h =>
        rw [app_assoc, app_assoc]
        cases h with
        | cube a b => exact ag_ctx l r (ag_tab (q := qd3) (j := 1) a b)
        | sq a b => exact ag_ctx l r (ag_lap (q := qd3) (j := 1) a b)
    | symm _ ih => exact ⟨fun h r => (ih.1 h r).symm, .symm ih.2.1, ih.2.2.symm⟩
    | trans _ _ ih ih' => exact ⟨fun h r => (ih.1 h r).trans (ih'.1 h r), .trans ih.2.1 ih'.2.1, ih.2.2.trans ih'.2.2⟩
  · intro h
    cases ag_odd h with
    | inl e =>
      rw [e.1, e.2]
      exact QEq.refl _
    | inr e =>
      obtain ⟨r, u, v, eu, ev, k⟩ := e
      have k := qeq_of_kd (kd_ag.2 k)
      rw [eu, ev] at k
      exact qeq_cancel_left r k

/-- one string for each permutation of the letters -/
def rep : Pm → List G
  | .e => []
  | .tx => [.x]
  | .ty => [.y]
  | .tz => [.z]
  | .tn => [.x, .y]
  | .tm => [.y, .x]

theorem pe_swp (a b : G) (r : List G) : PE qd3 (a :: b :: r) (G.tws a b :: a :: r) := by
  have k1 := PE.cj (q := qd3) [] (a :: r) a b
  have k2 := PE.sq (q := qd3) [a, b] r a
  exact .trans (.symm k2) k1

theorem pe_rep : ∀ (a : G) (p : Pm), PE qd3 (a :: rep p) (rep (Pm.comp (tau a) p))
  | .x, .e => .refl _
  | .x, .tx => .sq [] [] G.x
  | .x, .ty => .refl _
  | .x, .tz => pe_swp G.x G.z []
  | .x, .tn => .sq [] [G.y] G.x
  | .x, .tm => .cj [] [] G.x G.y
  | .y, .e => .refl _
  | .y, .tx => .refl _
  | .y, .ty => .sq [] [] G.y
  | .y, .tz => pe_swp G.y G.z []
  | .y, .tn => .cj [] [] G.y G.x
  | .y, .tm => .sq [] [G.x] G.y
  | .z, .e => .refl _
  | .z, .tx => .trans (pe_swp G.z G.x []) (pe_swp G.y G.z [])
  | .z, .ty => .trans (pe_swp G.z G.y []) (pe_swp G.x G.z [])
  | .z, .tz => .sq [] [] G.z
  | .z, .tn => .trans (pe_swp G.z G.x [G.y]) (.trans (pe_swp G.y G.z [G.y]) (.sq [G.x] [] G.y))
  | .z, .tm => .trans (pe_swp G.z G.y [G.x]) (.trans (pe_swp G.x G.z [G.x]) (.sq [G.y] [] G.x))

theorem pe_hp : ∀ s : List G, PE qd3 s (rep (hp s))
  | [] => .refl _
  | a :: s => by
    have k := pe_ctx [a] [] (pe_hp s)
    rw [ap_nil, ap_nil] at k
    exact .trans k (pe_rep a (hp s))

theorem hp_app : ∀ (s t : List G), hp (s ++ t) = Pm.comp (hp s) (hp t)
  | [], t => (e_comp _).symm
  | a :: s, t => by
    show Pm.comp (tau a) (hp (s ++ t)) = Pm.comp (Pm.comp (tau a) (hp s)) (hp t)
    rw [hp_app s t, comp_assoc]

/-- the group of the quandle of the three letters is the group of their permutations -/
theorem pe_iff {s t : List G} : PE qd3 s t ↔ hp s = hp t := by
  constructor
  · intro h
    induction h with
    | refl s => rfl
    | sq l r a =>
      rw [hp_app, hp_app, hp_app]
      cases a <;> exact congrArg (Pm.comp (hp l)) (e_comp _)
    | cj l r a b =>
      rw [hp_app, hp_app, hp_app, hp_app]
      cases a <;> cases b <;> rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  · intro h
    have k := pe_hp s
    rw [h] at k
    exact .trans k (.symm (pe_hp t))

theorem kk_one (n : Nat) : kk (n * 3) = n * 6 + 1 := congrArg (· + 1) (Nat.mul_add n 3 3).symm

theorem kk_five (n : Nat) : kk (n * 3 + 2) = n * 6 + 5 := by
  show n * 3 + 2 + (n * 3 + 2) + 1 = _
  rw [Nat.add_add_add_comm, ← Nat.mul_add]

theorem kk_three (n : Nat) : kk (n * 3 + 1) = n * 6 + 3 := by
  show n * 3 + 1 + (n * 3 + 1) + 1 = _
  rw [Nat.add_add_add_comm, ← Nat.mul_add]

theorem mul_as (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show a * b * c + a * b = a * (b * c + b)
    rw [mul_as a b c, Nat.mul_add]

theorem mul_rc (a b c : Nat) : a * b * c = a * c * b := by
  rw [mul_as, Nat.mul_comm b c, ← mul_as]

theorem sq_one (n : Nat) : (n * 6 + 1) * (n * 6 + 1) = 1 + (n * (n * 6 + 1) + n) * 6 := by
  rw [Nat.succ_mul, mul_rc, ← Nat.add_assoc, ← add_mul', Nat.add_comm]

theorem sq_five (n : Nat) : (n * 6 + 5) * (n * 6 + 5) = 1 + (n * (n * 6 + 5) + (5 * n + 4)) * 6 := by
  have e : 5 * (n * 6 + 5) = (5 * n + 4) * 6 + 1 := by
    rw [Nat.mul_add, ← mul_as, add_mul']
  rw [add_mul' (n * 6) 5, e, mul_rc, ← Nat.add_assoc, ← add_mul', Nat.add_comm]

/-- **the powers `m = 6 n + 1` and `6 n + 5` are one to one on the classes** -/
theorem pow_one_three {m n : Nat} (h : m = n * 6 + 1 ∨ m = n * 6 + 5) {s t : List G} :
    QEq (sc m s) (sc m t) ↔ QEq s t := by
  refine Iff.trans qeq_iff (Iff.trans ?_ qeq_iff.symm)
  cases h with
  | inl h =>
    have e : kk (n * 3) * kk (n * 3) = 1 + (n * (n * 6 + 1) + n) * (kk 1 + kk 1) := by
      rw [kk_one]
      exact sq_one n
    rw [h, ← kk_one]
    exact ag_sc_inj e
  | inr h =>
    have e : kk (n * 3 + 2) * kk (n * 3 + 2) = 1 + (n * (n * 6 + 5) + (5 * n + 4)) * (kk 1 + kk 1) := by
      rw [kk_five]
      exact sq_five n
    rw [h, ← kk_five]
    exact ag_sc_inj e

/-- **the powers `m = 6 n + 3` identify exactly what the heap identifies**: one length and one permutation -/
theorem pow_heap_three {m n : Nat} (h : m = n * 6 + 3) {s t : List G} :
    QEq (sc m s) (sc m t) ↔ hp s = hp t ∧ s.length = t.length := by
  refine Iff.trans qeq_iff ?_
  have e : kk (n * 3 + 1) = kk n * kk 1 := by
    show kk (n * 3 + 1) = kk n * 3
    rw [kk_three, kk_mul_l, Nat.mul_comm]
  rw [h, ← kk_three]
  refine Iff.trans (ag_heap e) ⟨fun h => ⟨pe_iff.1 h.1, h.2⟩, fun h => ⟨pe_iff.2 h.1, h.2⟩⟩

#print axioms qeq_of_kd
#print axioms qeq_iff
#print axioms pe_swp
#print axioms pe_rep
#print axioms pe_hp
#print axioms hp_app
#print axioms pe_iff
#print axioms kk_one
#print axioms kk_five
#print axioms kk_three
#print axioms mul_as
#print axioms mul_rc
#print axioms sq_one
#print axioms sq_five
#print axioms pow_one_three
#print axioms pow_heap_three

end Tristar3.Bridge
