module

public import Q6Free

/-!
# Bridge: the core with a table of clauses over any involutory quandle, and the group it presents

**A bridge**: this file is not a kernel file. The letters are the elements of an involutory quandle `X` (`Qd`): at each
letter `a` an involution `tw a` that fixes `a`, with `tw (tw a b) = tw a . tw b . tw a`. The words are the ternary terms
over the letters (`Wd`), and the exponent is an odd number `k = 2 j + 1` (`kk j`).

* `KD`: the tie that the core derives from the clauses `b a^k ~ a^k (tw a b)` in front of every word, at every ordered
  pair of letters, from `a^(2k) ~ b^(2k)` in front of every word, and from a finite list `P` of premises, two words each:
  the least relation that holds the five rules of the core and all of these.
* `GE`: equality in the group with the generators `X` and the same relations, the premises among them, read on strings of
  letters and inverses of letters: the least congruence.
* `kd_str`: two words of one string are tied.
* `kd_iff`: **two words are tied exactly when their strings are equal in that group**. From left to right, a group holds
  the core and the relations (`ge_of_kd`). From right to left the inverse of a letter `a` is read as `a^(2k-1)`, and each
  such reading adds one lap `a^(2k)`, which is central; the laps are cancelled at the end (`ts_of_ge`).
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
namespace Qn

/-! ## Letters, words, strings -/

set_option genInjectivity false in
/-- an involutory quandle: at each letter an involution that fixes it, the involutions carried by one another; and a test
of equality of letters -/
structure Qd (X : Type) where
  tw : X → X → X
  self : ∀ a, tw a a = a
  invol : ∀ a b, tw a (tw a b) = b
  dist : ∀ a b c, tw (tw a b) c = tw a (tw b (tw a c))
  same : X → X → Bool
  same_eq : ∀ {a b}, same a b = true → a = b
  same_self : ∀ a, same a a = true

set_option genInjectivity false in
/-- the words over a set of letters: a letter, or the operation at three words -/
inductive Wd (X : Type) : Type where
  | lf (a : X)
  | tri (u c v : Wd X)

/-- the string of letters of a word -/
def st {X : Type} : Wd X → List X
  | .lf a => [a]
  | .tri u c v => st u ++ (st c ++ st v)

/-- a letter `n` times -/
def rp {X : Type} (a : X) : Nat → List X
  | 0 => []
  | n + 1 => a :: rp a n

/-- a letter `2 n` times in front of a word -/
def fr {X : Type} (a : X) : Nat → Wd X → Wd X
  | 0, w => w
  | n + 1, w => .tri (.lf a) (.lf a) (fr a n w)

/-- each letter `a` of a word written as `a^(2 i + 1)` -/
def sW {X : Type} (i : Nat) : Wd X → Wd X
  | .lf a => fr a i (.lf a)
  | .tri u c v => .tri (sW i u) (sW i c) (sW i v)

/-- the exponent, an odd number -/
def kk (j : Nat) : Nat := j + j + 1

/-! ## The tie, and the group -/

/-- the least relation on words that holds the core, the clauses of the quandle at the exponent `k`, the ties of the
`2k`-th powers, and the premises -/
inductive KD {X : Type} (q : Qd X) (j : Nat) (P : List (Wd X × Wd X)) : Wd X → Wd X → Prop where
  | carry {u v : Wd X} (a c : Wd X) : KD q j P u v → KD q j P (.tri a u c) (.tri a v c)
  | pullF {a b u v : Wd X} : KD q j P (.tri a b u) (.tri a b v) → KD q j P u v
  | pullB {a b u v : Wd X} : KD q j P (.tri u a b) (.tri v a b) → KD q j P u v
  | meet {a b c : Wd X} : KD q j P a c → KD q j P b c → KD q j P a b
  | nest (a b l d e : Wd X) : KD q j P (.tri (.tri a b l) d e) (.tri a (.tri b l d) e)
  | tab (a b : X) (w : Wd X) :
      KD q j P (.tri (.lf b) (.lf a) (fr a j w)) (fr a j (.tri (.lf a) (.lf (q.tw a b)) w))
  | lap (a b : X) (w : Wd X) : KD q j P (fr a (kk j) w) (fr b (kk j) w)
  | prem {p : Wd X × Wd X} : p ∈ P → KD q j P p.1 p.2

/-- a letter, or with `true` its inverse -/
abbrev Sg (X : Type) : Type := X × Bool

/-- a string of letters as a string of letters and inverses -/
def ps {X : Type} : List X → List (Sg X)
  | [] => []
  | a :: s => (a, false) :: ps s

/-- the relations of the group: a letter and its inverse, the clauses, the `2k`-th powers, the premises -/
inductive GR {X : Type} (q : Qd X) (j : Nat) (P : List (Wd X × Wd X)) : List (Sg X) → List (Sg X) → Prop where
  | inv (a : X) (e : Bool) : GR q j P [(a, e), (a, !e)] []
  | tab (a b : X) : GR q j P (ps (b :: rp a (kk j))) (ps (rp a (kk j) ++ [q.tw a b]))
  | lap (a b : X) : GR q j P (ps (rp a (kk j + kk j))) (ps (rp b (kk j + kk j)))
  | prem {p : Wd X × Wd X} : p ∈ P → GR q j P (ps (st p.1)) (ps (st p.2))

/-- equality in the group with these relations: the least congruence on strings of letters and inverses -/
inductive GE {X : Type} (q : Qd X) (j : Nat) (P : List (Wd X × Wd X)) : List (Sg X) → List (Sg X) → Prop where
  | refl (s : List (Sg X)) : GE q j P s s
  | rel (l r : List (Sg X)) {s t : List (Sg X)} : GR q j P s t → GE q j P (l ++ (s ++ r)) (l ++ (t ++ r))
  | symm {s t : List (Sg X)} : GE q j P s t → GE q j P t s
  | trans {s t r : List (Sg X)} : GE q j P s t → GE q j P t r → GE q j P s r

/-! ## Strings -/

section lists
variable {A : Type}

theorem ap_as : ∀ (a b c : List A), a ++ b ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (ap_as a b c)

theorem ap_nil : ∀ (a : List A), a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (x :: ·) (ap_nil a)

theorem rp_add (a : A) (m : Nat) : ∀ (n : Nat), rp a (n + m) = rp a n ++ rp a m
  | 0 => congrArg (rp a) (Nat.zero_add m)
  | n + 1 => by
    rw [Nat.succ_add]
    exact congrArg (a :: ·) (rp_add a m n)

theorem rp_snoc (a : A) (n : Nat) : rp a n ++ [a] = a :: rp a n := by
  have k := rp_add a 1 n
  have e : rp a (n + 1) = a :: rp a n := rfl
  exact k.symm.trans e

theorem ps_app : ∀ (s t : List A), ps (s ++ t) = ps s ++ ps t
  | [], _ => rfl
  | a :: s, t => congrArg ((a, false) :: ·) (ps_app s t)

/-- the parity of the length of a string: `true` when it is odd -/
def od : List A → Bool
  | [] => false
  | _ :: s => !(od s)

theorem od_app : ∀ (s t : List A), od (s ++ t) = (od s != od t)
  | [], t => by
    show od t = (false != od t)
    cases od t <;> rfl
  | a :: s, t => by
    show (!(od (s ++ t))) = ((!(od s)) != od t)
    rw [od_app s t]
    cases od s <;> cases od t <;> rfl

theorem od_rp2 (a : A) : ∀ (n : Nat), od (rp a (n + n)) = false
  | 0 => rfl
  | n + 1 => by
    have e : n + 1 + (n + 1) = (n + n) + 1 + 1 := congrArg (· + 1) (Nat.add_right_comm n 1 n)
    rw [e]
    show (!(!(od (rp a (n + n))))) = false
    rw [od_rp2 a n]
    rfl

theorem od_rpk (a : A) (j : Nat) : od (rp a (kk j)) = true := by
  show (!(od (rp a (j + j)))) = true
  rw [od_rp2]
  rfl

theorem st_od : ∀ (u : Wd A), od (st u) = true
  | .lf _ => rfl
  | .tri u c v => by
    show od (st u ++ (st c ++ st v)) = true
    rw [od_app, od_app, st_od u, st_od c, st_od v]
    rfl

theorem st_fr (a : A) (w : Wd A) : ∀ (n : Nat), st (fr a n w) = rp a (n + n) ++ st w
  | 0 => rfl
  | n + 1 => by
    have e : n + 1 + (n + 1) = (n + n) + 1 + 1 := congrArg (· + 1) (Nat.add_right_comm n 1 n)
    rw [e]
    show [a] ++ ([a] ++ st (fr a n w)) = _
    rw [st_fr a w n]
    rfl

end lists

/-! ## The core: the string decides the tie -/

section core
variable {X : Type} {q : Qd X} {j : Nat} {P : List (Wd X × Wd X)}

theorem kd_refl (u : Wd X) : KD q j P u u :=
  .pullF (a := .tri u u u) (b := u) (.meet (.nest u u u u u) (.nest u u u u u))

theorem kd_symm {a b : Wd X} (h : KD q j P a b) : KD q j P b a := .meet (kd_refl b) h

theorem kd_trans {a b c : Wd X} (h : KD q j P a b) (k : KD q j P b c) : KD q j P a c := .meet h (kd_symm k)

theorem kd_n23 (a b c d e : Wd X) : KD q j P (.tri a (.tri b c d) e) (.tri a b (.tri c d e)) :=
  .pullB (a := a) (b := a) (kd_trans (kd_trans (.nest a (.tri b c d) e a a) (.carry a a (.nest b c d e a)))
    (kd_symm (.nest a b (.tri c d e) a a)))

theorem kd_glue (a b c d e : Wd X) : KD q j P (.tri (.tri a b c) d e) (.tri a b (.tri c d e)) :=
  kd_trans (.nest a b c d e) (kd_n23 a b c d e)

theorem kd_c3 {u v : Wd X} (a b : Wd X) (h : KD q j P u v) : KD q j P (.tri a b u) (.tri a b v) :=
  .pullB (a := a) (b := a) (kd_trans (.nest a b u a a) (kd_trans (.carry a a (.carry b a h))
    (kd_symm (.nest a b v a a))))

theorem kd_c1 {u v : Wd X} (b c : Wd X) (h : KD q j P u v) : KD q j P (.tri u b c) (.tri v b c) :=
  .pullF (a := b) (b := b) (kd_trans (kd_symm (kd_n23 b b u b c)) (kd_trans (.carry b c (.carry b b h))
    (kd_n23 b b v b c)))

set_option genInjectivity false in
/-- the word read up to a place, or a word and one letter more -/
inductive Rs (X : Type) : Type where
  | w (u : Wd X)
  | p (u : Wd X) (c : X)

/-- one more letter read -/
def nx : Rs X → X → Rs X
  | .w u, a => .p u a
  | .p u c, a => .w (.tri u (.lf c) (.lf a))

/-- a string read -/
def rd : Rs X → List X → Rs X
  | s, [] => s
  | s, a :: r => rd (nx s a) r

theorem rd_app : ∀ (s : Rs X) (l r : List X), rd s (l ++ r) = rd (rd s l) r
  | _, [], _ => rfl
  | s, a :: l, r => rd_app (nx s a) l r

/-- the string of what is read -/
def sr : Rs X → List X
  | .w u => st u
  | .p u c => st u ++ [c]

theorem sr_nx : ∀ (s : Rs X) (a : X), sr (nx s a) = sr s ++ [a]
  | .w _, _ => rfl
  | .p u c, a => (ap_as (st u) [c] [a]).symm

theorem sr_rd : ∀ (s : Rs X) (l : List X), sr (rd s l) = sr s ++ l
  | s, [] => (ap_nil _).symm
  | s, a :: l => by
    show sr (rd (nx s a) l) = _
    rw [sr_rd, sr_nx, ap_as]
    rfl

/-- a word read after a word, and after a word and a letter -/
theorem rd_word : ∀ (v : Wd X),
    (∀ u : Wd X, ∃ u' c, rd (.w u) (st v) = .p u' c ∧ ∀ w, KD q j P (.tri u v w) (.tri u' (.lf c) w)) ∧
    (∀ (u : Wd X) (c : X), ∃ u', rd (.p u c) (st v) = .w u' ∧ KD q j P (.tri u (.lf c) v) u')
  | .lf a => ⟨fun u => ⟨u, a, rfl, fun _ => kd_refl _⟩, fun _ _ => ⟨_, rfl, kd_refl _⟩⟩
  | .tri v1 v2 v3 => by
    refine ⟨fun u => ?_, fun u c => ?_⟩
    · obtain ⟨u1, c1, e1, h1⟩ := (rd_word v1).1 u
      obtain ⟨u2, e2, h2⟩ := (rd_word v2).2 u1 c1
      obtain ⟨u3, c3, e3, h3⟩ := (rd_word v3).1 u2
      refine ⟨u3, c3, ?_, fun w => ?_⟩
      · show rd _ (st v1 ++ (st v2 ++ st v3)) = _
        rw [rd_app, rd_app, e1, e2, e3]
      · exact kd_trans (kd_symm (.nest u v1 v2 v3 w)) (kd_trans (kd_c1 v3 w (kd_trans (h1 v2) h2)) (h3 w))
    · obtain ⟨u1, e1, h1⟩ := (rd_word v1).2 u c
      obtain ⟨u2, c2, e2, h2⟩ := (rd_word v2).1 u1
      obtain ⟨u3, e3, h3⟩ := (rd_word v3).2 u2 c2
      refine ⟨u3, ?_, ?_⟩
      · show rd _ (st v1 ++ (st v2 ++ st v3)) = _
        rw [rd_app, rd_app, e1, e2, e3]
      · exact kd_trans (kd_symm (kd_glue u (.lf c) v1 v2 v3))
          (kd_trans (kd_c1 v2 v3 h1) (kd_trans (h2 v3) h3))

/-- the first letter of a word -/
def hd : Wd X → X
  | .lf a => a
  | .tri u _ _ => hd u

/-- **two words of one string are tied** -/
theorem kd_str {u v : Wd X} (h : st u = st v) : KD q j P u v := by
  obtain ⟨u', e, k⟩ := (rd_word (q := q) (j := j) (P := P) u).2 u (hd u)
  obtain ⟨v', e', k'⟩ := (rd_word (q := q) (j := j) (P := P) v).2 u (hd u)
  rw [h, e'] at e
  have i : v' = u' := by
    injection e
  rw [i] at k'
  exact .pullF (.meet k k')

/-- a string of odd length is the string of a word -/
theorem st_ex : ∀ {s : List X}, od s = true → ∃ u, st u = s
  | [], h => Bool.noConfusion h
  | a :: s, h => by
    have g : ∀ (s : List X) (t : Rs X), (od s = false → ∀ u, t = .w u → ∃ u', rd t s = .w u') ∧
        (od s = true → ∀ u c, t = .p u c → ∃ u', rd t s = .w u') := by
      intro s
      induction s with
      | nil => exact fun t => ⟨fun _ u e => ⟨u, e⟩, fun h => Bool.noConfusion h⟩
      | cons b s ih =>
        intro t
        refine ⟨fun h u e => ?_, fun h u c e => ?_⟩
        · have o : od s = true := by
            change (!(od s)) = false at h
            cases k : od s with
            | true => rfl
            | false => rw [k] at h; exact Bool.noConfusion h
          exact (ih (nx t b)).2 o u b (by rw [e]; rfl)
        · have o : od s = false := by
            change (!(od s)) = true at h
            cases k : od s with
            | false => rfl
            | true => rw [k] at h; exact Bool.noConfusion h
          exact (ih (nx t b)).1 o (.tri u (.lf c) (.lf b)) (by rw [e]; rfl)
    have o : od s = false := by
      change (!(od s)) = true at h
      cases k : od s with
      | false => rfl
      | true => rw [k] at h; exact Bool.noConfusion h
    obtain ⟨u, e⟩ := (g s (.w (.lf a))).1 o _ rfl
    refine ⟨u, ?_⟩
    have k := sr_rd (.w (.lf a)) s
    rw [e] at k
    exact k

end core

/-! ## Strings tied in every context -/

section strings
variable {X : Type} (q : Qd X) (j : Nat) (P : List (Wd X × Wd X))

/-- two strings of one parity, tied in every context that makes them words -/
def TS (s t : List X) : Prop :=
  od s = od t ∧ ∀ (l r : List X) (u v : Wd X), st u = l ++ (s ++ r) → st v = l ++ (t ++ r) → KD q j P u v

variable {q j P}

theorem ts_refl (s : List X) : TS q j P s s := ⟨rfl, fun _ _ _ _ e f => kd_str (e.trans f.symm)⟩

theorem ts_symm {s t : List X} (h : TS q j P s t) : TS q j P t s :=
  ⟨h.1.symm, fun l r u v e f => kd_symm (h.2 l r v u f e)⟩

theorem ts_trans {s t r : List X} (h : TS q j P s t) (k : TS q j P t r) : TS q j P s r :=
  ⟨h.1.trans k.1, fun l m u v e f => by
    have o : od (l ++ (t ++ m)) = true := by
      rw [od_app, od_app, ← h.1, ← od_app, ← od_app, ← e]
      exact st_od u
    obtain ⟨w, i⟩ := st_ex o
    exact kd_trans (h.2 l m u w e i) (k.2 l m w v i f)⟩

theorem ts_ctx (l r : List X) {s t : List X} (h : TS q j P s t) : TS q j P (l ++ (s ++ r)) (l ++ (t ++ r)) :=
  ⟨by rw [od_app, od_app, od_app, od_app, h.1], fun l' r' u v e f =>
    h.2 (l' ++ l) (r ++ r') u v (by rw [e, ap_as, ap_as, ap_as]) (by rw [f, ap_as, ap_as, ap_as])⟩

theorem ts_l (l : List X) {s t : List X} (h : TS q j P s t) : TS q j P (l ++ s) (l ++ t) := by
  have k := ts_ctx l [] h
  rw [ap_nil, ap_nil] at k
  exact k

theorem ts_r (r : List X) {s t : List X} (h : TS q j P s t) : TS q j P (s ++ r) (t ++ r) := ts_ctx [] r h

theorem ts_of_eq {s t : List X} (h : s = t) : TS q j P s t := h ▸ ts_refl s

/-- a word tied behind a word and in front of one, at two letters more on each side, is tied -/
theorem kd_mid {c d u v : Wd X} (h : KD q j P (.tri c u d) (.tri c v d)) : KD q j P u v := by
  have k := KD.carry c d h
  have g : ∀ w : Wd X, KD q j P (.tri c c (.tri w d d)) (.tri c (.tri c w d) d) := fun w => kd_str (by
    show st c ++ (st c ++ (st w ++ (st d ++ st d))) = st c ++ ((st c ++ (st w ++ st d)) ++ st d)
    rw [ap_as, ap_as])
  exact .pullB (.pullF (kd_trans (g u) (kd_trans k (kd_symm (g v)))))

/-- the ties of two prefixes of even length in front of every word -/
theorem ts_even {L R : List X} (oL : od L = false) (oR : od R = false) (A B : Wd X → Wd X)
    (hA : ∀ w, st (A w) = L ++ st w) (hB : ∀ w, st (B w) = R ++ st w) (h : ∀ w, KD q j P (A w) (B w)) :
    TS q j P L R := by
  refine ⟨oL.trans oR.symm, fun l r u v e f => ?_⟩
  have o := st_od u
  rw [e, od_app, od_app, oL] at o
  cases ol : od l with
  | false =>
    have or : od r = true := by
      rw [ol] at o
      cases k : od r with
      | true => rfl
      | false => rw [k] at o; exact Bool.noConfusion o
    obtain ⟨w, ew⟩ := st_ex or
    let c : X := hd u
    have oc : od (c :: l) = true := by
      show (!(od l)) = true
      rw [ol]
      rfl
    obtain ⟨p, ep⟩ := st_ex oc
    have g1 : KD q j P (.tri (.lf c) (.lf c) u) (.tri (.lf c) p (A w)) := kd_str (by
      show [c] ++ ([c] ++ st u) = [c] ++ (st p ++ st (A w))
      rw [e, ep, hA, ew]
      rfl)
    have g2 : KD q j P (.tri (.lf c) (.lf c) v) (.tri (.lf c) p (B w)) := kd_str (by
      show [c] ++ ([c] ++ st v) = [c] ++ (st p ++ st (B w))
      rw [f, ep, hB, ew]
      rfl)
    exact .pullF (kd_trans g1 (kd_trans (kd_c3 _ _ (h w)) (kd_symm g2)))
  | true =>
    have or : od r = false := by
      rw [ol] at o
      cases k : od r with
      | false => rfl
      | true => rw [k] at o; exact Bool.noConfusion o
    obtain ⟨p, ep⟩ := st_ex ol
    let d : X := hd u
    have od' : od (r ++ [d]) = true := by
      rw [od_app, or]
      rfl
    obtain ⟨w, ew⟩ := st_ex od'
    have g1 : KD q j P (.tri u (.lf d) (.lf d)) (.tri p (A w) (.lf d)) := kd_str (by
      show st u ++ ([d] ++ [d]) = st p ++ (st (A w) ++ [d])
      rw [e, ep, hA, ew, ap_as, ap_as, ap_as, ap_as])
    have g2 : KD q j P (.tri v (.lf d) (.lf d)) (.tri p (B w) (.lf d)) := kd_str (by
      show st v ++ ([d] ++ [d]) = st p ++ (st (B w) ++ [d])
      rw [f, ep, hB, ew, ap_as, ap_as, ap_as, ap_as])
    exact .pullB (kd_trans g1 (kd_trans (.carry _ _ (h w)) (kd_symm g2)))

/-- a tie of two words, in every context -/
theorem ts_word {x y : Wd X} (h : KD q j P x y) : TS q j P (st x) (st y) := by
  refine ⟨(st_od x).trans (st_od y).symm, fun l r u v e f => ?_⟩
  have o := st_od u
  rw [e, od_app, od_app, st_od x] at o
  let c : X := hd u
  cases ol : od l with
  | true =>
    have or : od r = true := by
      rw [ol] at o
      cases k : od r with
      | true => rfl
      | false => rw [k] at o; exact Bool.noConfusion o
    obtain ⟨p, ep⟩ := st_ex ol
    obtain ⟨w, ew⟩ := st_ex or
    refine kd_trans (kd_str (v := .tri p x w) ?_) (kd_trans (.carry p w h) (kd_str ?_))
    · show st u = st p ++ (st x ++ st w)
      rw [e, ep, ew]
    · show st p ++ (st y ++ st w) = st v
      rw [f, ep, ew]
  | false =>
    have or : od r = false := by
      rw [ol] at o
      cases k : od r with
      | false => rfl
      | true => rw [k] at o; exact Bool.noConfusion o
    have oc : od (c :: l) = true := by
      show (!(od l)) = true
      rw [ol]
      rfl
    have od' : od (r ++ [c]) = true := by
      rw [od_app, or]
      rfl
    obtain ⟨p, ep⟩ := st_ex oc
    obtain ⟨w, ew⟩ := st_ex od'
    refine kd_mid (c := .lf c) (d := .lf c) (kd_trans (kd_str (v := .tri p x w) ?_)
      (kd_trans (.carry p w h) (kd_str ?_)))
    · show [c] ++ (st u ++ [c]) = st p ++ (st x ++ st w)
      rw [e, ep, ew, ap_as, ap_as]
      rfl
    · show st p ++ (st y ++ st w) = [c] ++ (st v ++ [c])
      rw [f, ep, ew, ap_as, ap_as]
      rfl

theorem kd_of_ts {u v : Wd X} (h : TS q j P (st u) (st v)) : KD q j P u v :=
  h.2 [] [] u v (ap_nil _).symm (ap_nil _).symm

/-! ## The clauses on strings; the lap is central -/

/-- the clause: `b a^k ~ a^k (tw a b)` -/
theorem ts_tab (a b : X) : TS q j P (b :: rp a (kk j)) (rp a (kk j) ++ [q.tw a b]) := by
  have e : rp a (kk j) = rp a (j + j) ++ [a] := (rp_snoc a (j + j)).symm
  refine ts_even ?_ ?_ (fun w => .tri (.lf b) (.lf a) (fr a j w)) (fun w => fr a j (.tri (.lf a) (.lf (q.tw a b)) w))
    (fun w => ?_) (fun w => ?_) (fun w => .tab a b w)
  · show (!(od (rp a (kk j)))) = false
    rw [od_rpk]
    rfl
  · rw [od_app, od_rpk]
    rfl
  · show [b] ++ ([a] ++ st (fr a j w)) = _
    rw [st_fr]
    rfl
  · show st (fr a j (.tri (.lf a) (.lf (q.tw a b)) w)) = _
    rw [st_fr, e, ap_as, ap_as]
    rfl

/-- the laps of two letters are tied -/
theorem ts_lap (a b : X) : TS q j P (rp a (kk j + kk j)) (rp b (kk j + kk j)) :=
  ts_even (od_rp2 a _) (od_rp2 b _) (fr a (kk j)) (fr b (kk j)) (fun w => st_fr a w _) (fun w => st_fr b w _)
    (fun w => .lap a b w)

/-- a `k`-th power passes a letter to its left: `a^k c ~ (tw a c) a^k` -/
theorem ts_pass (a c : X) : TS q j P (rp a (kk j) ++ [c]) (q.tw a c :: rp a (kk j)) := by
  have k := ts_tab (q := q) (j := j) (P := P) a (q.tw a c)
  rw [q.invol] at k
  exact ts_symm k

/-- the lap passes a letter -/
theorem ts_cen (a c : X) : TS q j P (rp a (kk j + kk j) ++ [c]) (c :: rp a (kk j + kk j)) := by
  rw [rp_add, ap_as]
  refine ts_trans (ts_l _ (ts_pass a c)) ?_
  have k := ts_r (rp a (kk j)) (ts_pass (q := q) (j := j) (P := P) a (q.tw a c))
  rw [q.invol, ap_as] at k
  exact k

/-- the laps, `n` of them, at the letter `z` -/
def lp (j : Nat) (z : X) : Nat → List X
  | 0 => []
  | n + 1 => rp z (kk j + kk j) ++ lp j z n

theorem lp_add (z : X) (m : Nat) : ∀ n : Nat, lp j z (n + m) = lp j z n ++ lp j z m
  | 0 => congrArg (lp j z) (Nat.zero_add m)
  | n + 1 => by
    rw [Nat.succ_add]
    show _ ++ lp j z (n + m) = (_ ++ lp j z n) ++ lp j z m
    rw [lp_add z m n, ap_as]

theorem lap_str (z : X) : ∀ s : List X, TS q j P (rp z (kk j + kk j) ++ s) (s ++ rp z (kk j + kk j))
  | [] => ts_of_eq (ap_nil _)
  | c :: s => by
    have k := ts_r s (ts_cen (q := q) (j := j) (P := P) z c)
    rw [ap_as] at k
    exact ts_trans k (ts_l [c] (lap_str z s))

/-- the laps pass a string -/
theorem lp_str (z : X) (s : List X) : ∀ n : Nat, TS q j P (lp j z n ++ s) (s ++ lp j z n)
  | 0 => ts_of_eq (ap_nil _).symm
  | n + 1 => by
    show TS q j P ((rp z (kk j + kk j) ++ lp j z n) ++ s) (s ++ (rp z (kk j + kk j) ++ lp j z n))
    rw [ap_as]
    refine ts_trans (ts_l _ (lp_str z s n)) ?_
    rw [← ap_as, ← ap_as]
    exact ts_r _ (lap_str z s)

theorem fr_cancel (z : X) {u v : Wd X} : ∀ n : Nat, KD q j P (fr z n u) (fr z n v) → KD q j P u v
  | 0, h => h
  | n + 1, h => fr_cancel z n (.pullF h)

/-- the laps in front of a word -/
theorem lp_word (z : X) (u : Wd X) : ∀ n : Nat, ∃ m, ∀ w : Wd X, st w = lp j z n ++ st u ↔ st w = st (fr z m u)
  | 0 => ⟨0, fun _ => Iff.rfl⟩
  | n + 1 => by
    obtain ⟨m, h⟩ := lp_word z u n
    refine ⟨kk j + m, fun w => ?_⟩
    have k := (h (fr z m u)).2 rfl
    have e : st (fr z (kk j + m) u) = (rp z (kk j + kk j) ++ lp j z n) ++ st u := by
      rw [ap_as, ← k, st_fr, st_fr, ← ap_as, ← rp_add]
      rw [Nat.add_add_add_comm]
    rw [e]
    exact Iff.rfl

/-- laps are cancelled -/
theorem lp_cancel (z : X) (n : Nat) {s t : List X} (h : TS q j P (lp j z n ++ s) (lp j z n ++ t)) : TS q j P s t := by
  refine ⟨?_, fun l r u v e f => ?_⟩
  · have o := h.1
    rw [od_app, od_app] at o
    revert o
    cases od (lp j z n) <;> cases od s <;> cases od t <;> intro o <;> first | rfl | (cases o; done)
  · have g : ∀ s : List X, TS q j P (lp j z n ++ (l ++ (s ++ r))) (l ++ ((lp j z n ++ s) ++ r)) := fun s => by
      have k := ts_r (s ++ r) (lp_str (q := q) (j := j) (P := P) z l n)
      rw [ap_as, ap_as] at k
      rw [ap_as]
      exact k
    have k := ts_trans (g s) (ts_trans (ts_ctx l r h) (ts_symm (g t)))
    rw [← e, ← f] at k
    obtain ⟨m, hm⟩ : ∃ m, lp j z n = rp z (m + m) := by
      clear h g k
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨kk j + m, ?_⟩
        show rp z (kk j + kk j) ++ lp j z n = _
        rw [hm, ← rp_add, Nat.add_add_add_comm]
    rw [hm, ← st_fr, ← st_fr] at k
    exact fr_cancel z m (kd_of_ts k)

/-! ## The inverses read as powers -/

/-- the inverse of a letter `a` read as `a^(2k-1)` -/
def pos (j : Nat) : List (Sg X) → List X
  | [] => []
  | (a, false) :: s => a :: pos j s
  | (a, true) :: s => rp a (j + j + kk j) ++ pos j s

/-- the number of inverses -/
def nb : List (Sg X) → Nat
  | [] => 0
  | (_, false) :: s => nb s
  | (_, true) :: s => nb s + 1

theorem pos_app : ∀ (s t : List (Sg X)), pos j (s ++ t) = pos j s ++ pos j t
  | [], _ => rfl
  | (a, false) :: s, t => congrArg (a :: ·) (pos_app s t)
  | (a, true) :: s, t => by
    show _ ++ pos j (s ++ t) = (_ ++ pos j s) ++ pos j t
    rw [pos_app s t, ap_as]

theorem nb_app : ∀ (s t : List (Sg X)), nb (s ++ t) = nb s + nb t
  | [], _ => (Nat.zero_add _).symm
  | (a, false) :: s, t => nb_app s t
  | (a, true) :: s, t => by
    show nb (s ++ t) + 1 = nb s + 1 + nb t
    rw [nb_app s t, Nat.add_right_comm]

theorem pos_ps : ∀ s : List X, pos j (ps s) = s
  | [] => rfl
  | a :: s => congrArg (a :: ·) (pos_ps s)

theorem nb_ps : ∀ s : List X, nb (ps s) = 0
  | [] => rfl
  | _ :: s => nb_ps s

theorem lap_eq (a : X) : a :: rp a (j + j + kk j) = rp a (kk j + kk j) := by
  show rp a (j + j + kk j + 1) = _
  exact congrArg (rp a) (Nat.add_right_comm (j + j) (kk j) 1)

theorem lap_eq' (a : X) : rp a (j + j + kk j) ++ [a] = rp a (kk j + kk j) := (rp_snoc a _).trans (lap_eq a)

/-- a relation of the group, read with its laps -/
theorem ts_gr (z : X) {s t : List (Sg X)} (h : GR q j P s t) :
    TS q j P (lp j z (nb t) ++ pos j s) (lp j z (nb s) ++ pos j t) := by
  cases h with
  | inv a e =>
    cases e with
    | false =>
      show TS q j P (a :: (rp a (j + j + kk j) ++ [])) ((rp z (kk j + kk j) ++ []) ++ [])
      rw [ap_nil, ap_nil, ap_nil, lap_eq]
      exact ts_lap a z
    | true =>
      show TS q j P (rp a (j + j + kk j) ++ [a]) ((rp z (kk j + kk j) ++ []) ++ [])
      rw [ap_nil, ap_nil, lap_eq']
      exact ts_lap a z
  | tab a b =>
    rw [nb_ps, nb_ps, pos_ps, pos_ps]
    exact ts_tab a b
  | lap a b =>
    rw [nb_ps, nb_ps, pos_ps, pos_ps]
    exact ts_lap a b
  | @prem p h =>
    rw [nb_ps, nb_ps, pos_ps, pos_ps]
    exact ts_word (.prem h)

/-- laps moved from inside a string to its front, two lots of them -/
theorem lp_out (z : X) (m n : Nat) (l s r : List X) :
    TS q j P (lp j z (m + n) ++ (l ++ (s ++ r))) (lp j z m ++ (l ++ ((lp j z n ++ s) ++ r))) := by
  rw [lp_add, ap_as]
  refine ts_l _ ?_
  have k := ts_r (s ++ r) (lp_str (q := q) (j := j) (P := P) z l n)
  rw [ap_as, ap_as] at k
  rw [ap_as]
  exact k

/-- **strings equal in the group are tied, each beside the laps of the other** -/
theorem ts_of_ge (z : X) {s t : List (Sg X)} (h : GE q j P s t) :
    TS q j P (lp j z (nb t) ++ pos j s) (lp j z (nb s) ++ pos j t) := by
  induction h with
  | refl s => exact ts_refl _
  | @rel l r s t h =>
    rw [nb_app, nb_app, nb_app, nb_app, pos_app, pos_app, pos_app, pos_app]
    have e : ∀ x : Nat, nb l + (x + nb r) = (nb l + nb r) + x := fun x => by
      rw [Nat.add_comm x, Nat.add_assoc]
    rw [e, e]
    refine ts_trans (lp_out z _ _ _ _ _) (ts_trans (ts_l _ (ts_ctx _ _ (ts_gr z h))) ?_)
    exact ts_symm (lp_out z _ _ _ _ _)
  | symm _ ih => exact ts_symm ih
  | @trans s t r _ _ ih ih' =>
    refine lp_cancel z (nb t) ?_
    have a := ts_l (lp j z (nb r)) ih
    have b := ts_l (lp j z (nb s)) ih'
    rw [← ap_as, ← ap_as, ← lp_add, ← lp_add] at a b
    rw [← ap_as, ← ap_as, ← lp_add, ← lp_add, Nat.add_comm (nb t), Nat.add_comm (nb t)]
    rw [Nat.add_comm (nb s) (nb r)] at b
    exact ts_trans a b

/-! ## The group holds the rules -/

theorem ge_of_eq {s t : List (Sg X)} (h : s = t) : GE q j P s t := h ▸ .refl s

theorem ge_ctx (l r : List (Sg X)) {s t : List (Sg X)} (h : GE q j P s t) : GE q j P (l ++ (s ++ r)) (l ++ (t ++ r)) := by
  induction h with
  | refl s => exact .refl _
  | @rel l' r' s t h =>
    have e : ∀ x : List (Sg X), l ++ ((l' ++ (x ++ r')) ++ r) = (l ++ l') ++ (x ++ (r' ++ r)) := fun x => by
      rw [ap_as, ap_as, ap_as]
    rw [e, e]
    exact .rel _ _ h
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'

/-- the inverse of a string -/
def ivs : List (Sg X) → List (Sg X)
  | [] => []
  | (a, e) :: s => ivs s ++ [(a, !e)]

theorem ge_ivl : ∀ s : List (Sg X), GE q j P (ivs s ++ s) []
  | [] => .refl _
  | (a, e) :: s => by
    show GE q j P ((ivs s ++ [(a, !e)]) ++ ((a, e) :: s)) []
    rw [ap_as]
    have k := GE.rel (ivs s) s (GR.inv (q := q) (j := j) (P := P) a (!e))
    rw [Bool.not_not] at k
    exact .trans k (ge_ivl s)

theorem ge_ivr : ∀ s : List (Sg X), GE q j P (s ++ ivs s) []
  | [] => .refl _
  | (a, e) :: s => by
    have k := ge_ctx [(a, e)] [(a, !e)] (ge_ivr s)
    rw [ap_as] at k
    exact .trans k (.rel [] [] (GR.inv a e))

theorem ge_cl {l s t : List (Sg X)} (h : GE q j P (l ++ s) (l ++ t)) : GE q j P s t := by
  have g : ∀ s, GE q j P (ivs l ++ (l ++ s)) s := fun s => by
    have k := ge_ctx [] s (ge_ivl (q := q) (j := j) (P := P) l)
    rw [← ap_as]
    exact k
  have k := ge_ctx (ivs l) [] h
  rw [ap_nil, ap_nil] at k
  exact .trans (.symm (g s)) (.trans k (g t))

theorem ge_cr {r s t : List (Sg X)} (h : GE q j P (s ++ r) (t ++ r)) : GE q j P s t := by
  have g : ∀ s, GE q j P ((s ++ r) ++ ivs r) s := fun s => by
    have k := ge_ctx s [] (ge_ivr (q := q) (j := j) (P := P) r)
    rw [ap_nil, ap_nil, ap_nil] at k
    rw [ap_as]
    exact k
  exact .trans (.symm (g s)) (.trans (ge_ctx [] (ivs r) h) (g t))

/-- **tied words are equal in the group** -/
theorem ge_of_kd {u v : Wd X} (h : KD q j P u v) : GE q j P (ps (st u)) (ps (st v)) := by
  induction h with
  | carry a c _ ih =>
    show GE q j P (ps (st a ++ (_ ++ st c))) (ps (st a ++ (_ ++ st c)))
    rw [ps_app, ps_app, ps_app, ps_app]
    exact ge_ctx _ _ ih
  | @pullF a b u v _ ih =>
    change GE q j P (ps (st a ++ (st b ++ st u))) (ps (st a ++ (st b ++ st v))) at ih
    rw [ps_app, ps_app, ps_app, ps_app] at ih
    exact ge_cl (ge_cl ih)
  | @pullB a b u v _ ih =>
    change GE q j P (ps (st u ++ (st a ++ st b))) (ps (st v ++ (st a ++ st b))) at ih
    rw [ps_app (st u), ps_app (st v)] at ih
    exact ge_cr ih
  | meet _ _ ih ih' => exact .trans ih (.symm ih')
  | nest a b l d e =>
    refine ge_of_eq (congrArg ps ?_)
    show (st a ++ (st b ++ st l)) ++ (st d ++ st e) = st a ++ ((st b ++ (st l ++ st d)) ++ st e)
    rw [ap_as, ap_as, ap_as, ap_as]
  | tab a b w =>
    have e1 : st (.tri (.lf b) (.lf a) (fr a j w)) = [] ++ ((b :: rp a (kk j)) ++ st w) := by
      show [b] ++ ([a] ++ st (fr a j w)) = _
      rw [st_fr]
      rfl
    have e2 : st (fr a j (.tri (.lf a) (.lf (q.tw a b)) w)) = [] ++ ((rp a (kk j) ++ [q.tw a b]) ++ st w) := by
      have e : rp a (kk j) = rp a (j + j) ++ [a] := (rp_snoc a (j + j)).symm
      rw [st_fr, e, ap_as, ap_as]
      rfl
    rw [e1, e2, ps_app, ps_app, ps_app, ps_app]
    exact .rel _ _ (.tab a b)
  | lap a b w =>
    rw [st_fr, st_fr, ps_app, ps_app]
    exact ge_ctx [] _ (by
      have k := GE.rel [] [] (GR.lap (q := q) (j := j) (P := P) a b)
      rw [ap_nil, ap_nil] at k
      exact k)
  | prem h =>
    have k := GE.rel [] [] (GR.prem (q := q) (j := j) h)
    rw [ap_nil, ap_nil] at k
    exact k

/-- **the group reading**: the core, the clauses of an involutory quandle at an odd exponent and finitely many premises
derive a tie of two words exactly when their strings are equal in the group with these relations -/
theorem kd_iff {u v : Wd X} : KD q j P u v ↔ GE q j P (ps (st u)) (ps (st v)) :=
  ⟨ge_of_kd, fun h => by
    have k := ts_of_ge (hd u) h
    rw [nb_ps, nb_ps, pos_ps, pos_ps] at k
    exact kd_of_ts k⟩

end strings

#print axioms ap_as
#print axioms ap_nil
#print axioms rp_add
#print axioms rp_snoc
#print axioms ps_app
#print axioms od_app
#print axioms od_rp2
#print axioms od_rpk
#print axioms st_od
#print axioms st_fr
#print axioms kd_refl
#print axioms kd_symm
#print axioms kd_trans
#print axioms kd_n23
#print axioms kd_glue
#print axioms kd_c3
#print axioms kd_c1
#print axioms rd_app
#print axioms sr_nx
#print axioms sr_rd
#print axioms rd_word
#print axioms kd_str
#print axioms st_ex
#print axioms ts_refl
#print axioms ts_symm
#print axioms ts_trans
#print axioms ts_ctx
#print axioms ts_l
#print axioms ts_r
#print axioms ts_of_eq
#print axioms kd_mid
#print axioms ts_even
#print axioms ts_word
#print axioms kd_of_ts
#print axioms ts_tab
#print axioms ts_lap
#print axioms ts_pass
#print axioms ts_cen
#print axioms lp_add
#print axioms lap_str
#print axioms lp_str
#print axioms fr_cancel
#print axioms lp_word
#print axioms lp_cancel
#print axioms pos_app
#print axioms nb_app
#print axioms pos_ps
#print axioms nb_ps
#print axioms lap_eq
#print axioms lap_eq'
#print axioms ts_gr
#print axioms lp_out
#print axioms ts_of_ge
#print axioms ge_of_eq
#print axioms ge_ctx
#print axioms ge_ivl
#print axioms ge_ivr
#print axioms ge_cl
#print axioms ge_cr
#print axioms ge_of_kd
#print axioms kd_iff

end Qn

end Tristar3.Bridge
