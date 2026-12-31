module

public import MergeInj
public import Three

/-!
# Bridge: permutations of points as models of the rules, and what the rules do not derive

**A bridge**: this file is not a kernel file. Three one-to-one maps of the points `0, ..., n - 1` onto themselves, one for
each letter, read a string of letters as the letters applied one after another, the first one first (`mv`). The words
whose strings agree at every point form a relation that holds the five rules of the prelude that name no letter, and it
holds a cube clause when the clause holds at every point; so a tie that fails at a point is derived from no premises that
hold (`Md`, `sep5`, `sep11`).

* `cyclic_alone`: with the five rules, the three clauses of a rotation of the letters give no other clause; the maps
  `i ↦ 2 (i - f) + f` of the nineteen residues of 19, at `f = 0, 1, 12`.
* `clause_alone`: with the five rules, two clauses give no third one unless the three are those of a rotation; maps of the
  five residues of 5 or of the nineteen of 19.
* `mirror_fails`, `pull_fails`: **neither the reversal of a premise nor the cancellation of the fifth powers is a derived
  rule, at any odd length from five on**; two groups of 882 elements, on fourteen points.
* `d4_links`, `d4_apart`: `x³`, `y³` and two words of length 9 satisfy the Coxeter relations of the links of the tree `D4`, and
  the eleven rules with the commuting of the three arms keep the letters apart; twelve points.
* `a4_links`, `a4_apart`: the same at a path of four nodes, a tree `A4`; five points.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3 Qn

/-! ## Strings of letters as maps of points -/

section
variable {n : Nat} {g : G → Nat → Nat}

/-- a string read at a point, its first letter applied first -/
def mv (g : G → Nat → Nat) : List G → Nat → Nat
  | [], i => i
  | a :: s, i => mv g s (g a i)

theorem mv_app : ∀ (s t : List G) (i : Nat), mv g (s ++ t) i = mv g t (mv g s i)
  | [], _, _ => rfl
  | a :: s, t, i => mv_app s t (g a i)

/-- two strings agree at every point below `n` -/
def Ag (n : Nat) (g : G → Nat → Nat) (s t : List G) : Prop := ∀ i, i < n → mv g s i = mv g t i

instance (s t : List G) : Decidable (Ag n g s t) := inferInstanceAs (Decidable (∀ i, i < n → mv g s i = mv g t i))

/-- three maps of the points below `n` into themselves, each with its power `d + 1` the identity -/
def Md (n d : Nat) (g : G → Nat → Nat) : Prop := ∀ a : G, (∀ i, i < n → g a i < n) ∧ Ag n g (rp a (d + 1)) []

variable {d : Nat}

theorem mv_lt (h : Md n d g) : ∀ (s : List G) {i : Nat}, i < n → mv g s i < n
  | [], _, l => l
  | a :: s, _, l => mv_lt h s ((h a).1 _ l)

theorem mv_inj (h : Md n d g) : ∀ (s : List G) {i k : Nat}, i < n → k < n → mv g s i = mv g s k → i = k
  | [], _, _, _, _, e => e
  | a :: s, i, k, li, lk, e => by
    have f := mv_inj h s ((h a).1 _ li) ((h a).1 _ lk) e
    have p : mv g (rp a (d + 1)) i = mv g (rp a (d + 1)) k := congrArg (mv g (rp a d)) f
    rw [(h a).2 i li, (h a).2 k lk] at p
    exact p

theorem mv_sur (h : Md n d g) : ∀ (s : List G) {i : Nat}, i < n → ∃ k, k < n ∧ mv g s k = i
  | [], i, l => ⟨i, l, rfl⟩
  | a :: s, i, l => by
    obtain ⟨k, lk, e⟩ := mv_sur h s l
    refine ⟨mv g (rp a d) k, mv_lt h _ lk, ?_⟩
    have p : mv g (rp a d ++ [a]) k = k := by
      have c : rp a d ++ [a] = rp a (d + 1) := rp_snoc a d
      rw [c]
      exact (h a).2 k lk
    rw [mv_app] at p
    exact (congrArg (mv g s) p).trans e

/-- compatibility -/
theorem ag_mid (h : Md n d g) {s t : List G} (a c : List G) (e : Ag n g s t) : Ag n g ((a ++ s) ++ c) ((a ++ t) ++ c) := fun i l => by
  rw [mv_app, mv_app, mv_app (a ++ t), mv_app a t, e _ (mv_lt h a l)]

/-- left cancellation -/
theorem ag_cl (h : Md n d g) {s t : List G} (a : List G) (e : Ag n g (a ++ s) (a ++ t)) : Ag n g s t := fun i l => by
  obtain ⟨k, lk, f⟩ := mv_sur h a l
  have e := e k lk
  rw [mv_app, mv_app, f] at e
  exact e

/-- right cancellation -/
theorem ag_cr (h : Md n d g) {s t : List G} (a : List G) (e : Ag n g (s ++ a) (t ++ a)) : Ag n g s t := fun i l => by
  have e := e i l
  rw [mv_app, mv_app] at e
  exact mv_inj h a (mv_lt h s l) (mv_lt h t l) e

end

/-! ## What does not follow from premises that hold -/

/-- the least relation on words that holds the five rules of the prelude that name no letter and ties the two words of each
pair of a list `P` -/
def Least5P (P : List (Word × Word)) (u v : Word) : Prop :=
  ∀ (K : Word → Word → Prop),
    (∀ u v a c : Word, K u v → K (Word.tri a u c) (Word.tri a v c)) →
    (∀ a b u v : Word, K (Word.tri a b u) (Word.tri a b v) → K u v) →
    (∀ a b u v : Word, K (Word.tri u a b) (Word.tri v a b) → K u v) →
    (∀ a b c : Word, K a c → K b c → K a b) →
    (∀ a b l d e : Word, K (Word.tri (Word.tri a b l) d e) (Word.tri a (Word.tri b l d) e)) →
    (∀ p : Word × Word, p ∈ P → K p.1 p.2) →
    K u v

/-- the cube clause of `b` at `a`, the pair `(a, b)`, as one closed tie: `[b a [a a a]] ~ [a a [a c a]]`, with
`c = τ_a(b)` -/
def clw (p : G × G) : Word × Word :=
  (.tri (ltr p.2) (ltr p.1) (w3 p.1 p.1 p.1), .tri (ltr p.1) (ltr p.1) (w3 p.1 (G.tws p.1 p.2) p.1))

/-- the strings of a pair of words agree at every point -/
def Hd (n : Nat) (g : G → Nat → Nat) (p : Word × Word) : Prop := Ag n g (str p.1) (str p.2)

section
variable {n d : Nat} {g : G → Nat → Nat}

/-- a tie that fails at a point is derived by the five rules from no premises that hold -/
theorem sep5 (h : Md n d g) {P : List (Word × Word)} (k : ∀ p, p ∈ P → Hd n g p) {u v : Word}
    (f : ¬ Hd n g (u, v)) : ¬ Least5P P u v := fun q =>
  f (q (fun u v => Hd n g (u, v)) (fun _ _ a c e => ag_mid h (str a) (str c) e) (fun a b _ _ e => ag_cl h (str a ++ str b) e)
    (fun a b u v e => ag_cr h (str a ++ str b) (by
      have e : Ag n g ((str u ++ str a) ++ str b) ((str v ++ str a) ++ str b) := e
      rw [app_assoc, app_assoc] at e
      exact e))
    (fun _ _ _ e f i l => (e i l).trans (f i l).symm)
    (fun a b l d e i _ => by
      show mv g (((str a ++ str b) ++ str l) ++ str d ++ str e) i = mv g ((str a ++ ((str b ++ str l) ++ str d)) ++ str e) i
      rw [app_assoc (str a), app_assoc (str a)])
    k)

/-- the six exchanges among the premises -/
theorem five_of {P : List (Word × Word)} {u v : Word} (q : Least11P P .C .B .A u v) :
    Least5P (clw (.x, .z) :: clw (.x, .y) :: clw (.y, .x) :: clw (.y, .z) :: clw (.z, .x) :: clw (.z, .y) :: P) u v :=
  fun K c f b m t p => q K c f b (p _ (.head _)) (p _ (.tail _ (.head _))) (p _ (.tail _ (.tail _ (.head _))))
    (p _ (.tail _ (.tail _ (.tail _ (.head _))))) (p _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (p _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) m t
    fun r e => p r (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ e))))))

/-- a tie that fails at a point is derived by the eleven rules from no premises that hold -/
theorem sep11 (h : Md n d g) (c : ∀ a b : G, Hd n g (clw (a, b))) {P : List (Word × Word)}
    (k : ∀ p, p ∈ P → Hd n g p) {u v : Word} (f : ¬ Hd n g (u, v)) : ¬ Least11P P .C .B .A u v := fun q => by
  refine sep5 h (fun p e => ?_) f (five_of q)
  cases e with
  | head => exact c _ _
  | tail _ e => cases e with
    | head => exact c _ _
    | tail _ e => cases e with
      | head => exact c _ _
      | tail _ e => cases e with
        | head => exact c _ _
        | tail _ e => cases e with
          | head => exact c _ _
          | tail _ e => cases e with
            | head => exact c _ _
            | tail _ e => exact k p e

end

/-! ## The clauses among themselves -/

/-- the strings of a clause -/
def sl (p : G × G) : List G × List G :=
  ([p.2, p.1, p.1, p.1, p.1], [p.1, p.1, p.1, G.tws p.1 p.2, p.1])

theorem hd_clw {n : Nat} {g : G → Nat → Nat} (p : G × G) : Hd n g (clw p) ↔ Ag n g (sl p).1 (sl p).2 := by
  have e : (str (clw p).1, str (clw p).2) = sl p := by
    obtain ⟨a, b⟩ := p
    cases a <;> cases b <;> rfl
  rw [← e]
  exact Iff.rfl

/-- three maps `i ↦ m (i - f) + f` of the residues of `p`, at `f = 0, 1, t` -/
def af (p m t : Nat) (a : G) (i : Nat) : Nat := (m * (i + (p - G.sel 0 1 t a)) + G.sel 0 1 t a) % p

/-- whether the strings of a clause agree at every point -/
def agB (p m t : Nat) (c : G × G) : Bool := decide (Ag p (af p m t) (sl c).1 (sl c).2)

theorem af_five (m t : Nat) (hm : m = 2 ∨ m = 3 ∨ m = 4) (ht : t = 2 ∨ t = 3 ∨ t = 4) : Md 5 3 (af 5 m t) := by
  intro a
  rcases hm with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> cases a <;> decide +kernel

theorem af_teen (t : Nat) (ht : t = 12 ∨ t = 8) : Md 19 17 (af 19 2 t) := by
  intro a
  rcases ht with rfl | rfl <;> cases a <;> decide +kernel

/-- the models: `(p, m, t)` -/
def mds : List (Nat × Nat × Nat) :=
  [(5, 2, 2), (5, 2, 3), (5, 2, 4), (5, 3, 2), (5, 3, 3), (5, 3, 4), (5, 4, 2), (5, 4, 3), (5, 4, 4), (19, 2, 12), (19, 2, 8)]

theorem mds_md : ∀ M, M ∈ mds → ∃ d, Md M.1 d (af M.1 M.2.1 M.2.2) := by
  intro M h
  iterate 9
    rcases h with _ | ⟨_, h⟩
    · exact ⟨3, af_five _ _ (by decide) (by decide)⟩
  iterate 2
    rcases h with _ | ⟨_, h⟩
    · exact ⟨17, af_teen _ (by decide)⟩
  cases h

/-- the pairs of letters are the same -/
def spB (p q : G × G) : Bool := G.same p.1 q.1 && G.same p.2 q.2

/-- the cases that `clause_alone` leaves out -/
def outB (p q r : G × G) : Bool :=
  G.same p.1 p.2 || (G.same q.1 q.2 || (G.same r.1 r.2 || (spB r p || (spB r q ||
    ((G.same p.2 p.1.rh && (G.same q.2 q.1.rh && G.same r.2 r.1.rh)) ||
      (G.same p.1 p.2.rh && (G.same q.1 q.2.rh && G.same r.1 r.2.rh)))))))

theorem all6 : (allG fun a => allG fun b => allG fun c => allG fun d => allG fun e => allG fun f =>
    outB (a, b) (c, d) (e, f) || anyB (fun M => agB M.1 M.2.1 M.2.2 (a, b) && (agB M.1 M.2.1 M.2.2 (c, d) &&
      !(agB M.1 M.2.1 M.2.2 (e, f)))) mds) = true := by decide +kernel

theorem or_f {a b : Bool} (h : a = false) (k : b = false) : (a || b) = false := by
  rw [h, k]
  rfl

theorem and_f {a b : Bool} (h : a = true → b = true → False) : (a && b) = false := by
  cases a with
  | false => rfl
  | true => cases b with
    | false => rfl
    | true => exact (h rfl rfl).elim

theorem same_f {a b : G} (h : a ≠ b) : G.same a b = false := by
  cases e : G.same a b with
  | false => rfl
  | true => exact (h (G.eq_of_same e)).elim

theorem spB_f {p q : G × G} (h : p ≠ q) : spB p q = false :=
  and_f fun e f => h (Prod.ext (G.eq_of_same e) (G.eq_of_same f))

theorem agB_hd {p m t : Nat} {c : G × G} : agB p m t c = true ↔ Hd p (af p m t) (clw c) :=
  Iff.trans ⟨of_decide_eq_true, decide_eq_true⟩ (hd_clw c).symm

theorem anyB_mem {A : Type} {f : A → Bool} : ∀ {l : List A}, anyB f l = true → ∃ a, a ∈ l ∧ f a = true
  | [], h => Bool.noConfusion h
  | a :: _, h => match or_t h with
    | .inl k => ⟨a, .head _, k⟩
    | .inr k => let ⟨b, m, e⟩ := anyB_mem k; ⟨b, .tail _ m, e⟩

/-- **each clause of a presentation is needed**: with the five rules that name no letter, two clauses give no third one,
unless the three are the clauses of a rotation of the letters -/
theorem clause_alone {p q r : G × G} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) (hr : r.1 ≠ r.2) (np : r ≠ p) (nq : r ≠ q)
    (h1 : ¬ (p.2 = p.1.rh ∧ q.2 = q.1.rh ∧ r.2 = r.1.rh)) (h2 : ¬ (p.1 = p.2.rh ∧ q.1 = q.2.rh ∧ r.1 = r.2.rh)) :
    ¬ Least5P [clw p, clw q] (clw r).1 (clw r).2 := by
  have k := allG_at (allG_at (allG_at (allG_at (allG_at (allG_at all6 p.1) p.2) q.1) q.2) r.1) r.2
  have o : outB p q r = false :=
    or_f (same_f hp) (or_f (same_f hq) (or_f (same_f hr) (or_f (spB_f np) (or_f (spB_f nq) (or_f
      (and_f fun e f => h1 ⟨G.eq_of_same e, G.eq_of_same (and_t f).1, G.eq_of_same (and_t f).2⟩)
      (and_f fun e f => h2 ⟨G.eq_of_same e, G.eq_of_same (and_t f).1, G.eq_of_same (and_t f).2⟩))))))
  obtain ⟨M, m, e⟩ := anyB_mem ((or_t k).resolve_left fun e => Bool.noConfusion (o.symm.trans e))
  obtain ⟨d, h⟩ := mds_md M m
  refine sep5 h (fun c l => ?_) fun f => Bool.noConfusion ((not_t (and_t (and_t e).2).2).symm.trans (agB_hd.2 f))
  cases l with
  | head => exact agB_hd.1 (and_t e).1
  | tail _ l => cases l with
    | head => exact agB_hd.1 (and_t (and_t e).2).1
    | tail _ l => cases l

/-- the clauses that hold at the residues of 19: those of a rotation, in one direction and in the other -/
theorem rot_tab : (allG fun a => allG fun b => G.same a b || ((!(agB 19 2 12 (a, b)) || G.same b a.rh) &&
    (!(agB 19 2 8 (a, b)) || G.same a b.rh))) = true := by decide +kernel

/-- **the three clauses of a rotation of the letters give no other clause**, with the five rules that name no letter -/
theorem cyclic_alone {a b : G} (n : a ≠ b) :
    (Least5P [clw (.x, .z), clw (.y, .x), clw (.z, .y)] (clw (a, b)).1 (clw (a, b)).2 → b = a.rh) ∧
      (Least5P [clw (.x, .y), clw (.y, .z), clw (.z, .x)] (clw (a, b)).1 (clw (a, b)).2 → a = b.rh) := by
  have k := (or_t (allG_at (allG_at rot_tab a) b)).resolve_left fun e => n (G.eq_of_same e)
  constructor
  · intro q
    refine G.eq_of_same ((or_t (and_t k).1).resolve_left fun e => sep5 (af_teen 12 (.inl rfl)) (fun c l => ?_)
      (fun f => Bool.noConfusion ((not_t e).symm.trans (agB_hd.2 f))) q)
    rcases l with _ | ⟨_, l⟩
    · exact agB_hd.1 (by decide +kernel)
    rcases l with _ | ⟨_, l⟩
    · exact agB_hd.1 (by decide +kernel)
    rcases l with _ | ⟨_, l⟩
    · exact agB_hd.1 (by decide +kernel)
    cases l
  · intro q
    refine G.eq_of_same ((or_t (and_t k).2).resolve_left fun e => sep5 (af_teen 8 (.inr rfl)) (fun c l => ?_)
      (fun f => Bool.noConfusion ((not_t e).symm.trans (agB_hd.2 f))) q)
    rcases l with _ | ⟨_, l⟩
    · exact agB_hd.1 (by decide +kernel)
    rcases l with _ | ⟨_, l⟩
    · exact agB_hd.1 (by decide +kernel)
    rcases l with _ | ⟨_, l⟩
    · exact agB_hd.1 (by decide +kernel)
    cases l

/-! ## The reversal of a premise, and the fifth powers -/

/-- the value of a list at a place -/
def nt : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nt l i

/-- three maps of points, each by the list of its values -/
def lm (x y z : List Nat) (a : G) : Nat → Nat := nt (G.sel x y z a)

/-- the first group of 882 elements, on fourteen points -/
def ga : G → Nat → Nat := lm [11, 8, 12, 9, 13, 10, 7, 3, 0, 4, 1, 5, 2, 6] [10, 12, 7, 9, 11, 13, 8, 6, 0, 1, 2, 3, 4, 5]
  [12, 13, 7, 8, 9, 10, 11, 1, 3, 5, 0, 2, 4, 6]

/-- the second, its letters the inverses of those of the first -/
def gb : G → Nat → Nat := lm [8, 10, 12, 7, 9, 11, 13, 6, 1, 3, 5, 0, 2, 4] [8, 9, 10, 11, 12, 13, 7, 2, 6, 3, 0, 4, 1, 5]
  [10, 7, 11, 8, 12, 9, 13, 2, 3, 4, 5, 6, 0, 1]

theorem ga_md : Md 14 5 ga := by intro a; cases a <;> decide +kernel
theorem gb_md : Md 14 5 gb := by intro a; cases a <;> decide +kernel

/-- a word read backwards, a fold by the recursor of the words -/
noncomputable def bk (u : Word) : Word :=
  Word.rec (motive := fun _ => Word) .A .B .C (fun _ _ _ a c w => .tri w c a) u

/-- each letter of a word replaced by its fifth power, a fold too -/
noncomputable def s5w (u : Word) : Word :=
  Word.rec (motive := fun _ => Word) (.tri .A .A (.tri .A .A .A)) (.tri .B .B (.tri .B .B .B)) (.tri .C .C (.tri .C .C .C))
    (fun _ _ _ a c w => .tri a c w) u

/-- the word `x x x x y` -/
def uu : Word := .tri .A .A (.tri .A .A .C)

/-- the word `y z x x z` -/
def vv : Word := .tri .C .B (.tri .A .A .B)

section
variable {n d : Nat} {g : G → Nat → Nat} {u v : Word}

/-- pairs of words in front change nothing -/
theorem hd_fw (h : Md n d g) : ∀ l : List (Word × Word), Hd n g (fw l u, fw l v) ↔ Hd n g (u, v)
  | [] => Iff.rfl
  | p :: l => Iff.trans ⟨ag_cl h (str p.1 ++ str p.2), fun e i li => by
      show mv g ((str p.1 ++ str p.2) ++ str (fw l u)) i = mv g ((str p.1 ++ str p.2) ++ str (fw l v)) i
      rw [mv_app, mv_app _ (str (fw l v))]
      exact e _ (mv_lt h _ li)⟩ (hd_fw h l)

/-- nor do pairs of words behind -/
theorem hd_bk (h : Md n d g) : ∀ l : List (Word × Word), Hd n g (bk (fw l u), bk (fw l v)) ↔ Hd n g (bk u, bk v)
  | [] => Iff.rfl
  | p :: l => by
    refine Iff.trans ⟨fun e => ag_cr h (str (bk p.2) ++ str (bk p.1)) ?_, fun e => ?_⟩ (hd_bk h l)
    · have e : Ag n g ((str (bk (fw l u)) ++ str (bk p.2)) ++ str (bk p.1)) ((str (bk (fw l v)) ++ str (bk p.2)) ++ str (bk p.1)) := e
      rw [app_assoc, app_assoc] at e
      exact e
    · show Ag n g ((str (bk (fw l u)) ++ str (bk p.2)) ++ str (bk p.1)) ((str (bk (fw l v)) ++ str (bk p.2)) ++ str (bk p.1))
      rw [app_assoc, app_assoc]
      exact ag_mid h [] _ e

/-- nor do the fifth powers of pairs of words in front -/
theorem hd_s5 (h : Md n d g) : ∀ l : List (Word × Word), Hd n g (s5w (fw l u), s5w (fw l v)) ↔ Hd n g (s5w u, s5w v)
  | [] => Iff.rfl
  | p :: l => Iff.trans (hd_fw h [(s5w p.1, s5w p.2)]) (hd_s5 h l)

end

/-- one premise that holds -/
theorem one_hd {n : Nat} {g : G → Nat → Nat} {p : Word × Word} (k : Hd n g p) : ∀ q, q ∈ [p] → Hd n g q := fun q e => by
  cases e with
  | head => exact k
  | tail _ e => cases e

theorem ga_cl (a b : G) : Hd 14 ga (clw (a, b)) := by cases a <;> cases b <;> exact (hd_clw _).2 (by decide +kernel)
theorem gb_cl (a b : G) : Hd 14 gb (clw (a, b)) := by cases a <;> cases b <;> exact (hd_clw _).2 (by decide +kernel)

/-- **a premise read backwards is not derived**, at every odd length from five on: behind any pairs of words `l`, neither the
tie of `l x x x x y` and `l y z x x z` nor the tie of their reversals gives the other -/
theorem mirror_fails (l : List (Word × Word)) :
    ¬ Least11P [(bk (fw l uu), bk (fw l vv))] .C .B .A (fw l uu) (fw l vv) ∧
      ¬ Least11P [(fw l uu, fw l vv)] .C .B .A (bk (fw l uu)) (bk (fw l vv)) :=
  ⟨sep11 ga_md ga_cl (one_hd ((hd_bk ga_md l).2 (show Ag 14 ga _ _ by decide +kernel)))
      fun e => (show ¬ Ag 14 ga _ _ by decide +kernel) ((hd_fw ga_md l).1 e),
    sep11 gb_md gb_cl (one_hd ((hd_fw gb_md l).2 (show Ag 14 gb _ _ by decide +kernel)))
      fun e => (show ¬ Ag 14 gb _ _ by decide +kernel) ((hd_bk gb_md l).1 e)⟩

/-- **nor is the tie of two words from that of their images at the fifth powers** -/
theorem pull_fails (l : List (Word × Word)) :
    ¬ Least11P [(s5w (fw l uu), s5w (fw l vv))] .C .B .A (fw l uu) (fw l vv) :=
  sep11 ga_md ga_cl (one_hd ((hd_s5 ga_md l).2 (show Ag 14 ga _ _ by decide +kernel)))
    fun e => (show ¬ Ag 14 ga _ _ by decide +kernel) ((hd_fw ga_md l).1 e)

/-! ## The commuting of nodes that are not joined, as premises -/

/-- a string of an even number of letters in front of a word -/
def row : List G → Word → Word
  | [], w => w
  | [_], w => w
  | a :: b :: s, w => .tri (ltr a) (ltr b) (row s w)

/-- the tie that makes two strings commute -/
def cmm (r s : List G) : Word × Word := (row (r ++ s) .A, row (s ++ r) .A)

/-- in `Q6`, the Coxeter relations of two nodes that are joined, with the sixth power read as nothing: each string has
its square a power of `x⁶`, and `r s r = s r s` up to powers of `x⁶` that make the lengths equal -/
def Link (r s : List G) : Prop :=
  QEq (r ++ r) (rp .x (r.length + r.length)) ∧ QEq (s ++ s) (rp .x (s.length + s.length)) ∧
    QEq (r ++ (s ++ (r ++ rp .x (s.length + 3)))) (s ++ (r ++ (s ++ rp .x (r.length + 3))))

/-- the three arms of the tree `D4` whose centre is `x³`: `x^(2j) y³ x^(6-2j)`, at `j = 3, 1, 2` -/
def arm : G → List G := G.sel [.y, .y, .y] [.x, .x, .y, .y, .y, .x, .x, .x, .x] [.x, .x, .x, .x, .y, .y, .y, .x, .x]

/-- the four nodes of a tree `A4`, in order: `y³`, `x³`, `x² z³ x⁴`, `x² z² y³ z⁴ x⁴` -/
def nod : Nat → List G
  | 0 => [.y, .y, .y]
  | 1 => [.x, .x, .x]
  | 2 => [.x, .x, .z, .z, .z, .x, .x, .x, .x]
  | _ => [.x, .x, .z, .z, .y, .y, .y, .z, .z, .z, .z, .x, .x, .x, .x]

/-- the conjugation of the twelve reflections of `D4` by the letters -/
def gd : G → Nat → Nat := lm [0, 3, 6, 8, 9, 7, 10, 5, 2, 11, 1, 4] [1, 4, 7, 2, 8, 11, 0, 3, 9, 6, 10, 5]
  [2, 5, 4, 0, 10, 6, 1, 11, 8, 3, 9, 7]

/-- the group of five points -/
def g5 : G → Nat → Nat := lm [1, 0, 3, 4, 2] [2, 3, 0, 4, 1] [3, 2, 1, 4, 0]

theorem gd_md : Md 12 5 gd := by intro a; cases a <;> decide +kernel
theorem g5_md : Md 5 5 g5 := by intro a; cases a <;> decide +kernel
theorem gd_cl (a b : G) : Hd 12 gd (clw (a, b)) := by cases a <;> cases b <;> exact (hd_clw _).2 (by decide +kernel)
theorem g5_cl (a b : G) : Hd 5 g5 (clw (a, b)) := by cases a <;> cases b <;> exact (hd_clw _).2 (by decide +kernel)

theorem gd_ltr {a b : G} (n : a ≠ b) : ¬ Hd 12 gd (ltr a, ltr b) := by
  have hn : G.same a b = false := by
    cases e : G.same a b
    · rfl
    · exact absurd (G.eq_of_same e) n
  cases a <;> cases b <;> cases hn <;> exact (show ¬ Ag 12 gd _ _ by decide +kernel)

theorem g5_ltr {a b : G} (n : a ≠ b) : ¬ Hd 5 g5 (ltr a, ltr b) := by
  have hn : G.same a b = false := by
    cases e : G.same a b
    · rfl
    · exact absurd (G.eq_of_same e) n
  cases a <;> cases b <;> cases hn <;> exact (show ¬ Ag 5 g5 _ _ by decide +kernel)

/-- two strings with one normal word are equal in `Q6` -/
theorem qeq_nw {s t : List G} (h : leq (nw (qnf s)) (nw (qnf t)) = true) : QEq s t :=
  (qeq_nf s).trans (leq_eq h ▸ (qeq_nf t).symm)

/-- a property of the three entries of a list -/
theorem lst3 {n : Nat} {g : G → Nat → Nat} {a b c : Word × Word} (ha : Hd n g a) (hb : Hd n g b) (hc : Hd n g c) :
    ∀ p, p ∈ [a, b, c] → Hd n g p
  | _, .head _ => ha
  | _, .tail _ (.head _) => hb
  | _, .tail _ (.tail _ (.head _)) => hc

/-- the relations of a link, by normal words -/
def linkB (r s : List G) : Bool :=
  leq (nw (qnf (r ++ r))) (nw (qnf (rp .x (r.length + r.length)))) &&
    (leq (nw (qnf (s ++ s))) (nw (qnf (rp .x (s.length + s.length)))) &&
      leq (nw (qnf (r ++ (s ++ (r ++ rp .x (s.length + 3)))))) (nw (qnf (s ++ (r ++ (s ++ rp .x (r.length + 3)))))))

theorem link_of {r s : List G} (h : linkB r s = true) : Link r s :=
  ⟨qeq_nw (and_t h).1, qeq_nw (and_t (and_t h).2).1, qeq_nw (and_t (and_t h).2).2⟩

/-- the links of `D4`: the centre with each arm -/
theorem d4_links (a : G) : Link [.x, .x, .x] (arm a) := by
  cases a <;> exact link_of (by decide +kernel)

/-- **the tree `D4`**: the eleven rules with the three arms commuting as premises tie no two letters -/
theorem d4_apart {a b : G} (n : a ≠ b) :
    ¬ Least11P [cmm (arm .x) (arm .y), cmm (arm .x) (arm .z), cmm (arm .y) (arm .z)] .C .B .A (ltr a) (ltr b) := by
  exact sep11 gd_md gd_cl (lst3 (show Ag 12 gd _ _ by decide +kernel) (show Ag 12 gd _ _ by decide +kernel)
    (show Ag 12 gd _ _ by decide +kernel)) (gd_ltr n)

/-- the links of `A4`: each node with the next -/
theorem a4_links : Link (nod 0) (nod 1) ∧ Link (nod 1) (nod 2) ∧ Link (nod 2) (nod 3) :=
  ⟨link_of (by decide +kernel), link_of (by decide +kernel), link_of (by decide +kernel)⟩

/-- **the tree `A4`**: the eleven rules with the nodes that are not joined commuting as premises tie no two letters -/
theorem a4_apart {a b : G} (n : a ≠ b) :
    ¬ Least11P [cmm (nod 0) (nod 2), cmm (nod 0) (nod 3), cmm (nod 1) (nod 3)] .C .B .A (ltr a) (ltr b) := by
  exact sep11 g5_md g5_cl (lst3 (show Ag 5 g5 _ _ by decide +kernel) (show Ag 5 g5 _ _ by decide +kernel)
    (show Ag 5 g5 _ _ by decide +kernel)) (g5_ltr n)

#print axioms mv_app
#print axioms mv_lt
#print axioms mv_inj
#print axioms mv_sur
#print axioms ag_mid
#print axioms ag_cl
#print axioms ag_cr
#print axioms sep5
#print axioms five_of
#print axioms sep11
#print axioms hd_clw
#print axioms af_five
#print axioms af_teen
#print axioms mds_md
#print axioms all6
#print axioms or_f
#print axioms and_f
#print axioms same_f
#print axioms spB_f
#print axioms agB_hd
#print axioms anyB_mem
#print axioms clause_alone
#print axioms rot_tab
#print axioms cyclic_alone
#print axioms ga_md
#print axioms gb_md
#print axioms hd_fw
#print axioms hd_bk
#print axioms hd_s5
#print axioms one_hd
#print axioms ga_cl
#print axioms gb_cl
#print axioms mirror_fails
#print axioms pull_fails
#print axioms gd_md
#print axioms g5_md
#print axioms gd_cl
#print axioms g5_cl
#print axioms gd_ltr
#print axioms g5_ltr
#print axioms qeq_nw
#print axioms lst3
#print axioms link_of
#print axioms d4_links
#print axioms d4_apart
#print axioms a4_links
#print axioms a4_apart

end Tristar3.Bridge
