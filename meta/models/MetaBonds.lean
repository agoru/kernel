module

public import MetaThetaP
public import MetaCox
public import MetaEuler

/-! # Metatheorems: the bonds of the reflections, read in permutation models with a count at each point

**A metatheorem**. Models of the eleven lines read with Lean's core library: statements about the rules, never a step of
a derivation (the header of `MetaLines`).

A reflection is a conjugate of a cube of a letter, and the bond of two reflections is the order of their product modulo
`L`. Up to `G₀`, two reflections at hosts at distance four are `y³` and `x² y³ x⁴`, of one colour (`bondS`), or `y³` and
`x² z³ x⁴`, of two (`bondC`), at distinct letters. `BondS m j` is the bond `(m + 1)(j + 1)` at the first kind, at every
two distinct letters, and `Bonds m j` is that bond with bond 3 at the second kind.

**The models.** An element is a permutation of the points `0, ..., n - 1` with a count at each point (`TE`): it takes
the pair of a point `i` and a number `t` to `f i` and `t + c i`. The act composes the three places, the first applied
first, so the counts met along the way add (`cntri`), and the tie is the same image and the same count at every point
(`cntie`). A letter is written by its images, those of its inverse and its counts, each a list read as the digits of one
number (`dgt`, `Perm.ofDigits`). Each such model holds the five lines that name no letter (`cnperm_core`), and it holds
the eleven lines when it holds the six exchanges (`cnperm_lines`), which are decided at the `n` points.

Four models, `bo3`, `bo4`, `bo5` and `bo7`, on 9, 36, 45 and 63 points, each letter with the counts 0, 1 and 2; the
actions are on the cosets of subgroups of finite index with an infinite abelianization, and the counts read a map of the
subgroup onto the integers, one added for each letter. In `bo<m>`, `L` fixes every point with the count six
(`bo<m>_six`), the letters are apart (`bo<m>_letters`), two reflections of one colour have bond `m` (`bo<m>_same`) and
two of two colours bond 3 (`bo<m>_cross`), neither less (`bo<m>_exact`), and `(xyz)²` fixes a point whose count is less
than six (`bo<m>_xyz`). So its powers differ from the powers of `L` at every exponent, and no derived rule takes the
bonds to `(xyz)^(2(k+1)) w ~ L^(k+1) w`, at any `k` (`bonds<m>_infinite`), nor to a tie of two letters
(`bonds<m>_no_collapse`): the group of the bonds `m(j + 1)` and 3 is infinite at `m = 3, 4, 5, 7` and every `j`, with
the letters apart, and so is `G₀[m(j + 1)]`, the group of the first bond alone (`bond<m>_infinite`). Every bond from 3
to 10 is a multiple of one of them.

**One bond at distance six.** The reflections `x⁴ y³ x²` and `y³ x² y³ x⁴ y³` are the two ends of a layout of `A₄`, up
to `G₀`. Their bond is 2 (`Far6`, at every two distinct letters) in `G2`, the model `G₀[2]` of `MetaCox` (`g2_far6`,
its letters written again by their images, `g2t_eq`), and in `s5c`, a model in `S₅` beside the rotation of three points
(`s5c_far6`). The first holds bond 2 at two reflections of one colour at distance four and not at two of two colours,
and the second the reverse (`g2_bonds`, `s5c_bonds`). So no derived rule takes that one bond to either closing
(`far6_not_same`, `far6_not_cross`), nor to a tie of two letters (`far6_no_collapse`).

**Type `B₃`.** In the model `s7` of the eleven lines in `S₇`, three words `r₁`, `r₂`, `r₃` of odd length are involutions
with bonds 3, 4 and 2, none less, and the cube of `r₁ r₂ r₃` is not the identity (`s7_b3`, `s7_b3_exact`): the relations
of the Coxeter group of type `B₃`.
-/

@[expose] public section

namespace Tristar3.Meta

/-! ### Permutations with a count at each point -/

set_option genInjectivity false in
/-- an element: a permutation of the points and a count at each point -/
structure TE (n : Nat) : Type where
  p : Perm n
  c : Nat → Nat

/-- the number whose digits in base 128 are the members of a list, the first the lowest -/
def code : List Nat → Nat
  | [] => 0
  | a :: l => a + 128 * code l

/-- the member of a list of numbers below 128 at a place, read as a digit in base 128 -/
def dgt (l : List Nat) (i : Nat) : Nat := code l / 128 ^ i % 128

/-- the permutation written by the list of its images and the list of the images of its inverse; the four conditions are
decided at the points -/
def Perm.ofDigits (n : Nat) (l r : List Nat) (h1 : ∀ i, i < n → dgt l i < n) (h2 : ∀ i, i < n → dgt r i < n)
    (h3 : ∀ i, i < n → dgt r (dgt l i) = i) (h4 : ∀ i, i < n → dgt l (dgt r i) = i) : Perm n :=
  ⟨dgt l, dgt r, h1, h2, h3, h4⟩

/-- the act: the three permutations composed, the first applied first, and the counts met along the way added -/
def cntri {n : Nat} (a b d : TE n) : TE n :=
  ⟨(a.p.comp b.p).comp d.p, fun i => a.c i + b.c (a.p.f i) + d.c (b.p.f (a.p.f i))⟩

/-- the tie: the same image and the same count at every point -/
def cntie {n : Nat} (a b : TE n) : Prop := ∀ i, i < n → a.p.f i = b.p.f i ∧ a.c i = b.c i

/-- a tie of two elements is decided at the `n` points -/
instance {n : Nat} (a b : TE n) : Decidable (cntie a b) :=
  inferInstanceAs (Decidable (∀ i, i < n → a.p.f i = b.p.f i ∧ a.c i = b.c i))

/-- every such model holds the five lines that name no letter -/
theorem cnperm_core (n : Nat) : Core (@cntri n) cntie where
  carry := fun u v a d huv i hi => by
    have h := huv _ (a.p.f_lt i hi)
    refine ⟨?_, ?_⟩
    · show d.p.f (u.p.f (a.p.f i)) = d.p.f (v.p.f (a.p.f i))
      rw [h.1]
    · show a.c i + u.c (a.p.f i) + d.c (u.p.f (a.p.f i)) = a.c i + v.c (a.p.f i) + d.c (v.p.f (a.p.f i))
      rw [h.1, h.2]
  pullF := fun a b u v h j hj => by
    have e := h (a.p.g (b.p.g j)) (a.p.g_lt _ (b.p.g_lt j hj))
    have e' : b.p.f (a.p.f (a.p.g (b.p.g j))) = j := by rw [a.p.fg _ (b.p.g_lt j hj), b.p.fg j hj]
    have e1 : u.p.f (b.p.f (a.p.f (a.p.g (b.p.g j)))) = v.p.f (b.p.f (a.p.f (a.p.g (b.p.g j)))) := e.1
    have e2 : a.c (a.p.g (b.p.g j)) + b.c (a.p.f (a.p.g (b.p.g j))) + u.c (b.p.f (a.p.f (a.p.g (b.p.g j)))) =
      a.c (a.p.g (b.p.g j)) + b.c (a.p.f (a.p.g (b.p.g j))) + v.c (b.p.f (a.p.f (a.p.g (b.p.g j)))) := e.2
    rw [e'] at e1 e2
    exact ⟨e1, nlc _ e2⟩
  pullB := fun a b u v h i hi => by
    have e : b.p.f (a.p.f (u.p.f i)) = b.p.f (a.p.f (v.p.f i)) := (h i hi).1
    have e1 := congrArg b.p.g e
    rw [b.p.gf _ (a.p.f_lt _ (u.p.f_lt i hi)), b.p.gf _ (a.p.f_lt _ (v.p.f_lt i hi))] at e1
    have e2 := congrArg a.p.g e1
    rw [a.p.gf _ (u.p.f_lt i hi), a.p.gf _ (v.p.f_lt i hi)] at e2
    have e3 : u.c i + a.c (u.p.f i) + b.c (a.p.f (u.p.f i)) = v.c i + a.c (v.p.f i) + b.c (a.p.f (v.p.f i)) :=
      (h i hi).2
    rw [e2] at e3
    exact ⟨e2, nrc _ (nrc _ e3)⟩
  meet := fun _ _ _ h1 h2 i hi => ⟨(h1 i hi).1.trans (h2 i hi).1.symm, (h1 i hi).2.trans (h2 i hi).2.symm⟩
  nest := fun a b l d e i _ => by
    refine ⟨rfl, ?_⟩
    show a.c i + b.c (a.p.f i) + l.c (b.p.f (a.p.f i)) + d.c (l.p.f (b.p.f (a.p.f i))) +
        e.c (d.p.f (l.p.f (b.p.f (a.p.f i)))) =
      a.c i + (b.c (a.p.f i) + l.c (b.p.f (a.p.f i)) + d.c (l.p.f (b.p.f (a.p.f i)))) +
        e.c (d.p.f (l.p.f (b.p.f (a.p.f i))))
    rw [← Nat.add_assoc (a.c i), ← Nat.add_assoc (a.c i)]

/-- such a model that holds the six exchanges holds the eleven lines -/
theorem cnperm_lines {n : Nat} (F B T : TE n)
    (eBTF : cntie (cntri B T (cntri T T T)) (cntri T T (cntri T F T)))
    (eFTB : cntie (cntri F T (cntri T T T)) (cntri T T (cntri T B T)))
    (eTFB : cntie (cntri T F (cntri F F F)) (cntri F F (cntri F B F)))
    (eBFT : cntie (cntri B F (cntri F F F)) (cntri F F (cntri F T F)))
    (eTBF : cntie (cntri T B (cntri B B B)) (cntri B B (cntri B F B)))
    (eFBT : cntie (cntri F B (cntri B B B)) (cntri B B (cntri B T B))) : Lines (@cntri n) F B T cntie :=
  ⟨(cnperm_core n).carry, (cnperm_core n).pullF, (cnperm_core n).pullB, eBTF, eFTB, eTFB, eBFT, eTBF, eFBT,
    (cnperm_core n).meet, (cnperm_core n).nest⟩

/-- a letter read at three elements -/
def L3.t {n : Nat} (F B T : TE n) : L3 → TE n
  | .F => F
  | .B => B
  | .T => T

/-- a letter's word read at three elements is its element -/
theorem L3.t_ev {n : Nat} (F B T : TE n) (ρ : Nat → TE n) (a : L3) : a.tm.ev cntri F B T ρ = a.t F B T := by
  cases a <;> rfl

/-- the letters of `pre l`, composed, the first applied first -/
def cncv {n : Nat} (F B T : TE n) : List (L3 × L3) → TE n
  | [] => ⟨Perm.one n, fun _ => 0⟩
  | (p, q) :: l => cntri (p.t F B T) (q.t F B T) (cncv F B T l)

/-- a string of letters takes each point to a point -/
theorem cncv_lt {n : Nat} (F B T : TE n) (l : List (L3 × L3)) (i : Nat) (hi : i < n) : (cncv F B T l).p.f i < n :=
  (cncv F B T l).p.f_lt i hi

/-- `pre l w` read at a point: the letters of `l`, then `w` -/
theorem cnpre_ev {n : Nat} (F B T : TE n) (ρ : Nat → TE n) (w : Tm) : ∀ (l : List (L3 × L3)) (i : Nat),
    ((pre l w).ev cntri F B T ρ).p.f i = (w.ev cntri F B T ρ).p.f ((cncv F B T l).p.f i) ∧
      ((pre l w).ev cntri F B T ρ).c i = (cncv F B T l).c i + (w.ev cntri F B T ρ).c ((cncv F B T l).p.f i)
  | [], i => ⟨rfl, (Nat.zero_add _).symm⟩
  | (p, q) :: l, i => by
    have h := cnpre_ev F B T ρ w l ((q.t F B T).p.f ((p.t F B T).p.f i))
    refine ⟨?_, ?_⟩
    · show ((pre l w).ev cntri F B T ρ).p.f ((q.tm.ev cntri F B T ρ).p.f ((p.tm.ev cntri F B T ρ).p.f i)) = _
      rw [L3.t_ev, L3.t_ev]
      exact h.1
    · show (p.tm.ev cntri F B T ρ).c i + (q.tm.ev cntri F B T ρ).c ((p.tm.ev cntri F B T ρ).p.f i) +
          ((pre l w).ev cntri F B T ρ).c ((q.tm.ev cntri F B T ρ).p.f ((p.tm.ev cntri F B T ρ).p.f i)) = _
      rw [L3.t_ev, L3.t_ev, h.2, ← Nat.add_assoc]
      rfl

/-- two strings one after the other read at a point: the first, then the second -/
theorem cncv_append {n : Nat} (F B T : TE n) (l₂ : List (L3 × L3)) : ∀ (l₁ : List (L3 × L3)) (i : Nat),
    (cncv F B T (l₁ ++ l₂)).p.f i = (cncv F B T l₂).p.f ((cncv F B T l₁).p.f i) ∧
      (cncv F B T (l₁ ++ l₂)).c i = (cncv F B T l₁).c i + (cncv F B T l₂).c ((cncv F B T l₁).p.f i)
  | [], i => ⟨rfl, (Nat.zero_add _).symm⟩
  | (p, q) :: l₁, i => by
    have h := cncv_append F B T l₂ l₁ ((q.t F B T).p.f ((p.t F B T).p.f i))
    refine ⟨h.1, ?_⟩
    show (p.t F B T).c i + (q.t F B T).c ((p.t F B T).p.f i) +
        (cncv F B T (l₁ ++ l₂)).c ((q.t F B T).p.f ((p.t F B T).p.f i)) = _
    rw [h.2, ← Nat.add_assoc]
    rfl

/-- two tied strings stay tied written `k + 1` times -/
theorem cncv_lrep {n : Nat} (F B T : TE n) (l r : List (L3 × L3)) (h : cntie (cncv F B T l) (cncv F B T r)) :
    ∀ k : Nat, cntie (cncv F B T (lrep k l)) (cncv F B T (lrep k r))
  | 0 => h
  | k + 1 => fun i hi => by
    have hl := cncv_append F B T (lrep k l) l i
    have hr := cncv_append F B T (lrep k r) r i
    have hk := cncv_lrep F B T l r h k _ (cncv_lt F B T r i hi)
    show (cncv F B T (l ++ lrep k l)).p.f i = (cncv F B T (r ++ lrep k r)).p.f i ∧
      (cncv F B T (l ++ lrep k l)).c i = (cncv F B T (r ++ lrep k r)).c i
    rw [hl.1, hl.2, hr.1, hr.2, (h i hi).1, (h i hi).2, hk.1, hk.2]
    exact ⟨rfl, rfl⟩

/-- tied strings of letters give tied words before every word -/
theorem cntie_pre_of {n : Nat} (F B T : TE n) (ρ : Nat → TE n) (w : Tm) (l₁ l₂ : List (L3 × L3))
    (h : cntie (cncv F B T l₁) (cncv F B T l₂)) : cntie ((pre l₁ w).ev cntri F B T ρ) ((pre l₂ w).ev cntri F B T ρ) :=
  fun i hi => by
    have h1 := cnpre_ev F B T ρ w l₁ i
    have h2 := cnpre_ev F B T ρ w l₂ i
    rw [h1.1, h1.2, h2.1, h2.2, (h i hi).1, (h i hi).2]
    exact ⟨rfl, rfl⟩

/-! ### The bonds -/

/-- `y³` and `x² y³ x⁴`, two reflections of one colour at hosts at distance four, one after the other -/
def bondS (x y : L3) : List (L3 × L3) := [(y, y), (y, x), (x, y), (y, y), (x, x), (x, x)]

/-- `y³` and `x² z³ x⁴`, two reflections of two colours at hosts at distance four, one after the other -/
def bondC (x y z : L3) : List (L3 × L3) := [(y, y), (y, x), (x, z), (z, z), (x, x), (x, x)]

/-- the bond `(m + 1)(j + 1)` at two reflections of one colour: the power of their product is the power of `L` of its
length, before every word and at every two distinct letters -/
def BondS (m j : Nat) (s t : Tm) : Prop :=
  ∃ (x y : L3) (w : Tm), x ≠ y ∧ s = pre (lrep j (lrep m (bondS x y))) w ∧ t = pre (lrep j (lrep m (lp 2))) w

/-- the bond `m + 1` at two reflections of two colours, before every word and at every three distinct letters -/
def BondC (m : Nat) (s t : Tm) : Prop :=
  ∃ (x y z : L3) (w : Tm), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ s = pre (lrep m (bondC x y z)) w ∧ t = pre (lrep m (lp 2)) w

/-- the bond `(m + 1)(j + 1)` at two reflections of one colour, and the bond 3 at two of two colours -/
def Bonds (m j : Nat) (s t : Tm) : Prop := BondS m j s t ∨ BondC 2 s t

/-- a model with both bonds holds the ties `Bonds m j`, at every `j` -/
theorem bonds_hold {n : Nat} (F B T : TE n) (m : Nat)
    (h1 : ∀ x y : L3, x ≠ y → cntie (cncv F B T (lrep m (bondS x y))) (cncv F B T (lrep m (lp 2))))
    (h2 : ∀ x y z : L3, x ≠ y → y ≠ z → x ≠ z → cntie (cncv F B T (lrep 2 (bondC x y z))) (cncv F B T (lrep 2 (lp 2))))
    (j : Nat) : Holds (@cntri n) F B T cntie (Bonds m j) := fun s t h ρ =>
  match h with
  | Or.inl ⟨x, y, w, hxy, hs, ht⟩ => by
    rw [hs, ht]; exact cntie_pre_of F B T ρ w _ _ (cncv_lrep F B T _ _ (h1 x y hxy) j)
  | Or.inr ⟨x, y, z, w, hxy, hyz, hxz, hs, ht⟩ => by
    rw [hs, ht]; exact cntie_pre_of F B T ρ w _ _ (h2 x y z hxy hyz hxz)

/-- where `(xyz)²` fixes a point with the count `a`, `(xyz)^(2(k+1))` fixes it with the count `a(k + 1)`, here compared
with six at each step -/
theorem xyzp_lt {n : Nat} (F B T : TE n) (i : Nat) (hf : (cncv F B T (xyzp 1)).p.f i = i)
    (hc : (cncv F B T (xyzp 1)).c i < 6) (hL : (cncv F B T (lp 1)).p.f i = i) (hL6 : (cncv F B T (lp 1)).c i = 6) :
    ∀ k : Nat, (cncv F B T (xyzp (k + 1))).c i < (cncv F B T (lp (k + 1))).c i
  | 0 => by rw [hL6]; exact hc
  | k + 1 => by
    have h1 := (cncv_append F B T (xyzp (k + 1)) (xyzp 1) i).2
    have h2 := (cncv_append F B T (lp (k + 1)) (lp 1) i).2
    show (cncv F B T (xyzp 1 ++ xyzp (k + 1))).c i < (cncv F B T (lp 1 ++ lp (k + 1))).c i
    rw [h1, h2, hf, hL, hL6]
    exact Nat.add_lt_add hc (xyzp_lt F B T i hf hc hL hL6 k)

/-- a model of the lines that holds a family of ties, where `(xyz)²` fixes a point with a count less than six, the count
of `L`: no derived rule takes the family to `(xyz)^(2(k+1)) w ~ L^(k+1) w` -/
theorem xyz_infinite {n : Nat} (F B T : TE n) {P : Tm → Tm → Prop} (hl : Lines (@cntri n) F B T cntie)
    (hP : Holds (@cntri n) F B T cntie P) (i : Nat) (hi : i < n) (hf : (cncv F B T (xyzp 1)).p.f i = i)
    (hc : (cncv F B T (xyzp 1)).c i < 6) (h6 : cntie (cncv F B T (lp 1)) ⟨Perm.one n, fun _ => 6⟩) (k : Nat) (w : Tm) :
    Implies P (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  not_implies hl hP (fun _ => T) (fun h => by
    have hL : (cncv F B T (lp 1)).p.f i = i := (h6 i hi).1
    have hx : ∀ k, (cncv F B T (xyzp k)).p.f i = i := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => exact ((cncv_append F B T (xyzp k) (xyzp 1) i).1.trans (by rw [hf])).trans ih
    have hy : ∀ k, (cncv F B T (lp k)).p.f i = i := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => exact ((cncv_append F B T (lp k) (lp 1) i).1.trans (by rw [hL])).trans ih
    have e := (h i hi).2
    rw [(cnpre_ev F B T (fun _ => T) w _ i).2, (cnpre_ev F B T (fun _ => T) w _ i).2, hx, hy] at e
    exact absurd (nrc _ e) (Nat.ne_of_lt (xyzp_lt F B T i hf hc hL (h6 i hi).2 k)))

/-! ### The model `bo3` -/

/-- the letter `y` of `bo3`: the images of the points, those of its inverse, and the count at each point -/
def bo3F : TE 9 := ⟨Perm.ofDigits 9
  [3, 7, 4, 1, 0, 8, 5, 2, 6]
  [4, 3, 7, 0, 2, 6, 8, 1, 5]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 0, 1, 1, 2, 0, 2, 1]⟩

/-- the letter `z` of `bo3`: the images of the points, those of its inverse, and the count at each point -/
def bo3B : TE 9 := ⟨Perm.ofDigits 9
  [5, 8, 6, 7, 3, 1, 0, 4, 2]
  [6, 5, 8, 4, 7, 0, 2, 3, 1]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 0, 2, 0, 1, 1, 1, 2]⟩

/-- the letter `x` of `bo3`: the images of the points, those of its inverse, and the count at each point -/
def bo3T : TE 9 := ⟨Perm.ofDigits 9
  [1, 2, 0, 6, 8, 4, 7, 5, 3]
  [2, 0, 1, 8, 5, 7, 3, 6, 4]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1]⟩

/-- `bo3` holds the eleven lines -/
theorem bo3_lines : Lines (@cntri 9) bo3F bo3B bo3T cntie :=
  cnperm_lines bo3F bo3B bo3T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `bo3` keeps every two distinct letters apart -/
theorem bo3_letters (a b : L3) (hab : a ≠ b) :
    cntie (a.tm.ev cntri bo3F bo3B bo3T (fun _ => bo3T)) (b.tm.ev cntri bo3F bo3B bo3T (fun _ => bo3T)) → False := by
  revert hab; cases a <;> cases b <;> decide +kernel

/-- in `bo3` two reflections of one colour have bond 3, at every two distinct letters -/
theorem bo3_same (x y : L3) (hxy : x ≠ y) :
    cntie (cncv bo3F bo3B bo3T (lrep 2 (bondS x y))) (cncv bo3F bo3B bo3T (lrep 2 (lp 2))) := by
  revert hxy; cases x <;> cases y <;> decide +kernel

/-- in `bo3` two reflections of two colours have bond 3, at every three distinct letters -/
theorem bo3_cross (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    cntie (cncv bo3F bo3B bo3T (lrep 2 (bondC x y z))) (cncv bo3F bo3B bo3T (lrep 2 (lp 2))) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo3` neither bond is less: each product is apart from the power of `L` of its length, and 3 and 3 are
prime -/
theorem bo3_exact (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (cntie (cncv bo3F bo3B bo3T (bondS x y)) (cncv bo3F bo3B bo3T (lp 2)) → False) ∧
      (cntie (cncv bo3F bo3B bo3T (bondC x y z)) (cncv bo3F bo3B bo3T (lp 2)) → False) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo3`, `(xyz)²` fixes the point 1 and its count there is less than six, the count of `L` -/
theorem bo3_xyz : (cncv bo3F bo3B bo3T (xyzp 1)).p.f 1 = 1 ∧ (cncv bo3F bo3B bo3T (xyzp 1)).c 1 < 6 := by
  decide +kernel

/-- `bo3` has six at every point for `L`, which fixes every point -/
theorem bo3_six : cntie (cncv bo3F bo3B bo3T (lp 1)) ⟨Perm.one 9, fun _ => 6⟩ := by
  decide +kernel

/-- with bond 3(j + 1) at two reflections of one colour and bond 3 at two of two colours, no derived rule makes a power
of `(xyz)²` the power of `L` of its length -/
theorem bonds3_infinite (j k : Nat) (w : Tm) :
    Implies (Bonds 2 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo3F bo3B bo3T bo3_lines (bonds_hold bo3F bo3B bo3T 2 bo3_same bo3_cross j) 1 (by decide)
    bo3_xyz.1 bo3_xyz.2 bo3_six k w

/-- so does the bond 3(j + 1) at two reflections of one colour alone: `G₀[3(j + 1)]` is infinite -/
theorem bond3_infinite (j k : Nat) (w : Tm) :
    Implies (BondS 2 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo3F bo3B bo3T bo3_lines
    (fun s t h => bonds_hold bo3F bo3B bo3T 2 bo3_same bo3_cross j s t (Or.inl h)) 1 (by decide)
    bo3_xyz.1 bo3_xyz.2 bo3_six k w

/-- and no collapse rule takes the bonds 3(j + 1) and 3 to a tie of two letters -/
theorem bonds3_no_collapse (j : Nat) : NoCollapse (Bonds 2 j) := fun a b hab =>
  not_implies bo3_lines (bonds_hold bo3F bo3B bo3T 2 bo3_same bo3_cross j) (fun _ => bo3T) (bo3_letters a b hab)

/-! ### The model `bo4` -/

/-- the letter `y` of `bo4`: the images of the points, those of its inverse, and the count at each point -/
def bo4F : TE 36 := ⟨Perm.ofDigits 36
  [3, 6, 8, 4, 0, 2, 21, 23, 1, 16, 22, 30, 19, 29, 25, 14, 34, 26, 17, 35, 13, 5, 33, 24, 7, 9, 12, 32, 27, 10, 31,
    11, 28, 20, 15, 18]
  [4, 8, 5, 0, 3, 21, 1, 24, 2, 25, 29, 31, 26, 20, 15, 34, 9, 18, 35, 12, 33, 6, 10, 7, 23, 14, 17, 28, 32, 13, 11,
    30, 27, 22, 16, 19]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 2, 1, 1, 0, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1]⟩

/-- the letter `z` of `bo4`: the images of the points, those of its inverse, and the count at each point -/
def bo4B : TE 36 := ⟨Perm.ofDigits 36
  [5, 9, 12, 15, 18, 7, 0, 8, 11, 10, 1, 6, 13, 2, 17, 27, 3, 33, 32, 4, 24, 34, 28, 19, 29, 30, 23, 25, 20, 31, 16,
    22, 26, 14, 35, 21]
  [6, 10, 13, 16, 19, 0, 11, 5, 7, 1, 9, 8, 2, 12, 33, 3, 30, 14, 4, 23, 28, 35, 31, 26, 20, 27, 32, 15, 22, 24, 25,
    29, 18, 17, 21, 34]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1]⟩

/-- the letter `x` of `bo4`: the images of the points, those of its inverse, and the count at each point -/
def bo4T : TE 36 := ⟨Perm.ofDigits 36
  [1, 7, 0, 9, 12, 15, 18, 21, 25, 27, 24, 2, 32, 28, 3, 20, 19, 4, 22, 29, 5, 11, 6, 17, 33, 26, 8, 34, 10, 16, 14,
    13, 35, 31, 30, 23]
  [2, 0, 11, 14, 17, 20, 22, 1, 26, 3, 28, 21, 4, 31, 30, 5, 29, 23, 6, 16, 15, 7, 18, 35, 10, 8, 25, 9, 13, 19, 34,
    33, 12, 24, 27, 32]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 0, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1, 0, 0, 1]⟩

/-- `bo4` holds the eleven lines -/
theorem bo4_lines : Lines (@cntri 36) bo4F bo4B bo4T cntie :=
  cnperm_lines bo4F bo4B bo4T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `bo4` keeps every two distinct letters apart -/
theorem bo4_letters (a b : L3) (hab : a ≠ b) :
    cntie (a.tm.ev cntri bo4F bo4B bo4T (fun _ => bo4T)) (b.tm.ev cntri bo4F bo4B bo4T (fun _ => bo4T)) → False := by
  revert hab; cases a <;> cases b <;> decide +kernel

/-- in `bo4` two reflections of one colour have bond 4, at every two distinct letters -/
theorem bo4_same (x y : L3) (hxy : x ≠ y) :
    cntie (cncv bo4F bo4B bo4T (lrep 3 (bondS x y))) (cncv bo4F bo4B bo4T (lrep 3 (lp 2))) := by
  revert hxy; cases x <;> cases y <;> decide +kernel

/-- in `bo4` two reflections of two colours have bond 3, at every three distinct letters -/
theorem bo4_cross (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    cntie (cncv bo4F bo4B bo4T (lrep 2 (bondC x y z))) (cncv bo4F bo4B bo4T (lrep 2 (lp 2))) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo4` neither bond is less: the square of a product of two reflections of one colour is apart from the power of
`L` of its length, and so is the product of two of two colours -/
theorem bo4_exact (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (cntie (cncv bo4F bo4B bo4T (lrep 1 (bondS x y))) (cncv bo4F bo4B bo4T (lrep 1 (lp 2))) → False) ∧
      (cntie (cncv bo4F bo4B bo4T (bondC x y z)) (cncv bo4F bo4B bo4T (lp 2)) → False) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo4`, `(xyz)²` fixes the point 1 and its count there is less than six, the count of `L` -/
theorem bo4_xyz : (cncv bo4F bo4B bo4T (xyzp 1)).p.f 1 = 1 ∧ (cncv bo4F bo4B bo4T (xyzp 1)).c 1 < 6 := by
  decide +kernel

/-- `bo4` has six at every point for `L`, which fixes every point -/
theorem bo4_six : cntie (cncv bo4F bo4B bo4T (lp 1)) ⟨Perm.one 36, fun _ => 6⟩ := by
  decide +kernel

/-- with bond 4(j + 1) at two reflections of one colour and bond 3 at two of two colours, no derived rule makes a power
of `(xyz)²` the power of `L` of its length -/
theorem bonds4_infinite (j k : Nat) (w : Tm) :
    Implies (Bonds 3 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo4F bo4B bo4T bo4_lines (bonds_hold bo4F bo4B bo4T 3 bo4_same bo4_cross j) 1 (by decide)
    bo4_xyz.1 bo4_xyz.2 bo4_six k w

/-- so does the bond 4(j + 1) at two reflections of one colour alone: `G₀[4(j + 1)]` is infinite -/
theorem bond4_infinite (j k : Nat) (w : Tm) :
    Implies (BondS 3 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo4F bo4B bo4T bo4_lines
    (fun s t h => bonds_hold bo4F bo4B bo4T 3 bo4_same bo4_cross j s t (Or.inl h)) 1 (by decide)
    bo4_xyz.1 bo4_xyz.2 bo4_six k w

/-- and no collapse rule takes the bonds 4(j + 1) and 3 to a tie of two letters -/
theorem bonds4_no_collapse (j : Nat) : NoCollapse (Bonds 3 j) := fun a b hab =>
  not_implies bo4_lines (bonds_hold bo4F bo4B bo4T 3 bo4_same bo4_cross j) (fun _ => bo4T) (bo4_letters a b hab)

/-! ### The model `bo5` -/

/-- the letter `y` of `bo5`: the images of the points, those of its inverse, and the count at each point -/
def bo5F : TE 45 := ⟨Perm.ofDigits 45
  [3, 6, 8, 4, 0, 2, 23, 25, 1, 24, 33, 35, 30, 28, 17, 27, 15, 43, 20, 13, 44, 12, 39, 5, 41, 26, 7, 14, 18, 32, 9,
    40, 38, 42, 10, 36, 11, 31, 29, 34, 37, 21, 22, 16, 19]
  [4, 8, 5, 0, 3, 23, 1, 26, 2, 30, 34, 36, 21, 19, 27, 16, 43, 14, 28, 44, 18, 41, 42, 6, 9, 7, 25, 15, 13, 38, 12,
    37, 29, 10, 39, 11, 35, 40, 32, 22, 31, 24, 33, 17, 20]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1,
    1, 1, 0, 1, 1, 2, 1, 1]⟩

/-- the letter `z` of `bo5`: the images of the points, those of its inverse, and the count at each point -/
def bo5B : TE 45 := ⟨Perm.ofDigits 45
  [5, 9, 12, 16, 19, 7, 0, 8, 11, 10, 1, 6, 13, 2, 18, 41, 38, 3, 39, 26, 4, 25, 31, 43, 29, 30, 28, 40, 37, 21, 35,
    34, 22, 32, 36, 24, 33, 20, 27, 14, 17, 42, 15, 44, 23]
  [6, 10, 13, 17, 20, 0, 11, 5, 7, 1, 9, 8, 2, 12, 39, 42, 3, 40, 14, 4, 37, 29, 32, 44, 35, 21, 19, 38, 26, 24, 25,
    22, 33, 36, 31, 30, 34, 28, 16, 18, 27, 15, 41, 23, 43]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1]⟩

/-- the letter `x` of `bo5`: the images of the points, those of its inverse, and the count at each point -/
def bo5T : TE 45 := ⟨Perm.ofDigits 45
  [1, 7, 0, 14, 18, 21, 24, 23, 27, 25, 31, 2, 29, 4, 38, 3, 19, 30, 26, 33, 6, 22, 5, 11, 20, 41, 44, 28, 8, 9, 34,
    42, 10, 16, 17, 12, 39, 13, 43, 32, 15, 35, 36, 40, 37]
  [2, 0, 11, 15, 13, 22, 20, 1, 28, 29, 32, 23, 35, 37, 3, 40, 33, 34, 4, 16, 24, 5, 21, 7, 6, 9, 18, 8, 27, 12, 17,
    10, 39, 19, 30, 41, 42, 44, 14, 36, 43, 25, 31, 38, 26]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 0, 2, 1, 1, 1, 1,
    2, 1, 0, 1, 1, 2, 1, 0]⟩

/-- `bo5` holds the eleven lines -/
theorem bo5_lines : Lines (@cntri 45) bo5F bo5B bo5T cntie :=
  cnperm_lines bo5F bo5B bo5T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `bo5` keeps every two distinct letters apart -/
theorem bo5_letters (a b : L3) (hab : a ≠ b) :
    cntie (a.tm.ev cntri bo5F bo5B bo5T (fun _ => bo5T)) (b.tm.ev cntri bo5F bo5B bo5T (fun _ => bo5T)) → False := by
  revert hab; cases a <;> cases b <;> decide +kernel

/-- in `bo5` two reflections of one colour have bond 5, at every two distinct letters -/
theorem bo5_same (x y : L3) (hxy : x ≠ y) :
    cntie (cncv bo5F bo5B bo5T (lrep 4 (bondS x y))) (cncv bo5F bo5B bo5T (lrep 4 (lp 2))) := by
  revert hxy; cases x <;> cases y <;> decide +kernel

/-- in `bo5` two reflections of two colours have bond 3, at every three distinct letters -/
theorem bo5_cross (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    cntie (cncv bo5F bo5B bo5T (lrep 2 (bondC x y z))) (cncv bo5F bo5B bo5T (lrep 2 (lp 2))) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo5` neither bond is less: each product is apart from the power of `L` of its length, and 5 and 3 are
prime -/
theorem bo5_exact (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (cntie (cncv bo5F bo5B bo5T (bondS x y)) (cncv bo5F bo5B bo5T (lp 2)) → False) ∧
      (cntie (cncv bo5F bo5B bo5T (bondC x y z)) (cncv bo5F bo5B bo5T (lp 2)) → False) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo5`, `(xyz)²` fixes the point 15 and its count there is less than six, the count of `L` -/
theorem bo5_xyz : (cncv bo5F bo5B bo5T (xyzp 1)).p.f 15 = 15 ∧ (cncv bo5F bo5B bo5T (xyzp 1)).c 15 < 6 := by
  decide +kernel

/-- `bo5` has six at every point for `L`, which fixes every point -/
theorem bo5_six : cntie (cncv bo5F bo5B bo5T (lp 1)) ⟨Perm.one 45, fun _ => 6⟩ := by
  decide +kernel

/-- with bond 5(j + 1) at two reflections of one colour and bond 3 at two of two colours, no derived rule makes a power
of `(xyz)²` the power of `L` of its length -/
theorem bonds5_infinite (j k : Nat) (w : Tm) :
    Implies (Bonds 4 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo5F bo5B bo5T bo5_lines (bonds_hold bo5F bo5B bo5T 4 bo5_same bo5_cross j) 15 (by decide)
    bo5_xyz.1 bo5_xyz.2 bo5_six k w

/-- so does the bond 5(j + 1) at two reflections of one colour alone: `G₀[5(j + 1)]` is infinite -/
theorem bond5_infinite (j k : Nat) (w : Tm) :
    Implies (BondS 4 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo5F bo5B bo5T bo5_lines
    (fun s t h => bonds_hold bo5F bo5B bo5T 4 bo5_same bo5_cross j s t (Or.inl h)) 15 (by decide)
    bo5_xyz.1 bo5_xyz.2 bo5_six k w

/-- and no collapse rule takes the bonds 5(j + 1) and 3 to a tie of two letters -/
theorem bonds5_no_collapse (j : Nat) : NoCollapse (Bonds 4 j) := fun a b hab =>
  not_implies bo5_lines (bonds_hold bo5F bo5B bo5T 4 bo5_same bo5_cross j) (fun _ => bo5T) (bo5_letters a b hab)

/-! ### The model `bo7` -/

/-- the letter `y` of `bo7`: the images of the points, those of its inverse, and the count at each point -/
def bo7F : TE 63 := ⟨Perm.ofDigits 63
  [3, 8, 12, 7, 0, 14, 23, 10, 9, 1, 11, 4, 13, 2, 27, 26, 38, 34, 29, 22, 5, 46, 43, 45, 6, 36, 30, 28, 32, 15, 33,
    48, 20, 18, 37, 17, 35, 25, 40, 58, 16, 39, 59, 19, 54, 31, 47, 21, 24, 51, 52, 56, 57, 55, 49, 50, 61, 62, 41,
    60, 42, 44, 53]
  [4, 9, 13, 0, 11, 20, 24, 3, 1, 8, 7, 10, 2, 12, 5, 29, 40, 35, 33, 43, 32, 47, 19, 6, 48, 37, 15, 14, 27, 18, 26,
    45, 28, 30, 17, 36, 25, 34, 16, 41, 38, 58, 60, 22, 61, 23, 21, 46, 31, 54, 55, 49, 50, 62, 44, 53, 51, 52, 39,
    42, 59, 56, 57]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 0, 1, 1, 1, 0, 2, 1, 1]⟩

/-- the letter `z` of `bo7`: the images of the points, those of its inverse, and the count at each point -/
def bo7B : TE 63 := ⟨Perm.ofDigits 63
  [5, 4, 10, 2, 16, 6, 0, 25, 20, 18, 1, 32, 36, 30, 19, 13, 3, 41, 39, 28, 38, 24, 31, 22, 40, 26, 7, 45, 8, 52, 9,
    21, 33, 11, 29, 54, 42, 12, 14, 15, 23, 37, 17, 56, 59, 51, 44, 53, 61, 43, 58, 27, 34, 60, 55, 35, 46, 47, 57,
    49, 50, 62, 48]
  [6, 10, 3, 16, 1, 0, 5, 26, 28, 30, 2, 33, 37, 15, 38, 39, 4, 42, 9, 14, 8, 31, 23, 40, 21, 7, 25, 51, 19, 34, 13,
    22, 11, 32, 52, 55, 12, 41, 20, 18, 24, 17, 36, 49, 46, 27, 56, 57, 62, 59, 60, 45, 29, 47, 35, 54, 43, 58, 50,
    44, 53, 48, 61]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]⟩

/-- the letter `x` of `bo7`: the images of the points, those of its inverse, and the count at each point -/
def bo7T : TE 63 := ⟨Perm.ofDigits 63
  [1, 7, 0, 14, 17, 8, 21, 16, 27, 26, 28, 2, 34, 29, 15, 3, 11, 18, 4, 5, 24, 45, 6, 49, 44, 41, 39, 38, 31, 9, 53,
    10, 19, 13, 42, 12, 30, 56, 32, 33, 48, 35, 25, 54, 20, 40, 51, 52, 22, 50, 23, 59, 60, 36, 46, 47, 57, 37, 55,
    61, 62, 43, 58]
  [2, 0, 11, 15, 18, 19, 22, 1, 5, 29, 31, 16, 35, 33, 3, 14, 7, 4, 17, 32, 44, 6, 48, 50, 20, 42, 9, 8, 10, 13, 36,
    28, 38, 39, 12, 41, 53, 57, 27, 26, 45, 25, 34, 61, 24, 21, 54, 55, 40, 23, 49, 46, 47, 30, 43, 58, 37, 56, 62,
    51, 52, 59, 60]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
  dgt [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2, 2, 1, 1, 1, 1]⟩

/-- `bo7` holds the eleven lines -/
theorem bo7_lines : Lines (@cntri 63) bo7F bo7B bo7T cntie :=
  cnperm_lines bo7F bo7B bo7T (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `bo7` keeps every two distinct letters apart -/
theorem bo7_letters (a b : L3) (hab : a ≠ b) :
    cntie (a.tm.ev cntri bo7F bo7B bo7T (fun _ => bo7T)) (b.tm.ev cntri bo7F bo7B bo7T (fun _ => bo7T)) → False := by
  revert hab; cases a <;> cases b <;> decide +kernel

/-- in `bo7` two reflections of one colour have bond 7, at every two distinct letters -/
theorem bo7_same (x y : L3) (hxy : x ≠ y) :
    cntie (cncv bo7F bo7B bo7T (lrep 6 (bondS x y))) (cncv bo7F bo7B bo7T (lrep 6 (lp 2))) := by
  revert hxy; cases x <;> cases y <;> decide +kernel

/-- in `bo7` two reflections of two colours have bond 3, at every three distinct letters -/
theorem bo7_cross (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    cntie (cncv bo7F bo7B bo7T (lrep 2 (bondC x y z))) (cncv bo7F bo7B bo7T (lrep 2 (lp 2))) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo7` neither bond is less: each product is apart from the power of `L` of its length, and 7 and 3 are
prime -/
theorem bo7_exact (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (cntie (cncv bo7F bo7B bo7T (bondS x y)) (cncv bo7F bo7B bo7T (lp 2)) → False) ∧
      (cntie (cncv bo7F bo7B bo7T (bondC x y z)) (cncv bo7F bo7B bo7T (lp 2)) → False) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- in `bo7`, `(xyz)²` fixes the point 5 and its count there is less than six, the count of `L` -/
theorem bo7_xyz : (cncv bo7F bo7B bo7T (xyzp 1)).p.f 5 = 5 ∧ (cncv bo7F bo7B bo7T (xyzp 1)).c 5 < 6 := by
  decide +kernel

/-- `bo7` has six at every point for `L`, which fixes every point -/
theorem bo7_six : cntie (cncv bo7F bo7B bo7T (lp 1)) ⟨Perm.one 63, fun _ => 6⟩ := by
  decide +kernel

/-- with bond 7(j + 1) at two reflections of one colour and bond 3 at two of two colours, no derived rule makes a power
of `(xyz)²` the power of `L` of its length -/
theorem bonds7_infinite (j k : Nat) (w : Tm) :
    Implies (Bonds 6 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo7F bo7B bo7T bo7_lines (bonds_hold bo7F bo7B bo7T 6 bo7_same bo7_cross j) 5 (by decide)
    bo7_xyz.1 bo7_xyz.2 bo7_six k w

/-- so does the bond 7(j + 1) at two reflections of one colour alone: `G₀[7(j + 1)]` is infinite -/
theorem bond7_infinite (j k : Nat) (w : Tm) :
    Implies (BondS 6 j) (pre (xyzp (k + 1)) w) (pre (lp (k + 1)) w) → False :=
  xyz_infinite bo7F bo7B bo7T bo7_lines
    (fun s t h => bonds_hold bo7F bo7B bo7T 6 bo7_same bo7_cross j s t (Or.inl h)) 5 (by decide)
    bo7_xyz.1 bo7_xyz.2 bo7_six k w

/-- and no collapse rule takes the bonds 7(j + 1) and 3 to a tie of two letters -/
theorem bonds7_no_collapse (j : Nat) : NoCollapse (Bonds 6 j) := fun a b hab =>
  not_implies bo7_lines (bonds_hold bo7F bo7B bo7T 6 bo7_same bo7_cross j) (fun _ => bo7T) (bo7_letters a b hab)

/-! ### One bond at distance six -/

/-- `x⁴ y³ x²` and `y³ x² y³ x⁴ y³`, the two ends of a layout of `A₄` up to `G₀`, one after the other -/
def far6 (x y : L3) : List (L3 × L3) :=
  [(x, x), (x, x), (y, y), (y, x), (x, y), (y, y), (x, x), (y, y), (y, x), (x, x), (x, y), (y, y)]

/-- the bond 2 at `far6`, before every word and at every two distinct letters -/
def Far6 (s t : Tm) : Prop :=
  ∃ (x y : L3) (w : Tm), x ≠ y ∧ s = pre (lrep 1 (far6 x y)) w ∧ t = pre (lp 8) w

/-- a model with no count holds the bond 2 at `far6` when its square and the powers of `L` fix every point -/
theorem far6_hold {n : Nat} (F B T : Perm n)
    (h1 : ∀ x y : L3, x ≠ y → ∀ i, i < n → (qcv F B T (lrep 1 (far6 x y))).f i = (qcv F B T (lp 8)).f i) :
    Holds (@qtri n) F B T qtie Far6 := fun s t h ρ =>
  match h with
  | ⟨x, y, w, hxy, hs, ht⟩ => by rw [hs, ht]; exact qtie_pre_of F B T ρ w _ _ (h1 x y hxy)

/-- two readings of the letters with the same images give each string the same images -/
theorem qcv_congr {n : Nat} {F B T F' B' T' : Perm n} (hF : qtie F F') (hB : qtie B B') (hT : qtie T T') :
    ∀ (l : List (L3 × L3)) (i : Nat), i < n → (qcv F B T l).f i = (qcv F' B' T' l).f i
  | [], _, _ => rfl
  | (p, q) :: l, i, hi => by
    have h : ∀ a : L3, qtie (a.q F B T) (a.q F' B' T') := fun | .F => hF | .B => hB | .T => hT
    show (qcv F B T l).f ((q.q F B T).f ((p.q F B T).f i)) = (qcv F' B' T' l).f ((q.q F' B' T').f ((p.q F' B' T').f i))
    rw [h p i hi, h q _ ((p.q F' B' T').f_lt i hi)]
    exact qcv_congr hF hB hT l _ ((q.q F' B' T').f_lt _ ((p.q F' B' T').f_lt i hi))

/-- the letter `y` of `G2`, by the images of the points and those of its inverse -/
def g2tF : Perm 96 := Perm.ofDigits 96
  [9, 32, 1, 2, 3, 6, 7, 0, 60, 17, 34, 11, 55, 40, 56, 24, 51, 5, 16, 42, 12, 20, 21, 27, 73, 44, 75, 81, 18, 13, 29,
    30, 33, 4, 28, 54, 23, 36, 37, 26, 52, 8, 19, 93, 41, 43, 90, 39, 22, 14, 72, 10, 31, 47, 58, 48, 49, 74, 15, 83,
    63, 57, 79, 25, 94, 67, 59, 84, 64, 91, 69, 77, 78, 35, 45, 76, 53, 95, 50, 68, 85, 38, 71, 86, 70, 66, 80, 62,
    89, 82, 46, 65, 92, 61, 87, 88]
  [7, 2, 3, 4, 33, 17, 5, 6, 41, 0, 51, 11, 20, 29, 49, 58, 18, 9, 28, 42, 21, 22, 48, 36, 15, 63, 39, 23, 34, 30, 31,
    52, 1, 32, 10, 73, 37, 38, 81, 47, 13, 44, 19, 45, 25, 74, 90, 53, 55, 56, 78, 16, 40, 76, 35, 12, 14, 61, 54, 66,
    8, 93, 87, 60, 68, 91, 85, 65, 79, 70, 84, 82, 50, 24, 57, 26, 75, 71, 72, 62, 86, 27, 89, 59, 67, 80, 83, 94, 95,
    88, 46, 69, 92, 43, 64, 77]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `z` of `G2`, by the images of the points and those of its inverse -/
def g2tB : Perm 96 := Perm.ofDigits 96
  [3, 0, 37, 18, 34, 5, 57, 22, 7, 8, 9, 12, 1, 44, 31, 21, 47, 14, 11, 24, 16, 50, 42, 2, 23, 33, 13, 26, 27, 15, 76,
    4, 40, 25, 35, 17, 89, 45, 55, 85, 49, 54, 10, 29, 70, 19, 79, 20, 32, 6, 51, 43, 67, 72, 90, 64, 62, 48, 75, 41,
    59, 60, 58, 30, 63, 56, 94, 87, 74, 86, 28, 36, 88, 69, 77, 93, 38, 78, 39, 71, 81, 80, 66, 82, 83, 68, 53, 52,
    73, 91, 61, 46, 84, 65, 92, 95]
  [1, 12, 23, 0, 31, 5, 49, 8, 9, 10, 42, 18, 11, 26, 17, 29, 20, 35, 3, 45, 47, 15, 7, 24, 19, 33, 27, 28, 70, 43,
    63, 14, 48, 25, 4, 34, 71, 2, 76, 78, 32, 59, 22, 51, 13, 37, 91, 16, 57, 40, 21, 50, 87, 86, 41, 38, 65, 6, 62,
    60, 61, 90, 56, 64, 55, 93, 82, 52, 85, 73, 44, 79, 53, 88, 68, 58, 30, 74, 77, 46, 81, 80, 83, 84, 92, 39, 69,
    67, 72, 36, 54, 89, 94, 75, 66, 95]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- the letter `x` of `G2`, by the images of the points and those of its inverse -/
def g2tT : Perm 96 := Perm.ofDigits 96
  [0, 16, 8, 30, 5, 32, 25, 14, 2, 43, 11, 22, 19, 1, 13, 7, 15, 12, 6, 18, 3, 62, 4, 21, 46, 17, 72, 61, 57, 69, 49,
    60, 10, 27, 75, 55, 59, 53, 33, 23, 39, 40, 54, 20, 80, 44, 45, 74, 34, 9, 28, 37, 35, 31, 38, 50, 64, 52, 67, 36,
    65, 42, 41, 24, 73, 51, 26, 66, 29, 68, 56, 58, 71, 47, 70, 48, 83, 84, 76, 92, 63, 77, 82, 87, 90, 95, 79, 93,
    81, 78, 94, 85, 91, 89, 88, 86]
  [0, 13, 8, 20, 22, 4, 18, 15, 2, 49, 32, 10, 17, 14, 7, 16, 1, 25, 19, 12, 43, 23, 11, 39, 63, 6, 66, 33, 50, 68, 3,
    53, 5, 38, 48, 52, 59, 51, 54, 40, 41, 62, 61, 9, 45, 46, 24, 73, 75, 30, 55, 65, 57, 37, 42, 35, 70, 28, 71, 36,
    31, 27, 21, 80, 56, 60, 67, 58, 69, 29, 74, 72, 26, 64, 47, 34, 78, 81, 89, 86, 44, 88, 82, 76, 77, 91, 95, 83,
    94, 93, 84, 92, 79, 87, 90, 85]
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- they are the letters of `G2` -/
theorem g2t_eq : qtie g2F g2tF ∧ qtie g2B g2tB ∧ qtie g2T g2tT := by decide +kernel

/-- a string has the same images in the two writings of the letters of `G2` -/
theorem g2t_qcv (l : List (L3 × L3)) (i : Nat) (hi : i < 96) : (qcv g2F g2B g2T l).f i = (qcv g2tF g2tB g2tT l).f i :=
  qcv_congr g2t_eq.1 g2t_eq.2.1 g2t_eq.2.2 l i hi

/-- a tie of two strings in `G2` is read in the lists -/
theorem g2t_iff (l r : List (L3 × L3)) :
    (∀ i, i < 96 → (qcv g2F g2B g2T l).f i = (qcv g2F g2B g2T r).f i) ↔
      ∀ i, i < 96 → (qcv g2tF g2tB g2tT l).f i = (qcv g2tF g2tB g2tT r).f i :=
  ⟨fun h i hi => (g2t_qcv l i hi).symm.trans ((h i hi).trans (g2t_qcv r i hi)),
    fun h i hi => (g2t_qcv l i hi).trans ((h i hi).trans (g2t_qcv r i hi).symm)⟩

/-- in `G2`, that is `G₀[2]`, the bond at `far6` is 2, at every two distinct letters -/
theorem g2_far6 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 96 → (qcv g2F g2B g2T (lrep 1 (far6 x y))).f i = (qcv g2F g2B g2T (lp 8)).f i) ∧
      ((∀ i, i < 96 → (qcv g2F g2B g2T (far6 x y)).f i = (qcv g2F g2B g2T (lp 4)).f i) → False) := by
  refine (fun h => ⟨(g2t_iff _ _).2 h.1, fun h' => h.2 ((g2t_iff _ _).1 h')⟩ :
    (∀ i, i < 96 → (qcv g2tF g2tB g2tT (lrep 1 (far6 x y))).f i = (qcv g2tF g2tB g2tT (lp 8)).f i) ∧
      ((∀ i, i < 96 → (qcv g2tF g2tB g2tT (far6 x y)).f i = (qcv g2tF g2tB g2tT (lp 4)).f i) → False) → _) ?_
  revert hxy; cases x <;> cases y <;> decide +kernel

/-- in `G2` two reflections of one colour at distance four have bond 2, and two of two colours do not -/
theorem g2_bonds (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (∀ i, i < 96 → (qcv g2F g2B g2T (lrep 1 (bondS x y))).f i = (qcv g2F g2B g2T (lrep 1 (lp 2))).f i) ∧
      ((∀ i, i < 96 → (qcv g2F g2B g2T (lrep 1 (bondC x y z))).f i = (qcv g2F g2B g2T (lrep 1 (lp 2))).f i) →
        False) := by
  refine (fun h => ⟨(g2t_iff _ _).2 h.1, fun h' => h.2 ((g2t_iff _ _).1 h')⟩ :
    (∀ i, i < 96 → (qcv g2tF g2tB g2tT (lrep 1 (bondS x y))).f i = (qcv g2tF g2tB g2tT (lrep 1 (lp 2))).f i) ∧
      ((∀ i, i < 96 →
        (qcv g2tF g2tB g2tT (lrep 1 (bondC x y z))).f i = (qcv g2tF g2tB g2tT (lrep 1 (lp 2))).f i) → False) → _) ?_
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- the letter `y` of `s5c`, by its cycles: a permutation of `0, ..., 4` beside the rotation of `5, 6, 7` -/
def s5cF : Perm 8 := Perm.ofCycles 8 [[0, 2], [1, 3, 4], [5, 6, 7]] (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `s5c`, by its cycles: a permutation of `0, ..., 4` beside the rotation of `5, 6, 7` -/
def s5cB : Perm 8 := Perm.ofCycles 8 [[0, 3, 4], [1, 2], [5, 6, 7]] (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `s5c`, by its cycles: a permutation of `0, ..., 4` beside the rotation of `5, 6, 7` -/
def s5cT : Perm 8 := Perm.ofCycles 8 [[0, 1], [2, 3, 4], [5, 6, 7]] (by decide) (by decide) (by decide) (by decide)

/-- `s5c` holds the eleven lines -/
theorem s5c_lines : Lines (@qtri 8) s5cF s5cB s5cT qtie :=
  qperm_lines s5cF s5cB s5cT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `s5c` keeps every two distinct letters apart -/
theorem s5c_letters (a b : L3) (hab : a ≠ b) :
    qtie (a.tm.ev qtri s5cF s5cB s5cT (fun _ => s5cT)) (b.tm.ev qtri s5cF s5cB s5cT (fun _ => s5cT)) → False := by
  revert hab; cases a <;> cases b <;> decide +kernel

/-- in `s5c` the bond at `far6` is 2, at every two distinct letters -/
theorem s5c_far6 (x y : L3) (hxy : x ≠ y) :
    (∀ i, i < 8 → (qcv s5cF s5cB s5cT (lrep 1 (far6 x y))).f i = (qcv s5cF s5cB s5cT (lp 8)).f i) ∧
      ((∀ i, i < 8 → (qcv s5cF s5cB s5cT (far6 x y)).f i = (qcv s5cF s5cB s5cT (lp 4)).f i) → False) := by
  revert hxy; cases x <;> cases y <;> decide +kernel

/-- in `s5c` two reflections of two colours at distance four have bond 2, and two of one colour do not -/
theorem s5c_bonds (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    (∀ i, i < 8 → (qcv s5cF s5cB s5cT (lrep 1 (bondC x y z))).f i = (qcv s5cF s5cB s5cT (lrep 1 (lp 2))).f i) ∧
      ((∀ i, i < 8 → (qcv s5cF s5cB s5cT (lrep 1 (bondS x y))).f i = (qcv s5cF s5cB s5cT (lrep 1 (lp 2))).f i) →
        False) := by
  revert hxy hyz hxz; cases x <;> cases y <;> cases z <;> decide +kernel

/-- no derived rule takes the bond 2 at `far6` to the bond 2 at two reflections of one colour at distance four -/
theorem far6_not_same (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (w : Tm) :
    Implies Far6 (pre (lrep 1 (bondS x y)) w) (pre (lrep 1 (lp 2)) w) → False :=
  not_implies s5c_lines (far6_hold s5cF s5cB s5cT (fun a b h => (s5c_far6 a b h).1)) (fun _ => s5cT)
    (fun h => (s5c_bonds x y z hxy hyz hxz).2 (qtie_pre_cancel s5cF s5cB s5cT (fun _ => s5cT) w _ _ h))

/-- no derived rule takes the bond 2 at `far6` to the bond 2 at two reflections of two colours at distance four -/
theorem far6_not_cross (x y z : L3) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (w : Tm) :
    Implies Far6 (pre (lrep 1 (bondC x y z)) w) (pre (lrep 1 (lp 2)) w) → False :=
  not_implies g2_lines (far6_hold g2F g2B g2T (fun a b h => (g2_far6 a b h).1)) (fun _ => g2T)
    (fun h => (g2_bonds x y z hxy hyz hxz).2 (qtie_pre_cancel g2F g2B g2T (fun _ => g2T) w _ _ h))

/-- no collapse rule takes the bond 2 at `far6` to a tie of two letters -/
theorem far6_no_collapse : NoCollapse Far6 := fun a b hab =>
  not_implies s5c_lines (far6_hold s5cF s5cB s5cT (fun x y h => (s5c_far6 x y h).1)) (fun _ => s5cT)
    (s5c_letters a b hab)

/-! ### Type `B₃` in `S₇` -/

/-- the letter `y` of `s7`, by its cycle on the points `0, ..., 6` -/
def s7F : Perm 7 := Perm.ofCycles 7 [[1, 3, 4, 6, 2, 5]] (by decide) (by decide) (by decide) (by decide)

/-- the letter `z` of `s7`, by its cycle on the points `0, ..., 6` -/
def s7B : Perm 7 := Perm.ofCycles 7 [[0, 3, 4, 1, 2, 5]] (by decide) (by decide) (by decide) (by decide)

/-- the letter `x` of `s7`, by its cycle on the points `0, ..., 6` -/
def s7T : Perm 7 := Perm.ofCycles 7 [[0, 2, 5, 6, 3, 4]] (by decide) (by decide) (by decide) (by decide)

/-- `s7` holds the eleven lines -/
theorem s7_lines : Lines (@qtri 7) s7F s7B s7T qtie :=
  qperm_lines s7F s7B s7T (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `s7` keeps the three letters apart -/
theorem s7_apart : (qtie s7F s7B → False) ∧ (qtie s7F s7T → False) ∧ (qtie s7B s7T → False) := by decide

/-- `r₁`, the word `xyzxzyx`, the transposition of `0` and `1` in `s7` -/
def b3r1 : List L3 := [.T, .F, .B, .T, .B, .F, .T]

/-- `r₂`, the word `yxzzxyz`, the transposition of `1` and `2` in `s7` -/
def b3r2 : List L3 := [.F, .T, .B, .B, .T, .F, .B]

/-- `r₃`, the word `zzyzyzy`, the product of the transpositions `0 1`, `2 3` and `5 6` in `s7` -/
def b3r3 : List L3 := [.B, .B, .F, .B, .F, .B, .F]

/-- a string of letters written `k` times -/
def lpow : Nat → List L3 → List L3
  | 0, _ => []
  | k + 1, l => l ++ lpow k l

/-- a string of letters fixes every point of `s7` -/
def Fix7 (l : List L3) : Prop := ∀ i, i < 7 → (qw s7F s7B s7T l).f i = i

instance (l : List L3) : Decidable (Fix7 l) :=
  inferInstanceAs (Decidable (∀ i, i < 7 → (qw s7F s7B s7T l).f i = i))

/-- the relations of type `B₃` at `r₁`, `r₂`, `r₃` in `s7`: involutions with bonds 3, 4 and 2 -/
theorem s7_b3 : Fix7 (lpow 2 b3r1) ∧ Fix7 (lpow 2 b3r2) ∧ Fix7 (lpow 2 b3r3) ∧ Fix7 (lpow 3 (b3r1 ++ b3r2)) ∧
    Fix7 (lpow 4 (b3r2 ++ b3r3)) ∧ Fix7 (lpow 2 (b3r1 ++ b3r3)) := by
  decide +kernel

/-- none of them less, and the cube of `r₁ r₂ r₃` moves a point: a quotient of the group of type `B₃` with these bonds
where that cube, its one central element beside the identity, is not the identity is that group -/
theorem s7_b3_exact : (Fix7 b3r1 → False) ∧ (Fix7 b3r2 → False) ∧ (Fix7 b3r3 → False) ∧
    (Fix7 (b3r1 ++ b3r2) → False) ∧ (Fix7 (lpow 2 (b3r2 ++ b3r3)) → False) ∧ (Fix7 (b3r1 ++ b3r3) → False) ∧
    (Fix7 (lpow 3 (b3r1 ++ (b3r2 ++ b3r3))) → False) := by
  decide +kernel

#print axioms cnperm_core
#print axioms cnperm_lines
#print axioms L3.t_ev
#print axioms cncv_lt
#print axioms cnpre_ev
#print axioms cncv_append
#print axioms cncv_lrep
#print axioms cntie_pre_of
#print axioms bonds_hold
#print axioms xyzp_lt
#print axioms xyz_infinite
#print axioms bo3_lines
#print axioms bo3_letters
#print axioms bo3_same
#print axioms bo3_cross
#print axioms bo3_exact
#print axioms bo3_xyz
#print axioms bo3_six
#print axioms bonds3_infinite
#print axioms bond3_infinite
#print axioms bonds3_no_collapse
#print axioms bo4_lines
#print axioms bo4_letters
#print axioms bo4_same
#print axioms bo4_cross
#print axioms bo4_exact
#print axioms bo4_xyz
#print axioms bo4_six
#print axioms bonds4_infinite
#print axioms bond4_infinite
#print axioms bonds4_no_collapse
#print axioms bo5_lines
#print axioms bo5_letters
#print axioms bo5_same
#print axioms bo5_cross
#print axioms bo5_exact
#print axioms bo5_xyz
#print axioms bo5_six
#print axioms bonds5_infinite
#print axioms bond5_infinite
#print axioms bonds5_no_collapse
#print axioms bo7_lines
#print axioms bo7_letters
#print axioms bo7_same
#print axioms bo7_cross
#print axioms bo7_exact
#print axioms bo7_xyz
#print axioms bo7_six
#print axioms bonds7_infinite
#print axioms bond7_infinite
#print axioms bonds7_no_collapse
#print axioms far6_hold
#print axioms qcv_congr
#print axioms g2t_eq
#print axioms g2t_qcv
#print axioms g2t_iff
#print axioms g2_far6
#print axioms g2_bonds
#print axioms s5c_lines
#print axioms s5c_letters
#print axioms s5c_far6
#print axioms s5c_bonds
#print axioms far6_not_same
#print axioms far6_not_cross
#print axioms far6_no_collapse
#print axioms s7_lines
#print axioms s7_apart
#print axioms s7_b3
#print axioms s7_b3_exact

end Tristar3.Meta
