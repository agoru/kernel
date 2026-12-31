module

public import Free3
public import Least3

/-!
# Bridge: the path total, its reversal formula, and the cut of the cube law

**A bridge**: this file is not a kernel file: it imports Lean's core library and declares an inductive type (the
residues modulo 3). It states facts about strings of the free monoid on `x`, `y`, `z` and about the evaluation of words,
never a step of a result of the kernel. Every theorem is printed and depends on no axiom: no `propext`, no
`Quot.sound`, no `Classical.choice` (no `simp`, no `omega`). An identity of residues is checked at every value of its
variables, by cases.

**The values.** A letter is a residue modulo 3: `x = 0`, `y = 1`, `z = 2`. The twist of a residue `i` by a letter `a`
is `τ_a(i) = 2a - i`: it keeps `a` and exchanges the two other letters, the duality of the frame in which `a` is
self-dual.

**The path total.** The path of a string `w = w_1 ... w_n` is `ψ_1, ..., ψ_n` with
`ψ_m = τ_{w_1}(τ_{w_2}( ... τ_{w_{m-1}}(w_m)))`, the twists applied with the nearest letter first; its total is
`tot w = ψ_1 + ... + ψ_n`. With `k w = w_1 - w_2 + w_3 - ...`, `ℓ w` the length modulo 3 and `σ w = (-1)^n`:

- `tot_app`: `tot (p q) = tot p + ℓ(q) 2 k(p) + σ(p) tot q`, with `ℓ`, `σ` and `k` of a product likewise
  (`lz_app`, `sg_app`, `alt_app`);
- `tot_rv` (the reversal formula): `tot (rev w) = σ(w) (tot w + ℓ(w) k(w))`, at every string.

**The cut**. `q6_cut`: two words tied by `Least` (`Least3`, the least relation that holds the kernel's
rules) at the frame of the letters `(A, C, B)` (read as `x`, `y`, `z`) have strings with the same length modulo 3, the
same sign, the same alternating sum and the same path total. It reads `Least` at a relation of its own, so it is
elimination: a statement of the model, not of the kernel, whose theorems read no tie at another relation.
The four are kept by the nestings and by the congruence (they are read off a product), by each cube clause in front of
every word and behind every word (`b aaa` and `aaa c` agree on all four, since `b + c = 2a`), and by the square in front
of every word and behind every word (`x^6`, `y^6` and `z^6` agree on all four: length `0`, sign `1`, alternating sum
`0`, path total `0`). The pull-back along a pair of letters at either end (the law's rule at a doubled letter, and
`Q6CTie`'s rule at every pair, `Q6Cancel`) keeps them too (the sign is a unit: `inv_cancel_front`, `inv_cancel_back`).
So words whose strings differ on one of the four are never tied: the hub classes `x^6`, `T = xxx.yyy`, `T' = yyy.xxx` at
count 6, `x^9`, `y^9`, `z^9` at count 9, and `x^12`, `T.T`, `T'.T'` at count 12 are pairwise apart, by the alternating
sum (`apart_*`).
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## Residues modulo 3 -/

/-- the residues modulo 3 -/
inductive Z3 : Type where
  | o | i | t

namespace Z3

def add : Z3 → Z3 → Z3
  | o, b => b
  | i, o => i
  | i, i => t
  | i, t => o
  | t, o => t
  | t, i => o
  | t, t => i

def neg : Z3 → Z3
  | o => o
  | i => t
  | t => i

def mul : Z3 → Z3 → Z3
  | o, _ => o
  | i, b => b
  | t, b => neg b

end Z3

open Z3

/-- two residues added to one sum with the same first summand are equal -/
theorem add_cancel : ∀ {a b c : Z3}, add a b = add a c → b = c := by
  intro a b c h
  cases a <;> cases b <;> cases c <;> cases h <;> rfl

/-- a unit cancels -/
theorem mul_cancel : ∀ {u a b : Z3}, mul u u = i → mul u a = mul u b → a = b := by
  intro u a b hu h
  cases u <;> cases a <;> cases b <;> cases hu <;> cases h <;> rfl


/-! ## The path total of a string -/

/-- a letter's residue: `x = 0`, `y = 1`, `z = 2` -/
def val : G → Z3
  | .x => .o
  | .y => .i
  | .z => .t

/-- the twist of `b` by `a`: `2a - b` -/
def tw (a b : Z3) : Z3 := add (add a a) (neg b)

/-- the path: `ψ_m = τ_{w_1}(... τ_{w_{m-1}}(w_m))`, the nearest twist first -/
def path : List G → List Z3
  | [] => []
  | g :: r => val g :: (path r).map (tw (val g))

def sum : List Z3 → Z3
  | [] => .o
  | v :: l => add v (sum l)

/-- the length of a list of residues, modulo 3 -/
def lzz : List Z3 → Z3
  | [] => .o
  | _ :: l => add .i (lzz l)

/-- the path total -/
def tot (w : List G) : Z3 := sum (path w)

/-- the alternating sum `k`: `w_1 - w_2 + w_3 - ...` -/
def alt : List G → Z3
  | [] => .o
  | g :: r => add (val g) (neg (alt r))

/-- the length modulo 3 -/
def lz : List G → Z3
  | [] => .o
  | _ :: r => add .i (lz r)

/-- the sign `(-1)^n` -/
def sg : List G → Z3
  | [] => .i
  | _ :: r => neg (sg r)

/-- the reversal of a string -/
def rv : List G → List G
  | [] => []
  | g :: r => rv r ++ [g]

theorem lzz_map (f : Z3 → Z3) : ∀ l : List Z3, lzz (l.map f) = lzz l
  | [] => rfl
  | _ :: l => congrArg (add .i) (lzz_map f l)

theorem lzz_path : ∀ w : List G, lzz (path w) = lz w
  | [] => rfl
  | g :: r => by
    show add .i (lzz ((path r).map (tw (val g)))) = add .i (lz r)
    rw [lzz_map, lzz_path r]

theorem id_tw : ∀ a v L S : Z3,
    add (tw a v) (add (mul L (add a a)) (neg S)) = add (mul (add .i L) (add a a)) (neg (add v S)) := by
  intro a v L S
  cases a <;> cases v <;> cases L <;> cases S <;> rfl

/-- the twists of a list by one letter: `Σ (2a - v) = len 2a - Σ v` -/
theorem sum_map_tw (a : Z3) : ∀ l : List Z3, sum (l.map (tw a)) = add (mul (lzz l) (add a a)) (neg (sum l))
  | [] => by cases a <;> rfl
  | v :: l => by
    show add (tw a v) (sum (l.map (tw a))) = add (mul (add .i (lzz l)) (add a a)) (neg (add v (sum l)))
    rw [sum_map_tw a l]
    exact id_tw a v (lzz l) (sum l)

/-- `tot (g s) = g + ℓ(s) 2g - tot s` -/
theorem tot_cons (g : G) (s : List G) :
    tot (g :: s) = add (val g) (add (mul (lz s) (add (val g) (val g))) (neg (tot s))) := by
  show add (val g) (sum ((path s).map (tw (val g)))) = _
  rw [sum_map_tw, lzz_path]
  rfl

/-! ## Products -/

theorem id_lz : ∀ a b : Z3, add .i (add a b) = add (add .i a) b := by
  intro a b
  cases a <;> cases b <;> rfl

theorem lz_app : ∀ p q : List G, lz (p ++ q) = add (lz p) (lz q)
  | [], q => by
    show lz q = add .o (lz q)
    cases lz q <;> rfl
  | _ :: r, q => by
    show add .i (lz (r ++ q)) = add (add .i (lz r)) (lz q)
    rw [lz_app r q]
    exact id_lz (lz r) (lz q)

theorem id_sg : ∀ a b : Z3, neg (mul a b) = mul (neg a) b := by
  intro a b
  cases a <;> cases b <;> rfl

theorem sg_app : ∀ p q : List G, sg (p ++ q) = mul (sg p) (sg q)
  | [], q => by
    show sg q = mul .i (sg q)
    cases sg q <;> rfl
  | _ :: r, q => by
    show neg (sg (r ++ q)) = mul (neg (sg r)) (sg q)
    rw [sg_app r q]
    exact id_sg (sg r) (sg q)

theorem id_alt : ∀ a k s q : Z3, add a (neg (add k (mul s q))) = add (add a (neg k)) (mul (neg s) q) := by
  intro a k s q
  cases a <;> cases k <;> cases s <;> cases q <;> rfl

theorem alt_app : ∀ p q : List G, alt (p ++ q) = add (alt p) (mul (sg p) (alt q))
  | [], q => by
    show alt q = add .o (mul .i (alt q))
    cases alt q <;> rfl
  | g :: r, q => by
    show add (val g) (neg (alt (r ++ q))) = add (add (val g) (neg (alt r))) (mul (neg (sg r)) (alt q))
    rw [alt_app r q]
    exact id_alt (val g) (alt r) (sg r) (alt q)

theorem id_tot0 : ∀ lq tq : Z3, tq = add .o (add (mul lq (add .o .o)) (mul .i tq)) := by
  intro lq tq
  cases lq <;> cases tq <;> rfl

theorem id_tot : ∀ a lr lq tr kr sr tq : Z3,
    add a (add (mul (add lr lq) (add a a)) (neg (add tr (add (mul lq (add kr kr)) (mul sr tq)))))
    = add (add a (add (mul lr (add a a)) (neg tr)))
        (add (mul lq (add (add a (neg kr)) (add a (neg kr)))) (mul (neg sr) tq)) := by
  intro a lr lq tr kr sr tq
  cases a <;> cases lr <;> cases lq <;> cases tr <;> cases kr <;> cases sr <;> cases tq <;> rfl

/-- `tot (p q) = tot p + ℓ(q) 2 k(p) + σ(p) tot q` -/
theorem tot_app : ∀ p q : List G,
    tot (p ++ q) = add (tot p) (add (mul (lz q) (add (alt p) (alt p))) (mul (sg p) (tot q)))
  | [], q => id_tot0 (lz q) (tot q)
  | g :: r, q => by
    show tot (g :: (r ++ q)) = _
    rw [tot_cons, lz_app, tot_app r q, tot_cons]
    exact id_tot (val g) (lz r) (lz q) (tot r) (alt r) (sg r) (tot q)

/-! ## The reversal formula -/

theorem id_rv_sg : ∀ s : Z3, mul s (neg .i) = neg s := by
  intro s
  cases s <;> rfl

theorem sg_rv : ∀ w : List G, sg (rv w) = sg w
  | [] => rfl
  | g :: r => by
    show sg (rv r ++ [g]) = neg (sg r)
    rw [sg_app, sg_rv r]
    exact id_rv_sg (sg r)

theorem id_rv_lz : ∀ l : Z3, add l (add .i .o) = add .i l := by
  intro l
  cases l <;> rfl

theorem lz_rv : ∀ w : List G, lz (rv w) = lz w
  | [] => rfl
  | g :: r => by
    show lz (rv r ++ [g]) = add .i (lz r)
    rw [lz_app, lz_rv r]
    exact id_rv_lz (lz r)

theorem id_rv_alt : ∀ s k a : Z3, add (mul (neg s) k) (mul s (add a (neg .o))) = mul (neg (neg s)) (add a (neg k)) := by
  intro s k a
  cases s <;> cases k <;> cases a <;> rfl

/-- `k (rev w) = (-1)^(n-1) k w` -/
theorem alt_rv : ∀ w : List G, alt (rv w) = mul (neg (sg w)) (alt w)
  | [] => rfl
  | g :: r => by
    show alt (rv r ++ [g]) = mul (neg (neg (sg r))) (add (val g) (neg (alt r)))
    rw [alt_app, alt_rv r, sg_rv r]
    exact id_rv_alt (sg r) (alt r) (val g)

theorem id_rv_tot : ∀ s r l k a : Z3,
    add (mul s (add r (mul l k))) (add (mul (add .i .o) (add (mul (neg s) k) (mul (neg s) k)))
      (mul s (add a (add (mul .o (add a a)) (neg .o)))))
    = mul (neg s) (add (add a (add (mul l (add a a)) (neg r))) (mul (add .i l) (add a (neg k)))) := by
  intro s r l k a
  cases s <;> cases r <;> cases l <;> cases k <;> cases a <;> rfl

/-- the reversal formula: `tot (rev w) = (-1)^n (tot w + n k(w))`, `n` the length -/
theorem tot_rv : ∀ w : List G, tot (rv w) = mul (sg w) (add (tot w) (mul (lz w) (alt w)))
  | [] => rfl
  | g :: r => by
    show tot (rv r ++ [g]) = mul (neg (sg r)) (add (tot (g :: r)) (mul (add .i (lz r)) (add (val g) (neg (alt r)))))
    rw [tot_app, tot_rv r, alt_rv r, sg_rv r, tot_cons g r]
    exact id_rv_tot (sg r) (tot r) (lz r) (alt r) (val g)

/-- at a length divisible by 3 the reversal multiplies the path total by the sign -/
theorem tot_rv_three (w : List G) (h : lz w = .o) : tot (rv w) = mul (sg w) (tot w) := by
  rw [tot_rv, h]
  cases sg w <;> cases tot w <;> rfl

/-! ## The four readings of a string, and the cut -/

/-- two strings agree on the length modulo 3, the sign, the alternating sum and the path total -/
def Inv (s s' : List G) : Prop := lz s = lz s' ∧ sg s = sg s' ∧ alt s = alt s' ∧ tot s = tot s'

theorem inv_refl (s : List G) : Inv s s := ⟨rfl, rfl, rfl, rfl⟩

theorem inv_meet {s a c : List G} (h : Inv s a) (k : Inv s c) : Inv a c :=
  ⟨h.1.symm.trans k.1, h.2.1.symm.trans k.2.1, h.2.2.1.symm.trans k.2.2.1, h.2.2.2.symm.trans k.2.2.2⟩

theorem inv_of_eq {s s' : List G} (h : s = s') : Inv s s' := h ▸ inv_refl s

theorem inv_app {p p' q q' : List G} (h : Inv p p') (k : Inv q q') : Inv (p ++ q) (p' ++ q') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lz_app, lz_app, h.1, k.1]
  · rw [sg_app, sg_app, h.2.1, k.2.1]
  · rw [alt_app, alt_app, h.2.2.1, h.2.1, k.2.2.1]
  · rw [tot_app, tot_app, h.2.2.2, h.2.2.1, h.2.1, k.1, k.2.2.2]

theorem sg_unit : ∀ p : List G, mul (sg p) (sg p) = .i
  | [] => rfl
  | _ :: r => by
    show mul (neg (sg r)) (neg (sg r)) = .i
    have h := sg_unit r
    revert h
    cases sg r <;> intro h <;> cases h <;> rfl

/-- a pair in front cancels: the four readings of `p s` and `p s'` agree only if those of `s` and `s'` do -/
theorem inv_cancel_front {p s s' : List G} (h : Inv (p ++ s) (p ++ s')) : Inv s s' := by
  have h1 : lz s = lz s' := add_cancel (by rw [← lz_app, ← lz_app]; exact h.1)
  have h2 : sg s = sg s' := mul_cancel (sg_unit p) (by rw [← sg_app, ← sg_app]; exact h.2.1)
  have h3 : alt s = alt s' :=
    mul_cancel (sg_unit p) (add_cancel (by rw [← alt_app, ← alt_app]; exact h.2.2.1))
  have h4 : tot s = tot s' := by
    have e := h.2.2.2
    rw [tot_app, tot_app, h1] at e
    exact mul_cancel (sg_unit p) (add_cancel (add_cancel e))
  exact ⟨h1, h2, h3, h4⟩

theorem id_comm : ∀ a b : Z3, add a b = add b a := by
  intro a b
  cases a <;> cases b <;> rfl

theorem id_mcomm : ∀ a b : Z3, mul a b = mul b a := by
  intro a b
  cases a <;> cases b <;> rfl

/-- a pair behind cancels -/
theorem inv_cancel_back {p s s' : List G} (h : Inv (s ++ p) (s' ++ p)) : Inv s s' := by
  have h1 : lz s = lz s' := by
    have e := h.1
    rw [lz_app, lz_app, id_comm (lz s), id_comm (lz s')] at e
    exact add_cancel e
  have h2 : sg s = sg s' := by
    have e := h.2.1
    rw [sg_app, sg_app, id_mcomm (sg s), id_mcomm (sg s')] at e
    exact mul_cancel (sg_unit p) e
  have h3 : alt s = alt s' := by
    have e := h.2.2.1
    rw [alt_app, alt_app, h2, id_comm (alt s), id_comm (alt s')] at e
    exact add_cancel e
  have h4 : tot s = tot s' := by
    have e := h.2.2.2
    rw [tot_app, tot_app, h2, h3, id_comm (tot s), id_comm (tot s')] at e
    exact add_cancel e
  exact ⟨h1, h2, h3, h4⟩

/-- the string of a word, at the frame of the letters `(A, C, B)` read as `(x, y, z)` -/
noncomputable def str (u : Word) : List G := (ev .x .z .y u).1

theorem str_tri (u c v : Word) : str (Word.tri u c v) = str u ++ str c ++ str v := rfl

theorem inv_pre {p p' : List G} (s : List G) (h : Inv p p') : Inv (p ++ s) (p' ++ s) := inv_app h (inv_refl s)

theorem inv_post {q q' : List G} (s : List G) (h : Inv q q') : Inv (s ++ q) (s ++ q') := inv_app (inv_refl s) h

theorem back4 (s : List G) (a b c d : G) : s ++ [a] ++ [b] ++ [c] ++ [d] = s ++ [a, b, c, d] := by
  rw [app_assoc, app_assoc, app_assoc]
  rfl

/-- a back clause: `w b a a a` and `w a a a c` -/
theorem inv_back {a b c d a' b' c' d' : G} (s : List G) (h : Inv [a, b, c, d] [a', b', c', d']) :
    Inv (s ++ [a] ++ [b] ++ [c] ++ [d]) (s ++ [a'] ++ [b'] ++ [c'] ++ [d']) := by
  rw [back4, back4]
  exact inv_post s h

theorem n1_eq (a b c d e : List G) : a ++ b ++ c ++ d ++ e = a ++ (b ++ c ++ d) ++ e := by
  rw [app_assoc, app_assoc, app_assoc, app_assoc, app_assoc, app_assoc]

theorem n2_eq (a b c d e : List G) : a ++ (b ++ c ++ d) ++ e = a ++ b ++ (c ++ d ++ e) := by
  rw [app_assoc, app_assoc, app_assoc, app_assoc, app_assoc]

theorem back6 (s : List G) (a b c d e f : G) :
    s ++ [a] ++ [b] ++ [c] ++ [d] ++ [e] ++ [f] = s ++ [a, b, c, d, e, f] := by
  rw [app_assoc, app_assoc, app_assoc, app_assoc, app_assoc]
  rfl

/-- a back square: `w a^6` and `w b^6` -/
theorem inv_back6 {a b c d e f a' b' c' d' e' f' : G} (s : List G)
    (h : Inv [a, b, c, d, e, f] [a', b', c', d', e', f']) :
    Inv (s ++ [a] ++ [b] ++ [c] ++ [d] ++ [e] ++ [f]) (s ++ [a'] ++ [b'] ++ [c'] ++ [d'] ++ [e'] ++ [f']) := by
  rw [back6, back6]
  exact inv_post s h

theorem cancel_back3 {a b s s' : List G} (h : Inv (s ++ a ++ b) (s' ++ a ++ b)) : Inv s s' := by
  rw [app_assoc s a b, app_assoc s' a b] at h
  exact inv_cancel_back h

/-! ## The copies: the twists of the letters and the fifth powers, on strings and on the four readings

The copies of the frame, no rules of the law (`Prelude3`), each a relation of its own given by its
letter images: the three twists of the frame and `a -> a^5`. The four readings are kept by them too: a twist of the
letters moves each of the four by a map of the four that is one to one, and so does `a -> a^5`, which doubles the length
and the path total and keeps the sign and the alternating sum (`inv_twl`, `inv_f5l` and their converses). On strings
they are `twl c`, the twist by the letter `c` (it keeps `c` and exchanges the two others: `twl .x` is the twist `tx`
at the frame of the letters, `twl .y` its `ty`, `twl .z` its `tz`), and `f5l`, each letter written five times. Each
moves the four readings by a map that is one to one at the other readings, so each keeps `Inv` and reflects it. -/

/-- the twist of a letter by the letter `c`: `c` kept, the two others exchanged -/
def twg : G → G → G
  | .x, .x => .x
  | .x, .y => .z
  | .x, .z => .y
  | .y, .x => .z
  | .y, .y => .y
  | .y, .z => .x
  | .z, .x => .y
  | .z, .y => .x
  | .z, .z => .z

/-- a string twisted by the letter `c`, letter by letter -/
def twl (c : G) : List G → List G
  | [] => []
  | g :: r => twg c g :: twl c r

/-- a string with each letter written five times -/
def f5l : List G → List G
  | [] => []
  | g :: r => g :: g :: g :: g :: g :: f5l r

theorem twl_app (c : G) : ∀ (a b : List G), twl c (a ++ b) = twl c a ++ twl c b
  | [], _ => rfl
  | g :: r, b => congrArg (twg c g :: ·) (twl_app c r b)

theorem f5l_app : ∀ (a b : List G), f5l (a ++ b) = f5l a ++ f5l b
  | [], _ => rfl
  | g :: r, b => congrArg (fun l => g :: g :: g :: g :: g :: l) (f5l_app r b)

theorem twg_twg : ∀ (c g : G), twg c (twg c g) = g := by
  intro c g
  cases c <;> cases g <;> rfl

theorem twl_twl (c : G) : ∀ (a : List G), twl c (twl c a) = a
  | [] => rfl
  | g :: r => by
    show twg c (twg c g) :: twl c (twl c r) = g :: r
    rw [twg_twg, twl_twl c r]

theorem lz_twl (c : G) : ∀ (s : List G), lz (twl c s) = lz s
  | [] => rfl
  | _ :: r => congrArg (add .i) (lz_twl c r)

theorem sg_twl (c : G) : ∀ (s : List G), sg (twl c s) = sg s
  | [] => rfl
  | _ :: r => congrArg neg (sg_twl c r)

theorem id_alt_twl : ∀ (c g : G) (s a : Z3),
    add (val (twg c g)) (neg (add (mul (val c) (add .i (neg s))) (neg a)))
    = add (mul (val c) (add .i (neg (neg s)))) (neg (add (val g) (neg a))) := by
  intro c g s a
  cases c <;> cases g <;> cases s <;> cases a <;> rfl

/-- the alternating sum of a twisted string: `c (1 - σ) - k` -/
theorem alt_twl (c : G) : ∀ (s : List G), alt (twl c s) = add (mul (val c) (add .i (neg (sg s)))) (neg (alt s))
  | [] => by cases c <;> rfl
  | g :: r => by
    show add (val (twg c g)) (neg (alt (twl c r))) = add (mul (val c) (add .i (neg (neg (sg r))))) (neg (alt (g :: r)))
    rw [alt_twl c r]
    exact id_alt_twl c g (sg r) (alt r)

theorem id_tot_twl : ∀ (c g : G) (l k : Z3),
    add (val (twg c g)) (add (mul l (add (val (twg c g)) (val (twg c g))))
      (neg (add (mul l (add (val c) (val c))) (neg k))))
    = add (mul (add .i l) (add (val c) (val c))) (neg (add (val g) (add (mul l (add (val g) (val g))) (neg k)))) := by
  intro c g l k
  cases c <;> cases g <;> cases l <;> cases k <;> rfl

/-- the path total of a twisted string: `2c ℓ - tot` -/
theorem tot_twl (c : G) : ∀ (s : List G), tot (twl c s) = add (mul (lz s) (add (val c) (val c))) (neg (tot s))
  | [] => rfl
  | g :: r => by
    show tot (twg c g :: twl c r) = add (mul (add .i (lz r)) (add (val c) (val c))) (neg (tot (g :: r)))
    rw [tot_cons, tot_cons, lz_twl c r, tot_twl c r]
    exact id_tot_twl c g (lz r) (tot r)

theorem id_lz_f5 : ∀ (l : Z3), add .i (add .i (add .i (add .i (add .i (add l l))))) = add (add .i l) (add .i l) := by
  intro l
  cases l <;> rfl

theorem lz_f5l : ∀ (s : List G), lz (f5l s) = add (lz s) (lz s)
  | [] => rfl
  | _ :: r => by
    show add .i (add .i (add .i (add .i (add .i (lz (f5l r)))))) = add (add .i (lz r)) (add .i (lz r))
    rw [lz_f5l r]
    exact id_lz_f5 (lz r)

theorem id_sg_f5 : ∀ (s : Z3), neg (neg (neg (neg (neg s)))) = neg s := by
  intro s
  cases s <;> rfl

theorem sg_f5l : ∀ (s : List G), sg (f5l s) = sg s
  | [] => rfl
  | _ :: r => by
    show neg (neg (neg (neg (neg (sg (f5l r)))))) = neg (sg r)
    rw [sg_f5l r]
    exact id_sg_f5 (sg r)

theorem id_alt_f5 : ∀ (v a : Z3),
    add v (neg (add v (neg (add v (neg (add v (neg (add v (neg a))))))))) = add v (neg a) := by
  intro v a
  cases v <;> cases a <;> rfl

theorem alt_f5l : ∀ (s : List G), alt (f5l s) = alt s
  | [] => rfl
  | g :: r => by
    show add (val g) (neg (add (val g) (neg (add (val g) (neg (add (val g) (neg (add (val g) (neg (alt (f5l r))))))))))) = add (val g) (neg (alt r))
    rw [alt_f5l r]
    exact id_alt_f5 (val g) (alt r)

/-- `tot (a^5 s) = 2a + ℓ(s) 2a - tot s` -/
theorem tot_five (g : G) (s : List G) :
    tot (g :: g :: g :: g :: g :: s) = add (add (val g) (val g)) (add (mul (lz s) (add (val g) (val g))) (neg (tot s))) := by
  have e := tot_app [g, g, g, g, g] s
  cases g <;> exact e

theorem id_tot_f5 : ∀ (v l k : Z3),
    add (add v v) (add (mul (add l l) (add v v)) (neg (add k k)))
    = add (add v (add (mul l (add v v)) (neg k))) (add v (add (mul l (add v v)) (neg k))) := by
  intro v l k
  cases v <;> cases l <;> cases k <;> rfl

theorem tot_f5l : ∀ (s : List G), tot (f5l s) = add (tot s) (tot s)
  | [] => rfl
  | g :: r => by
    show tot (g :: g :: g :: g :: g :: f5l r) = add (tot (g :: r)) (tot (g :: r))
    rw [tot_five, lz_f5l, tot_f5l r, tot_cons]
    exact id_tot_f5 (val g) (lz r) (tot r)

theorem dbl_inj : ∀ {a b : Z3}, add a a = add b b → a = b := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

theorem inv_symm {s s' : List G} (h : Inv s s') : Inv s' s := inv_meet h (inv_refl s)

theorem inv_trans {a b c : List G} (h : Inv a b) (k : Inv b c) : Inv a c := inv_meet (inv_symm h) k

/-- a twist keeps the four readings: each is moved by a map of the readings alone -/
theorem inv_twl (c : G) {s s' : List G} (h : Inv s s') : Inv (twl c s) (twl c s') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lz_twl, lz_twl]; exact h.1
  · rw [sg_twl, sg_twl]; exact h.2.1
  · rw [alt_twl, alt_twl, h.2.1, h.2.2.1]
  · rw [tot_twl, tot_twl, h.1, h.2.2.2]

/-- a twist reflects them: it is its own inverse -/
theorem inv_twl_back (c : G) {s s' : List G} (h : Inv (twl c s) (twl c s')) : Inv s s' := by
  have k := inv_twl c h
  rw [twl_twl, twl_twl] at k
  exact k

/-- the fifth powers keep the four readings: the length and the path total doubled, the sign and the alternating sum
kept -/
theorem inv_f5l {s s' : List G} (h : Inv s s') : Inv (f5l s) (f5l s') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lz_f5l, lz_f5l, h.1]
  · rw [sg_f5l, sg_f5l]; exact h.2.1
  · rw [alt_f5l, alt_f5l]; exact h.2.2.1
  · rw [tot_f5l, tot_f5l, h.2.2.2]

/-- the fifth powers reflect them: doubling is one to one modulo 3 -/
theorem inv_f5l_back {s s' : List G} (h : Inv (f5l s) (f5l s')) : Inv s s' := by
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2.1
  have h4 := h.2.2.2
  rw [lz_f5l, lz_f5l] at h1
  rw [sg_f5l, sg_f5l] at h2
  rw [alt_f5l, alt_f5l] at h3
  rw [tot_f5l, tot_f5l] at h4
  exact ⟨dbl_inj h1, h2, h3, dbl_inj h4⟩

/-! Each copy read at the cut: its relation `Φ u u'` is `Inv (str u') (F (str u))`, `F` the copy on strings. -/

theorem inv_twl_act (c : G) {u u' w w' v v' : Word} (hu : Inv (str u') (twl c (str u)))
    (hw : Inv (str w') (twl c (str w))) (hv : Inv (str v') (twl c (str v))) :
    Inv (str (Word.tri u' w' v')) (twl c (str (Word.tri u w v))) := by
  rw [str_tri, str_tri, twl_app, twl_app]
  exact inv_app (inv_app hu hw) hv

theorem inv_twl_pf (c : G) {u v u' v' : Word} (h : Inv (str u) (str v)) (hu : Inv (str u') (twl c (str u)))
    (hv : Inv (str v') (twl c (str v))) : Inv (str u') (str v') :=
  inv_trans hu (inv_trans (inv_twl c h) (inv_symm hv))

theorem inv_twl_pb (c : G) {u v u' v' : Word} (hu : Inv (str u') (twl c (str u))) (hv : Inv (str v') (twl c (str v)))
    (h : Inv (str u') (str v')) : Inv (str u) (str v) :=
  inv_twl_back c (inv_trans (inv_symm hu) (inv_trans h hv))

theorem inv_twl_sat (c : G) {u u' u'' : Word} (hu : Inv (str u') (twl c (str u)))
    (hu' : Inv (str u'') (twl c (str u))) : Inv (str u') (str u'') :=
  inv_trans hu (inv_symm hu')

theorem inv_f5l_act {u u' w w' v v' : Word} (hu : Inv (str u') (f5l (str u))) (hw : Inv (str w') (f5l (str w)))
    (hv : Inv (str v') (f5l (str v))) : Inv (str (Word.tri u' w' v')) (f5l (str (Word.tri u w v))) := by
  rw [str_tri, str_tri, f5l_app, f5l_app]
  exact inv_app (inv_app hu hw) hv

theorem inv_f5l_pf {u v u' v' : Word} (h : Inv (str u) (str v)) (hu : Inv (str u') (f5l (str u)))
    (hv : Inv (str v') (f5l (str v))) : Inv (str u') (str v') :=
  inv_trans hu (inv_trans (inv_f5l h) (inv_symm hv))

theorem inv_f5l_pb {u v u' v' : Word} (hu : Inv (str u') (f5l (str u))) (hv : Inv (str v') (f5l (str v)))
    (h : Inv (str u') (str v')) : Inv (str u) (str v) :=
  inv_f5l_back (inv_trans (inv_symm hu) (inv_trans h hv))

theorem inv_f5l_sat {u u' u'' : Word} (hu : Inv (str u') (f5l (str u))) (hu' : Inv (str u'') (f5l (str u))) :
    Inv (str u') (str u'') :=
  inv_trans hu (inv_symm hu')

/-- the cut: words tied by `Least` at the frame of the letters have strings that agree on the length
modulo 3, the sign, the alternating sum and the path total -/
theorem q6_cut {u v : Word} (h : Least Word.A Word.C Word.B u v) : Inv (str u) (str v) :=
  h (fun u v => Inv (str u) (str v)) (fun w => inv_refl (str w)) inv_meet
    (fun hu hc hv => inv_app (inv_app hu hc) hv)
    (fun a b d e => inv_of_eq (n1_eq (str a) (str b) (str Word.A) (str d) (str e)))
    (fun a b d e => inv_of_eq (n1_eq (str a) (str b) (str Word.C) (str d) (str e)))
    (fun a b d e => inv_of_eq (n1_eq (str a) (str b) (str Word.B) (str d) (str e)))
    (fun a b d e => inv_of_eq (n2_eq (str a) (str b) (str Word.A) (str d) (str e)))
    (fun a b d e => inv_of_eq (n2_eq (str a) (str b) (str Word.C) (str d) (str e)))
    (fun a b d e => inv_of_eq (n2_eq (str a) (str b) (str Word.B) (str d) (str e)))
    (fun w => inv_pre (str w) (p := [.y, .x, .x, .x]) (p' := [.x, .x, .x, .z]) ⟨rfl, rfl, rfl, rfl⟩)
    (fun w => inv_pre (str w) (p := [.z, .x, .x, .x]) (p' := [.x, .x, .x, .y]) ⟨rfl, rfl, rfl, rfl⟩)
    (fun w => inv_pre (str w) (p := [.x, .y, .y, .y]) (p' := [.y, .y, .y, .z]) ⟨rfl, rfl, rfl, rfl⟩)
    (fun w => inv_pre (str w) (p := [.z, .y, .y, .y]) (p' := [.y, .y, .y, .x]) ⟨rfl, rfl, rfl, rfl⟩)
    (fun w => inv_pre (str w) (p := [.x, .z, .z, .z]) (p' := [.z, .z, .z, .y]) ⟨rfl, rfl, rfl, rfl⟩)
    (fun w => inv_pre (str w) (p := [.y, .z, .z, .z]) (p' := [.z, .z, .z, .x]) ⟨rfl, rfl, rfl, rfl⟩)
    (fun hab => inv_cancel_front (p := [.x, .x]) hab) (fun hab => inv_cancel_front (p := [.y, .y]) hab)
    (fun hab => inv_cancel_front (p := [.z, .z]) hab)
    (fun hab => cancel_back3 hab) (fun hab => cancel_back3 hab) (fun hab => cancel_back3 hab)

/-! ## The hub classes apart -/

/-- words tied by `Least` with one context behind have prefixes with the same alternating sum (through
`q6_cut`, which reads `Least` at `Inv`) -/
theorem alt_of_tie {p p' s : List G} {u v : Word} (hu : str u = p ++ s) (hv : str v = p' ++ s)
    (h : Least Word.A Word.C Word.B u v) : alt p = alt p' := by
  have e := q6_cut h
  rw [hu, hv] at e
  exact (inv_cancel_back e).2.2.1

/-- `xxxxxx` and `xxxyyy` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_P_T (W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A W)))
      (Word.tri Word.A Word.A (Word.tri Word.A Word.C (Word.tri Word.C Word.C W))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .x, .x, .x]) (p' := [.x, .x, .x, .y, .y, .y]) rfl rfl h

/-- `xxxxxx` and `yyyxxx` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_P_T' (W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A W)))
      (Word.tri Word.C Word.C (Word.tri Word.C Word.A (Word.tri Word.A Word.A W))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .x, .x, .x]) (p' := [.y, .y, .y, .x, .x, .x]) rfl rfl h

/-- `xxxyyy` and `yyyxxx` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_T_T' (W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.C (Word.tri Word.C Word.C W)))
      (Word.tri Word.C Word.C (Word.tri Word.C Word.A (Word.tri Word.A Word.A W))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .y, .y, .y]) (p' := [.y, .y, .y, .x, .x, .x]) rfl rfl h

/-- `xxxxxxxxx` and `yyyyyyyyy` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_x9_y9 (P W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A P W)))))
      (Word.tri Word.C Word.C (Word.tri Word.C Word.C (Word.tri Word.C Word.C (Word.tri Word.C Word.C (Word.tri Word.C P W))))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .x, .x, .x, .x, .x, .x]) (p' := [.y, .y, .y, .y, .y, .y, .y, .y, .y]) rfl rfl h

/-- `xxxxxxxxx` and `zzzzzzzzz` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_x9_z9 (P W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A P W)))))
      (Word.tri Word.B Word.B (Word.tri Word.B Word.B (Word.tri Word.B Word.B (Word.tri Word.B Word.B (Word.tri Word.B P W))))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .x, .x, .x, .x, .x, .x]) (p' := [.z, .z, .z, .z, .z, .z, .z, .z, .z]) rfl rfl h

/-- `yyyyyyyyy` and `zzzzzzzzz` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_y9_z9 (P W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.C Word.C (Word.tri Word.C Word.C (Word.tri Word.C Word.C (Word.tri Word.C Word.C (Word.tri Word.C P W)))))
      (Word.tri Word.B Word.B (Word.tri Word.B Word.B (Word.tri Word.B Word.B (Word.tri Word.B Word.B (Word.tri Word.B P W))))) → False :=
  fun h => nomatch alt_of_tie (p := [.y, .y, .y, .y, .y, .y, .y, .y, .y]) (p' := [.z, .z, .z, .z, .z, .z, .z, .z, .z]) rfl rfl h

/-- `xxxxxxxxxxxx` and `xxxyyyxxxyyy` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_P2_TT (W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A W))))))
      (Word.tri Word.A Word.A (Word.tri Word.A Word.C (Word.tri Word.C Word.C (Word.tri Word.A Word.A (Word.tri Word.A Word.C (Word.tri Word.C Word.C W)))))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .x, .x, .x, .x, .x, .x, .x, .x, .x]) (p' := [.x, .x, .x, .y, .y, .y, .x, .x, .x, .y, .y, .y]) rfl rfl h

/-- `xxxxxxxxxxxx` and `yyyxxxyyyxxx` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_P2_T'T' (W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A (Word.tri Word.A Word.A W))))))
      (Word.tri Word.C Word.C (Word.tri Word.C Word.A (Word.tri Word.A Word.A (Word.tri Word.C Word.C (Word.tri Word.C Word.A (Word.tri Word.A Word.A W)))))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .x, .x, .x, .x, .x, .x, .x, .x, .x]) (p' := [.y, .y, .y, .x, .x, .x, .y, .y, .y, .x, .x, .x]) rfl rfl h

/-- `xxxyyyxxxyyy` and `yyyxxxyyyxxx` are never tied by `Least`, in any context: their alternating sums differ
(through `alt_of_tie`) -/
theorem apart_TT_T'T' (W : Word) :
    Least Word.A Word.C Word.B (Word.tri Word.A Word.A (Word.tri Word.A Word.C (Word.tri Word.C Word.C (Word.tri Word.A Word.A (Word.tri Word.A Word.C (Word.tri Word.C Word.C W))))))
      (Word.tri Word.C Word.C (Word.tri Word.C Word.A (Word.tri Word.A Word.A (Word.tri Word.C Word.C (Word.tri Word.C Word.A (Word.tri Word.A Word.A W)))))) → False :=
  fun h => nomatch alt_of_tie (p := [.x, .x, .x, .y, .y, .y, .x, .x, .x, .y, .y, .y]) (p' := [.y, .y, .y, .x, .x, .x, .y, .y, .y, .x, .x, .x]) rfl rfl h

#print axioms add_cancel
#print axioms mul_cancel
#print axioms lzz_map
#print axioms lzz_path
#print axioms id_tw
#print axioms sum_map_tw
#print axioms tot_cons
#print axioms id_lz
#print axioms lz_app
#print axioms id_sg
#print axioms sg_app
#print axioms id_alt
#print axioms alt_app
#print axioms id_tot0
#print axioms id_tot
#print axioms tot_app
#print axioms id_rv_sg
#print axioms sg_rv
#print axioms id_rv_lz
#print axioms lz_rv
#print axioms id_rv_alt
#print axioms alt_rv
#print axioms id_rv_tot
#print axioms tot_rv
#print axioms tot_rv_three
#print axioms inv_refl
#print axioms inv_meet
#print axioms inv_of_eq
#print axioms inv_app
#print axioms sg_unit
#print axioms inv_cancel_front
#print axioms id_comm
#print axioms id_mcomm
#print axioms inv_cancel_back
#print axioms str_tri
#print axioms inv_pre
#print axioms inv_post
#print axioms back4
#print axioms inv_back
#print axioms n1_eq
#print axioms n2_eq
#print axioms back6
#print axioms inv_back6
#print axioms cancel_back3
#print axioms twl_app
#print axioms f5l_app
#print axioms twg_twg
#print axioms twl_twl
#print axioms lz_twl
#print axioms sg_twl
#print axioms id_alt_twl
#print axioms alt_twl
#print axioms id_tot_twl
#print axioms tot_twl
#print axioms id_lz_f5
#print axioms lz_f5l
#print axioms id_sg_f5
#print axioms sg_f5l
#print axioms id_alt_f5
#print axioms alt_f5l
#print axioms tot_five
#print axioms id_tot_f5
#print axioms tot_f5l
#print axioms dbl_inj
#print axioms inv_symm
#print axioms inv_trans
#print axioms inv_twl
#print axioms inv_twl_back
#print axioms inv_f5l
#print axioms inv_f5l_back
#print axioms inv_twl_act
#print axioms inv_twl_pf
#print axioms inv_twl_pb
#print axioms inv_twl_sat
#print axioms inv_f5l_act
#print axioms inv_f5l_pf
#print axioms inv_f5l_pb
#print axioms inv_f5l_sat
#print axioms q6_cut
#print axioms alt_of_tie
#print axioms apart_P_T
#print axioms apart_P_T'
#print axioms apart_T_T'
#print axioms apart_x9_y9
#print axioms apart_x9_z9
#print axioms apart_y9_z9
#print axioms apart_P2_TT
#print axioms apart_P2_T'T'
#print axioms apart_TT_T'T'

end Tristar3.Bridge
