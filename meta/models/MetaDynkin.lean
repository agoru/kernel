module

public import MetaHold

/-! # Metatheorems: the Artin and the Weyl relations of every Dynkin diagram, as ties beside the lines

**A metatheorem**. A statement about every derivation over the lines and a family of ties, read with Lean's core
library, never a step of a derivation (the header of `MetaLines`). It speaks of strings of letters and of the eleven
lines, and of no assembly of them.

A diagram is a matrix `c` of counts on the nodes `0, ..., N`, the entries of a Cartan matrix off its diagonal, without
their sign. Two nodes have the bond 2, 3, 4 or 6 when their two entries are `0, 0`, `1, 1`, `1, 2` or `1, 3`, in either
order (`bond`), and no relation at other entries, as is usual when their product is 4 or more. `Artin c` is the family
of the braid relations `i j i ... = j i j ...` of every two nodes, and `Weyl c` the same with one square for all nodes,
`i i = j j`. Every finite type A, B, C, D, E, F4, G2 is a case, and every affine type; the number of nodes is any.

The maps of `MetaHold` are elementary maps of a vector of integers: `el` adds to every coordinate `k` the multiple `M k
i` of the coordinate of the node `i`. One coordinate more stands beside those of the nodes, and each map adds the
coordinate of its node to it. With -2 at the node and `c k i` at the other nodes they are the reflections of `c` (`rf`),
with 0 at the node and `c k i` with a sign, opposite for the two orders of two nodes, they are transvections (`tv`).
That they hold the relations is one computation for all coordinates: what a string of two nodes adds is four integers,
read off the four entries at the two nodes (`act_wd`), so a braid relation is one equality of integers for each bond
(`co_w`, `co_a`).

- `weyl`: the lines with the ties of `Weyl c`, written in the cubes `cw N i`, tie no two strings of nodes, of one
  number of nodes, whose reflections of `c` differ. The letters stay apart (`weyl_letters`), and so do the nodes
  (`weyl_nodes`). With `coxeter_limit`: when two nodes are not joined, the ties of `Weyl c` are not all chains
  (`weyl_not_chains`), so the premises are needed.
- `artin`: the lines with the ties of `Artin c`, written in the strings `aw N i`, tie no two strings of nodes, of one
  number of nodes, whose transvections of `c` differ. The letters stay apart (`artin_letters`), and so do every two
  nodes with all their powers (`artin_powers`), so the squares are not tied.

When `c i j` is 0 just where `c j i` is, the reflections of `c` represent the Coxeter group of the bonds faithfully, so
`weyl` keeps apart what that group keeps apart (standard: Kac, Infinite dimensional Lie algebras, Proposition 3.13; not
in Lean). The transvections do not represent the Artin group faithfully, already at one bond 3, where the string `0 1`
six times is read as the identity (computed); for that group itself take `hold` with the group as `Y` (the group is not
built here).

The bonds 5 and 7 and more, so the types H3, H4 and the other dihedral ones, are cases of `hold_cubes` with other maps,
not written here.
-/

@[expose] public section

namespace Tristar3.Meta.Hold
open Rank

/-! ## Vectors of integers -/

/-- the vectors of `n` integers -/
def Vc : Nat → Type
  | 0 => Unit
  | n + 1 => Int × Vc n
/-- the coordinate at a place -/
def get : {n : Nat} → Vc n → Fin n → Int
  | 0, _, k => k.elim0
  | _ + 1, v, ⟨0, _⟩ => v.1
  | _ + 1, v, ⟨k + 1, h⟩ => get v.2 ⟨k, Nat.lt_of_succ_lt_succ h⟩
/-- the vector with given coordinates -/
def tab : {n : Nat} → (Fin n → Int) → Vc n
  | 0, _ => ()
  | n + 1, f => (f ⟨0, Nat.zero_lt_succ n⟩, tab fun k => f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
theorem get_tab : ∀ {n : Nat} (f : Fin n → Int) (k : Fin n), get (tab f) k = f k
  | 0, _, k => k.elim0
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, f, ⟨k + 1, h⟩ => get_tab (fun k => f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) ⟨k, Nat.lt_of_succ_lt_succ h⟩
theorem vc_ext : ∀ {n : Nat} {v w : Vc n}, (∀ k, get v k = get w k) → v = w
  | 0, (), (), _ => rfl
  | n + 1, (a, v), (b, w), h => by
    have e : a = b := h ⟨0, Nat.zero_lt_succ n⟩
    have r : v = w := vc_ext fun k => h ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
    rw [e, r]

/-! ## Elementary maps: a multiple of one coordinate added to every coordinate -/

section
variable {n m : Nat} (M : Fin n → Fin m → Int) (r : Fin m → Fin n)

/-- the map of place `i`: to each coordinate `k` the multiple `M k i` of the coordinate `r i` is added -/
def el (i : Fin m) (v : Vc n) : Vc n := tab fun k => get v k + M k i * get v (r i)
theorem get_el (i : Fin m) (v : Vc n) (k : Fin n) : get (el M r i v) k = get v k + M k i * get v (r i) := get_tab _ k

/-- with -2 at its own place the map is its own inverse: a reflection -/
theorem el_refl (i : Fin m) (h : M (r i) i = -2) (v : Vc n) : el M r i (el M r i v) = v := vc_ext fun k => by
  rw [get_el, get_el, get_el, h]
  exact Ex.same (env [get v k, M k i, get v (r i)]) (.add (.add (.v 0) (.mul (.v 1) (.v 2)))
    (.mul (.v 1) (.add (.v 2) (.mul (.c (-2)) (.v 2))))) (.v 0) (by decide +kernel)
/-- with 0 at its own place the map has the opposite multiples as its inverse: a transvection -/
theorem el_tran (i : Fin m) (h : M (r i) i = 0) (v : Vc n) :
    el (fun k i => (-1) * M k i) r i (el M r i v) = v ∧ el M r i (el (fun k i => (-1) * M k i) r i v) = v := by
  constructor <;> refine vc_ext fun k => ?_ <;> rw [get_el, get_el, get_el, h]
  · exact Ex.same (env [get v k, M k i, get v (r i)]) (.add (.add (.v 0) (.mul (.v 1) (.v 2)))
      (.mul (.mul (.c (-1)) (.v 1)) (.add (.v 2) (.mul (.c 0) (.v 2))))) (.v 0) (by decide +kernel)
  · exact Ex.same (env [get v k, M k i, get v (r i)]) (.add (.add (.v 0) (.mul (.mul (.c (-1)) (.v 1)) (.v 2)))
      (.mul (.v 1) (.add (.v 2) (.mul (.mul (.c (-1)) (.c 0)) (.v 2))))) (.v 0) (by decide +kernel)

/-- four integers: the multiples of the coordinates of two places that a string of the two places has added up -/
abbrev Q4 : Type := (Int × Int) × (Int × Int)
/-- one more step, at the first place or at the second; `p q` and `s t` are the entries at the two places -/
def st (p q s t : Int) : Bool → Q4 → Q4
  | false, a => ((a.1.1 + (1 + (p * a.1.1 + q * a.2.1)), a.1.2 + (p * a.1.2 + q * a.2.2)), a.2)
  | true, a => (a.1, (a.2.1 + (s * a.1.1 + t * a.2.1), a.2.2 + (1 + (s * a.1.2 + t * a.2.2))))
def co (p q s t : Int) : List Bool → Q4 → Q4
  | [], a => a
  | b :: l, a => co p q s t l (st p q s t b a)
/-- a string of the two places -/
def wd (i j : Fin m) : List Bool → List (Fin m)
  | [] => []
  | b :: l => (if b then j else i) :: wd i j l
end

section
variable {n N : Nat} (M : Fin n → Fin (N + 1) → Int) (r : Fin (N + 1) → Fin n) (g : Fin (N + 1) → Bj (Vc n))

/-- the coordinates after a string of two places: four integers, read off the four entries at the two places, say what
is added -/
theorem act_wd (hg : ∀ i v, (g i).f v = el M r i v) (i j : Fin (N + 1)) (w : Vc n) :
    ∀ (l : List Bool) (a : Q4) (v : Vc n), (∀ k, get v k = get w k +
      (M k i * (a.1.1 * get w (r i) + a.1.2 * get w (r j)) + M k j * (a.2.1 * get w (r i) + a.2.2 * get w (r j)))) →
    ∀ k, get (act g (wd i j l) v) k =
    get w k + (M k i * ((co (M (r i) i) (M (r i) j) (M (r j) i) (M (r j) j) l a).1.1 * get w (r i) +
        (co (M (r i) i) (M (r i) j) (M (r j) i) (M (r j) j) l a).1.2 * get w (r j)) +
      M k j * ((co (M (r i) i) (M (r i) j) (M (r j) i) (M (r j) j) l a).2.1 * get w (r i) +
        (co (M (r i) i) (M (r i) j) (M (r j) i) (M (r j) j) l a).2.2 * get w (r j)))
  | [], _, _, h => h
  | b :: l, a, v, h => by
    refine act_wd hg i j w l (st _ _ _ _ b a) _ fun k => ?_
    cases b with
    | false =>
      show get ((g i).f v) k = _
      rw [hg, get_el, h k, h (r i)]
      exact Ex.same (env [get w k, M k i, M k j, get w (r i), get w (r j), M (r i) i, M (r i) j, a.1.1, a.1.2,
          a.2.1, a.2.2])
        (.add (.add (.v 0) (.add (.mul (.v 1) (.add (.mul (.v 7) (.v 3)) (.mul (.v 8) (.v 4))))
            (.mul (.v 2) (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))))))
          (.mul (.v 1) (.add (.v 3) (.add (.mul (.v 5) (.add (.mul (.v 7) (.v 3)) (.mul (.v 8) (.v 4))))
            (.mul (.v 6) (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))))))))
        (.add (.v 0) (.add (.mul (.v 1) (.add
            (.mul (.add (.v 7) (.add (.c 1) (.add (.mul (.v 5) (.v 7)) (.mul (.v 6) (.v 9))))) (.v 3))
            (.mul (.add (.v 8) (.add (.mul (.v 5) (.v 8)) (.mul (.v 6) (.v 10)))) (.v 4))))
          (.mul (.v 2) (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4)))))) (by decide +kernel)
    | true =>
      show get ((g j).f v) k = _
      rw [hg, get_el, h k, h (r j)]
      exact Ex.same (env [get w k, M k i, M k j, get w (r i), get w (r j), M (r j) i, M (r j) j, a.1.1, a.1.2,
          a.2.1, a.2.2])
        (.add (.add (.v 0) (.add (.mul (.v 1) (.add (.mul (.v 7) (.v 3)) (.mul (.v 8) (.v 4))))
            (.mul (.v 2) (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))))))
          (.mul (.v 2) (.add (.v 4) (.add (.mul (.v 5) (.add (.mul (.v 7) (.v 3)) (.mul (.v 8) (.v 4))))
            (.mul (.v 6) (.add (.mul (.v 9) (.v 3)) (.mul (.v 10) (.v 4))))))))
        (.add (.v 0) (.add (.mul (.v 1) (.add (.mul (.v 7) (.v 3)) (.mul (.v 8) (.v 4))))
          (.mul (.v 2) (.add
            (.mul (.add (.v 9) (.add (.mul (.v 5) (.v 7)) (.mul (.v 6) (.v 9)))) (.v 3))
            (.mul (.add (.v 10) (.add (.c 1) (.add (.mul (.v 5) (.v 8)) (.mul (.v 6) (.v 10))))) (.v 4))))))
        (by decide +kernel)

/-- two strings of two places with one reading at the four entries have one map -/
theorem act_eq (hg : ∀ i v, (g i).f v = el M r i v) (i j : Fin (N + 1)) (l l' : List Bool)
    (e : co (M (r i) i) (M (r i) j) (M (r j) i) (M (r j) j) l ((0, 0), (0, 0)) =
      co (M (r i) i) (M (r i) j) (M (r j) i) (M (r j) j) l' ((0, 0), (0, 0))) (y : Vc n) :
    act g (wd i j l) y = act g (wd i j l') y := vc_ext fun k => by
  have z : ∀ k, get y k = get y k + (M k i * (0 * get y (r i) + 0 * get y (r j)) +
      M k j * (0 * get y (r i) + 0 * get y (r j))) := fun k =>
    Ex.same (env [get y k, M k i, M k j, get y (r i), get y (r j)]) (.v 0)
      (.add (.v 0) (.add (.mul (.v 1) (.add (.mul (.c 0) (.v 3)) (.mul (.c 0) (.v 4))))
        (.mul (.v 2) (.add (.mul (.c 0) (.v 3)) (.mul (.c 0) (.v 4)))))) (by decide +kernel)
  rw [act_wd M r g hg i j y l ((0, 0), (0, 0)) y z k, act_wd M r g hg i j y l' ((0, 0), (0, 0)) y z k, e]
end

/-! ## Diagrams -/

/-- the bond of two nodes with the entries `a`, `b` of a Cartan matrix, up to sign: 2 for `0, 0`, 3 for `1, 1`, 4 for
`1, 2`, 6 for `1, 3`; no relation is read at other entries -/
def bond : Nat → Nat → Nat
  | 0, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 4
  | 2, 1 => 4
  | 1, 3 => 6
  | 3, 1 => 6
  | _, _ => 0
/-- the two places in turn, `m` letters -/
def alt : Nat → Bool → List Bool
  | 0, _ => []
  | m + 1, b => b :: alt m (!b)

section
variable {N : Nat} (c : Fin (N + 1) → Fin (N + 1) → Nat)
/-- the braid relation of two nodes: `i j i ... = j i j ...`, as many letters on each side as the bond -/
def Artin (u v : List (Fin (N + 1))) : Prop :=
  ∃ i j, (i = j → False) ∧ u = wd i j (alt (bond (c i j) (c j i)) false) ∧ v = wd i j (alt (bond (c i j) (c j i)) true)
/-- the braid relations, and one square for all nodes -/
def Weyl (u v : List (Fin (N + 1))) : Prop := Artin c u v ∨ ∃ i j, u = [i, i] ∧ v = [j, j]

/-- the entries of the reflections: 1 on a coordinate of its own, -2 at the node, `c k i` at another node -/
def wM (k : Fin (N + 2)) (i : Fin (N + 1)) : Int :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨k + 1, h⟩ => if k = i.1 then -2 else .ofNat (c ⟨k, Nat.lt_of_succ_lt_succ h⟩ i)
/-- the entries of the transvections: 1 on a coordinate of its own, 0 at the node, `c k i` at another node with a sign,
the opposite one for the two orders of two nodes -/
def aM (k : Fin (N + 2)) (i : Fin (N + 1)) : Int :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨k + 1, h⟩ => if k = i.1 then 0 else if k < i.1 then .ofNat (c ⟨k, Nat.lt_of_succ_lt_succ h⟩ i)
      else -.ofNat (c ⟨k, Nat.lt_of_succ_lt_succ h⟩ i)
/-- the coordinate of a node -/
def nd (i : Fin (N + 1)) : Fin (N + 2) := ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

theorem wM_self (i : Fin (N + 1)) : wM c (nd i) i = -2 := ite_eq_left rfl
theorem wM_oth {i j : Fin (N + 1)} (h : i = j → False) : wM c (nd i) j = .ofNat (c i j) :=
  ite_eq_right fun e => h (Fin.eq_of_val_eq e)
theorem aM_self (i : Fin (N + 1)) : aM c (nd i) i = 0 := ite_eq_left rfl

/-- the reflections of the matrix `c` -/
def rf (i : Fin (N + 1)) : Bj (Vc (N + 2)) :=
  ⟨el (wM c) nd i, el (wM c) nd i, el_refl _ _ i (wM_self c i), el_refl _ _ i (wM_self c i)⟩
/-- the transvections of the matrix `c` -/
def tv (i : Fin (N + 1)) : Bj (Vc (N + 2)) :=
  ⟨el (aM c) nd i, el (fun k i => (-1) * aM c k i) nd i, fun v => (el_tran _ _ i (aM_self c i) v).1,
    fun v => (el_tran _ _ i (aM_self c i) v).2⟩

theorem wd_len (i j : Fin (N + 1)) : ∀ l l' : List Bool, l.length = l'.length → (wd i j l).length = (wd i j l').length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: l, _ :: l', h => congrArg (· + 1) (wd_len i j l l' (Nat.succ.inj h))
theorem alt_len : ∀ (m : Nat) (b b' : Bool), (alt m b).length = (alt m b').length
  | 0, _, _ => rfl
  | m + 1, b, b' => congrArg (· + 1) (alt_len m (!b) (!b'))

/-- the braid relation of two reflections -/
theorem co_w : ∀ a b : Nat, co (-2) (.ofNat a) (.ofNat b) (-2) (alt (bond a b) false) ((0, 0), (0, 0)) =
    co (-2) (.ofNat a) (.ofNat b) (-2) (alt (bond a b) true) ((0, 0), (0, 0)) := by
  intro a b
  unfold bond
  split
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => rfl
/-- the braid relation of two transvections, at both signs -/
theorem co_a : ∀ a b : Nat, co 0 (.ofNat a) (-.ofNat b) 0 (alt (bond a b) false) ((0, 0), (0, 0)) =
      co 0 (.ofNat a) (-.ofNat b) 0 (alt (bond a b) true) ((0, 0), (0, 0)) ∧
    co 0 (-.ofNat a) (.ofNat b) 0 (alt (bond a b) false) ((0, 0), (0, 0)) =
      co 0 (-.ofNat a) (.ofNat b) 0 (alt (bond a b) true) ((0, 0), (0, 0)) := by
  intro a b
  unfold bond
  split
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => decide +kernel
  next => exact ⟨rfl, rfl⟩

theorem artin_w (u v : List (Fin (N + 1))) (h : Artin c u v) :
    u.length = v.length ∧ ∀ y, act (rf c) u y = act (rf c) v y := by
  obtain ⟨i, j, ne, hu, hv⟩ := h
  subst hu; subst hv
  refine ⟨wd_len i j _ _ (alt_len _ _ _), act_eq (wM c) nd (rf c) (fun _ _ => rfl) i j _ _ ?_⟩
  rw [wM_self, wM_self, wM_oth c ne, wM_oth c fun e => ne e.symm]
  exact co_w _ _
theorem weyl_w (u v : List (Fin (N + 1))) (h : Weyl c u v) :
    u.length = v.length ∧ ∀ y, act (rf c) u y = act (rf c) v y := by
  rcases h with h | ⟨i, j, hu, hv⟩
  · exact artin_w c u v h
  · subst hu; subst hv
    exact ⟨rfl, fun y => (el_refl _ _ i (wM_self c i) y).trans (el_refl _ _ j (wM_self c j) y).symm⟩
theorem artin_a (u v : List (Fin (N + 1))) (h : Artin c u v) :
    u.length = v.length ∧ ∀ y, act (tv c) u y = act (tv c) v y := by
  obtain ⟨i, j, ne, hu, hv⟩ := h
  subst hu; subst hv
  refine ⟨wd_len i j _ _ (alt_len _ _ _), act_eq (aM c) nd (tv c) (fun _ _ => rfl) i j _ _ ?_⟩
  rw [aM_self, aM_self]
  rcases Nat.lt_or_ge i.1 j.1 with h | h
  · have e1 : aM c (nd i) j = .ofNat (c i j) := (ite_eq_right fun e => ne (Fin.eq_of_val_eq e)).trans (ite_eq_left h)
    have e2 : aM c (nd j) i = -.ofNat (c j i) :=
      (ite_eq_right fun e => ne (Fin.eq_of_val_eq e.symm)).trans (ite_eq_right (Nat.lt_asymm h))
    rw [e1, e2]; exact (co_a _ _).1
  · have h' : j.1 < i.1 := (Nat.lt_or_eq_of_le h).elim id fun e => (ne (Fin.eq_of_val_eq e.symm)).elim
    have e1 : aM c (nd i) j = -.ofNat (c i j) :=
      (ite_eq_right fun e => ne (Fin.eq_of_val_eq e)).trans (ite_eq_right (Nat.lt_asymm h'))
    have e2 : aM c (nd j) i = .ofNat (c j i) :=
      (ite_eq_right fun e => ne (Fin.eq_of_val_eq e.symm)).trans (ite_eq_left h')
    rw [e1, e2]; exact (co_a _ _).2

/-- the vector with 1 at the coordinate of a node and 0 at the others -/
def un (i : Fin (N + 1)) : Vc (N + 2) := tab fun k => if k.1 = i.1 + 1 then 1 else 0
theorem un_self (i : Fin (N + 1)) : get (un i) (nd i) = 1 := (get_tab _ _).trans (ite_eq_left rfl)
theorem un_oth {i j : Fin (N + 1)} (h : i = j → False) : get (un i) (nd j) = 0 :=
  (get_tab _ _).trans (ite_eq_right fun e => h (Fin.eq_of_val_eq (Nat.succ.inj e).symm))
/-- the coordinate that belongs to no node -/
def fr0 : Fin (N + 2) := ⟨0, Nat.zero_lt_succ _⟩
theorem un_0 (i : Fin (N + 1)) : get (un i) fr0 = 0 := (get_tab _ _).trans (ite_eq_right fun e => Nat.noConfusion e)

/-- **A metatheorem: the Weyl side.** For every matrix `c` of counts, the relations of its Weyl group written in the
cubes `cw N 0, ..., cw N N` give with the eleven lines no tie between two strings of one number of nodes whose
reflections of `c` differ. -/
theorem weyl (u v : List (Fin (N + 1))) (l : u.length = v.length) (y : Vc (N + 2))
    (ne : act (rf c) u y = act (rf c) v y → False) (w : Tm) :
    Implies (Fam (cw N) (Weyl c)) (fr (lw (cat (cw N) u)) w) (fr (lw (cat (cw N) v)) w) → False :=
  hold_cubes (rf c) (fun i y => el_refl _ _ i (wM_self c i) y) (Weyl c) (weyl_w c) u v l y ne w
/-- the letters stay apart -/
theorem weyl_letters (p q : L3) (ne : p = q → False) : Implies (Fam (cw N) (Weyl c)) p.tm q.tm → False :=
  hold_cubes_letters (Weyl c) (fun u v h => (weyl_w c u v h).1) p q ne
/-- the words of two nodes stay apart -/
theorem weyl_nodes (i j : Fin (N + 1)) (ne : i = j → False) (w : Tm) :
    Implies (Fam (cw N) (Weyl c)) (fr (lw (cat (cw N) [i])) w) (fr (lw (cat (cw N) [j])) w) → False :=
  weyl c [i] [j] rfl (un i) (fun e => by
    have a : get (el (wM c) nd i (un i)) fr0 = get (el (wM c) nd j (un i)) fr0 := congrArg (fun v => get v fr0) e
    rw [get_el, get_el, un_self, un_0, un_oth ne] at a
    exact absurd a (show (0 + 1 * 1 : Int) = 0 + 1 * 0 → False by decide)) w

theorem lw_app : ∀ s l : List L3, lw (s ++ l) = lw s ++ lw l
  | [], _ => rfl
  | a :: s, l => congrArg (a.tm :: ·) (lw_app s l)
theorem lw_at (r : Nat → Wd) : ∀ s : List L3, at_ r (lw s) = lw s
  | [] => rfl
  | a :: s => by
    show _ :: at_ r (lw s) = _
    rw [lw_at r s]; cases a <;> rfl
theorem app_nil : ∀ s : List L3, s ++ [] = s
  | [] => rfl
  | a :: s => congrArg (a :: ·) (app_nil s)
/-- **A metatheorem.** When two nodes are not joined, chains do not give all the ties of `Weyl c`: they would tie the
words of the two nodes, by `coxeter_limit` -/
theorem weyl_not_chains (i j : Fin (N + 1)) (ne : i = j → False) (h : bond (c i j) (c j i) = 2)
    (ch : ∀ u v, Weyl c u v → Rel (lw (cat (cw N) u)) (lw (cat (cw N) v))) : False := by
  have two : ∀ a b : Fin (N + 1), lw (cat (cw N) [a, b]) = lw (cw N a.1) ++ lw (cw N b.1) := fun a b => by
    show lw (cw N a.1 ++ (cw N b.1 ++ [])) = _
    rw [app_nil, lw_app]
  have one : ∀ a : Fin (N + 1), lw (cat (cw N) [a]) = lw (cw N a.1) := fun a => congrArg lw (app_nil _)
  have sq := ch [i, i] [j, j] (.inr ⟨i, j, rfl, rfl⟩)
  have cm := ch [i, j] [j, i] (.inl ⟨i, j, ne, by rw [h]; rfl, by rw [h]; rfl⟩)
  rw [two, two] at sq cm
  refine coxeter_limit _ _ sq cm (fun _ => .l .F) (.l .F) fun k => ?_
  rw [lw_at, lw_at, ← one, ← one] at k
  exact weyl_nodes c i j ne (Wd.l .F).tm fun W tri F B T K l _ ρ => k W tri F B T K l ρ

/-- **A metatheorem: the Artin side.** For every matrix `c` of counts, the braid relations of its diagram written in the
words `aw N 0, ..., aw N N` give with the eleven lines no tie between two strings of one number of nodes whose
transvections of `c` differ. -/
theorem artin (u v : List (Fin (N + 1))) (l : u.length = v.length) (y : Vc (N + 2))
    (ne : act (tv c) u y = act (tv c) v y → False) (w : Tm) :
    Implies (Fam (aw N) (Artin c)) (fr (lw (cat (aw N) u)) w) (fr (lw (cat (aw N) v)) w) → False :=
  hold (tv c) (Artin c) (artin_a c) u v l y ne w
/-- the letters stay apart -/
theorem artin_letters (p q : L3) (ne : p = q → False) : Implies (Fam (aw N) (Artin c)) p.tm q.tm → False :=
  hold_letters (Artin c) (fun u v h => (artin_a c u v h).1) p q ne
/-- a node `n` times -/
def pr (i : Fin (N + 1)) : Nat → List (Fin (N + 1))
  | 0 => []
  | n + 1 => i :: pr i n
theorem pr_len (i j : Fin (N + 1)) : ∀ n, (pr i n).length = (pr j n).length
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (pr_len i j n)
theorem pr_get (i : Fin (N + 1)) : ∀ (n : Nat) (v : Vc (N + 2)),
    get (act (tv c) (pr i n) v) fr0 = get v fr0 + Int.ofNat n * get v (nd i)
  | 0, v => Ex.same (env [get v fr0, get v (nd i)]) (.v 0) (.add (.v 0) (.mul (.c 0) (.v 1))) (by decide +kernel)
  | n + 1, v => by
    show get (act (tv c) (pr i n) (el (aM c) nd i v)) fr0 = _
    rw [pr_get i n, get_el, get_el, aM_self]
    show get v fr0 + 1 * get v (nd i) + Int.ofNat n * (get v (nd i) + 0 * get v (nd i)) =
      get v fr0 + (Int.ofNat n + 1) * get v (nd i)
    exact Ex.same (env [get v fr0, get v (nd i), Int.ofNat n])
      (.add (.add (.v 0) (.mul (.c 1) (.v 1))) (.mul (.v 2) (.add (.v 1) (.mul (.c 0) (.v 1)))))
      (.add (.v 0) (.mul (.add (.v 2) (.c 1)) (.v 1))) (by decide +kernel)
/-- the words of two nodes stay apart, and so do their squares and every power: the relations are those of the Artin
group, not of its Coxeter group -/
theorem artin_powers (i j : Fin (N + 1)) (ne : i = j → False) (n : Nat) (w : Tm) :
    Implies (Fam (aw N) (Artin c)) (fr (lw (cat (aw N) (pr i (n + 1)))) w) (fr (lw (cat (aw N) (pr j (n + 1)))) w) →
      False :=
  artin c _ _ (pr_len i j _) (un i) (fun e => by
    have a := congrArg (fun v => get v fr0) e
    have a' : get (act (tv c) (pr i (n + 1)) (un i)) fr0 = get (act (tv c) (pr j (n + 1)) (un i)) fr0 := a
    rw [pr_get, pr_get, un_self, un_0, un_oth ne, Int.mul_zero, Z.zero_add, Z.mul_comm, Z.one_mul] at a'
    exact Int.noConfusion a' fun h => Nat.noConfusion h) w
end

#print axioms get_tab
#print axioms vc_ext
#print axioms get_el
#print axioms el_refl
#print axioms el_tran
#print axioms act_wd
#print axioms act_eq
#print axioms wM_self
#print axioms wM_oth
#print axioms aM_self
#print axioms wd_len
#print axioms alt_len
#print axioms co_w
#print axioms co_a
#print axioms artin_w
#print axioms weyl_w
#print axioms artin_a
#print axioms un_self
#print axioms un_oth
#print axioms un_0
#print axioms weyl
#print axioms weyl_letters
#print axioms weyl_nodes
#print axioms lw_app
#print axioms lw_at
#print axioms app_nil
#print axioms weyl_not_chains
#print axioms artin
#print axioms artin_letters
#print axioms pr_len
#print axioms pr_get
#print axioms artin_powers

end Tristar3.Meta.Hold
