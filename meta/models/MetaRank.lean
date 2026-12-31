module

public import MetaForm
public import MetaPulls

/-! # Metatheorems: loads that chains let commute, and what that forces on the Coxeter and Artin relations of two or
three loads

**A metatheorem**. A statement about every derivation over the lines, read with Lean's core library, never a step of a
derivation (the header of `MetaLines`).

By `tie_iff` of `MetaForm` a tie of closed words is one length and one quaternion. Two quaternions commute exactly when
their parts off the integers are proportional, that is, when they turn about one axis (`Qn.pl_of_comm`,
`Qn.comm_of_pl`). So commuting is transitive off the integers (`Qn.trans'`), and two commuting quaternions of one
square are proportional by integers other than 0 (`Qn.root`). Three statements follow, for loads `a`, `c`, ... that are
any strings of words of the signature, with any word variables. A string is written in front of a word (`fr`), and
chains tie two strings when they tie them in front of every closed word (`Rel`); `at_ r a` is the string `a` at the
values `r` of its variables. Each conclusion is at the closed values of the variables; two loads tied at every closed
value are not shown to be tied as open words.

- `coxeter_limit`: if chains tie the squares of `a` and `c` and state that `a` and `c` commute, chains tie `a` and `c`
  at every value.
- `commute_limit`: if chains state that `a` commutes with `c` and with `d`, then at every value `a` commutes with every
  string, or `c` commutes with `d`.
- `artin_limit`: if chains state `a b a = b a b` and `a c = c a`, then at every value chains state that `c` commutes
  with `(a b)^3`, whatever the relation between `b` and `c`. This is no consequence of the relations: three one-to-one
  maps of the plane over the residues mod 5 hold them with the bond 3, 4 or 5 between `b` and `c`, the types A3, B3 and
  H3, and `c` does not commute with `(a b)^3` (`wab`, `wac`, `wbc3`, `wbc4`, `wbc5`, `wa5`, `wb5`, `wc5`, `w_apart`).

What they say of the finite types rests on facts that are standard and not in Lean. The diagram of a finite type of
rank three or more has two nodes that are not joined, so by `coxeter_limit` chains do not state its Coxeter relations
(squares tied, two nodes that are not joined commuting) with the loads apart at a closed value. The diagram of an
irreducible one contains A3, B3 or H3, and the Artin group of a part of a diagram embeds in that of the whole (van der
Lek), so by `artin_limit` chains do not state its Artin relations faithfully at a closed value.

The conditions used: the three letters and the eleven lines, which give the quaternions; loads that are strings of
words of the signature; relations that are chains, not premises; in the diagram two nodes that are not joined, with
their squares tied on the Coxeter side and a bond 3 next to them on the Artin side. Each statement concludes `False`
from the denial of a chain, so none is a positive statement among congruences and derived rules.
-/

@[expose] public section

namespace Tristar3.Meta.Rank

namespace Qn
theorem add_neg0 (x y : Int) (h : x = y) : x + -y = 0 := by
  rw [h]; exact Ex.same (env [y]) (.add (.v 0) (.neg (.v 0))) (.c 0) (by decide +kernel)

/-- the three coordinates off the integers are proportional -/
def Pl (x y : Qn Int) : Prop := x.b * y.c = x.c * y.b ∧ x.b * y.d = x.d * y.b ∧ x.c * y.d = x.d * y.c

/-- two quaternions that commute turn about one axis -/
theorem pl_of_comm {x y : Qn Int} (h : x * y = y * x) : Pl x y := by
  have ha := add_neg0 _ _ (congrArg a h)
  have hc := add_neg0 _ _ (congrArg Qn.c h)
  have hd := add_neg0 _ _ (congrArg d h)
  have r := env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]
  have e2 : x.b * y.d = x.d * y.b := by
    apply Z.mul_cancel (c := 3) (nz 2)
    have i : 3 * (x.b * y.d) = 3 * (x.d * y.b) + (((x * y).d + -(y * x).d) + -2 * ((x * y).c + -(y * x).c)) :=
      Ex.same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (.mul (.c 3) (.mul (.v 1) (.v 7)))
        (.add (.mul (.c 3) (.mul (.v 3) (.v 5))) (.add (.add (q 0 * q 4).d (.neg (q 4 * q 0).d))
          (.mul (.c (-2)) (.add (q 0 * q 4).c (.neg (q 4 * q 0).c))))) (by decide +kernel)
    rw [i, hc, hd]; exact Int.add_zero _
  refine ⟨?_, e2, ?_⟩
  · have i : x.b * y.c = x.c * y.b + (((x * y).c + -(y * x).c) + 2 * (x.b * y.d + -(x.d * y.b))) :=
      Ex.same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (.mul (.v 1) (.v 6))
        (.add (.mul (.v 2) (.v 5)) (.add (.add (q 0 * q 4).c (.neg (q 4 * q 0).c))
          (.mul (.c 2) (.add (.mul (.v 1) (.v 7)) (.neg (.mul (.v 3) (.v 5))))))) (by decide +kernel)
    rw [i, hc, add_neg0 _ _ e2]; exact Int.add_zero _
  · have i : x.c * y.d = x.d * y.c + ((x * y).a + -(y * x).a) :=
      Ex.same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (.mul (.v 2) (.v 7))
        (.add (.mul (.v 3) (.v 6)) (.add (q 0 * q 4).a (.neg (q 4 * q 0).a))) (by decide +kernel)
    rw [i, ha]; exact Int.add_zero _

/-- two quaternions that turn about one axis commute -/
theorem comm_of_pl {x y : Qn Int} (h : Pl x y) : x * y = y * x := by
  obtain ⟨h1, h2, h3⟩ := h
  have g1 := add_neg0 _ _ h1; have g2 := add_neg0 _ _ h2; have g3 := add_neg0 _ _ h3
  have i : x * y = add' (y * x) ⟨x.c * y.d + -(x.d * y.c), 2 * (x.c * y.d + -(x.d * y.c)),
      (x.b * y.c + -(x.c * y.b)) + -2 * (x.b * y.d + -(x.d * y.b)),
      2 * (x.b * y.c + -(x.c * y.b)) + -(x.b * y.d + -(x.d * y.b))⟩ :=
    same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (q 0 * q 4)
      (add' (q 4 * q 0) ⟨.add (.mul (.v 2) (.v 7)) (.neg (.mul (.v 3) (.v 6))),
        .mul (.c 2) (.add (.mul (.v 2) (.v 7)) (.neg (.mul (.v 3) (.v 6)))),
        .add (.add (.mul (.v 1) (.v 6)) (.neg (.mul (.v 2) (.v 5))))
          (.mul (.c (-2)) (.add (.mul (.v 1) (.v 7)) (.neg (.mul (.v 3) (.v 5))))),
        .add (.mul (.c 2) (.add (.mul (.v 1) (.v 6)) (.neg (.mul (.v 2) (.v 5)))))
          (.neg (.add (.mul (.v 1) (.v 7)) (.neg (.mul (.v 3) (.v 5)))))⟩) (by decide +kernel)
  rw [i, g1, g2, g3]
  exact ext' (Int.add_zero _) (Int.add_zero _) (Int.add_zero _) (Int.add_zero _)

theorem swap3 (a b c : Int) : a * (b * c) = b * (a * c) := by rw [← Z.mul_assoc, Z.mul_comm a b, Z.mul_assoc]
/-- two pairs proportional to one pair that is not `0, 0` are proportional -/
theorem prop1 {x y f g j k : Int} (h1 : x * g = y * f) (h2 : x * k = y * j) (hx : x ≠ 0) : f * k = g * j := by
  apply Z.mul_cancel hx
  rw [swap3, h2, swap3 f y j, ← Z.mul_assoc y, ← h1, Z.mul_assoc]
theorem prop2 {x y f g j k : Int} (h1 : x * g = y * f) (h2 : x * k = y * j) (hy : y ≠ 0) : f * k = g * j :=
  (Z.mul_comm f k).trans ((prop1 h2.symm h1.symm hy).trans (Z.mul_comm j g))

/-- **Commuting is transitive off the centre.** Two quaternions that commute with one that is no integer commute -/
theorem trans' {x y z : Qn Int} (h1 : x * y = y * x) (h2 : x * z = z * x) : x = k x.a ∨ y * z = z * y := by
  obtain ⟨a1, a2, a3⟩ := pl_of_comm h1
  obtain ⟨b1, b2, b3⟩ := pl_of_comm h2
  have third : ∀ {p u v y1 y2 y3 z1 z2 : Int}, p ≠ 0 → u * y3 = p * y1 → v * y3 = p * y2 → u * z2 = v * z1 →
      y1 * z2 = y2 * z1 := by
    intro p u v y1 y2 y3 z1 z2 hp e1 e2 e6
    apply Z.mul_cancel hp
    rw [← Z.mul_assoc, ← e1, ← Z.mul_assoc, ← e2, Z.mul_comm u, Z.mul_comm v, Z.mul_assoc, Z.mul_assoc, e6]
  by_cases hb : x.b = 0
  · by_cases hc : x.c = 0
    · by_cases hd : x.d = 0
      · exact .inl (ext' rfl hb hc hd)
      · refine .inr (comm_of_pl ⟨?_, prop2 a2 b2 hd, prop2 a3 b3 hd⟩)
        exact third hd a2 a3 b1
    · refine .inr (comm_of_pl ⟨prop2 a1 b1 hc, ?_, prop1 a3 b3 hc⟩)
      exact third hc a1 a3.symm b2
  · refine .inr (comm_of_pl ⟨prop1 a1 b1 hb, prop1 a2 b2 hb, ?_⟩)
    exact third hb a1.symm a2.symm b3

/-- a square is a count, 0 only at 0 -/
theorem sq (x : Int) : ∃ n : Nat, x * x = Int.ofNat n ∧ (n = 0 → x = 0) := by
  cases x with
  | ofNat n =>
    exact ⟨n * n, rfl, fun h => (Z.nat_mul_zero h).elim (fun e => congrArg Int.ofNat e) (fun e => congrArg Int.ofNat e)⟩
  | negSucc n =>
    exact ⟨(n + 1) * (n + 1), rfl, fun h =>
      (Z.nat_mul_zero h).elim (fun e => Nat.noConfusion e) (fun e => Nat.noConfusion e)⟩
/-- the norm is 0 only at 0 -/
theorem norm0 {x : Qn Int} (h : norm x = 0) : x = k 0 := by
  obtain ⟨n1, e1, z1⟩ := sq (2 * x.a + -x.b)
  obtain ⟨n2, e2, z2⟩ := sq x.b
  obtain ⟨n3, e3, z3⟩ := sq (2 * x.c + -x.d)
  obtain ⟨n4, e4, z4⟩ := sq x.d
  have i : 4 * norm x = ((2 * x.a + -x.b) * (2 * x.a + -x.b) + 3 * (x.b * x.b)) +
      ((2 * x.c + -x.d) * (2 * x.c + -x.d) + 3 * (x.d * x.d)) :=
    Ex.same (env [x.a, x.b, x.c, x.d]) (.mul (.c 4) (norm' (q 0)))
      (.add (.add (.mul (.add (.mul (.c 2) (.v 0)) (.neg (.v 1))) (.add (.mul (.c 2) (.v 0)) (.neg (.v 1))))
          (.mul (.c 3) (.mul (.v 1) (.v 1))))
        (.add (.mul (.add (.mul (.c 2) (.v 2)) (.neg (.v 3))) (.add (.mul (.c 2) (.v 2)) (.neg (.v 3))))
          (.mul (.c 3) (.mul (.v 3) (.v 3))))) (by decide +kernel)
  rw [h, e1, e2, e3, e4] at i
  have j : 0 = n1 + 3 * n2 + (n3 + 3 * n4) := Int.ofNat.inj i
  have a0 := Nat.eq_zero_of_add_eq_zero j.symm
  have a1 := Nat.eq_zero_of_add_eq_zero a0.1
  have a2 := Nat.eq_zero_of_add_eq_zero a0.2
  have t : ∀ {n : Nat}, 3 * n = 0 → n = 0 := fun e => (Z.nat_mul_zero e).elim (fun e => Nat.noConfusion e) id
  have hb := z2 (t a1.2)
  have hd := z4 (t a2.2)
  have ha := z1 a1.1
  have hc := z3 a2.1
  rw [hb] at ha; rw [hd] at hc
  have two : ∀ {y : Int}, 2 * y + -0 = 0 → y = 0 := fun e =>
    (Z.mul_zero_cases ((Int.add_zero _).symm.trans e)).elim (fun e => absurd e (nz 1)) id
  exact ext' (two ha) hb (two hc) hd
/-- a product is 0 only with a factor 0 -/
theorem mul0 {x y : Qn Int} (h : x * y = k 0) : x = k 0 ∨ y = k 0 := by
  by_cases hn : norm x = 0
  · exact .inl (norm0 hn)
  · refine .inr (k_cancel hn ?_)
    have e : k (norm x) * y = conj x * k 0 := by rw [← conj_mul, mul_assoc, h]
    rw [e, k_mul, Int.mul_zero]
    exact same (env [x.a, x.b, x.c, x.d]) (mul' (conj' (q 0)) ⟨.c 0, .c 0, .c 0, .c 0⟩) ⟨.c 0, .c 0, .c 0, .c 0⟩
      (by decide +kernel)

/-- two quaternions that commute and have one square are proportional by integers other than 0 -/
theorem root {x y : Qn Int} (h : x * y = y * x) (s : x * x = y * y) : Pr x y := by
  have e : (x + -y) * (x + y) = k 0 := by
    have i : (x + -y) * (x + y) = (x * x + -(y * y)) + (x * y + -(y * x)) :=
      same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) ((q 0 + -(q 4)) * (q 0 + q 4))
        ((q 0 * q 0 + -(q 4 * q 4)) + (q 0 * q 4 + -(q 4 * q 0))) (by decide +kernel)
    have z : ∀ w : Qn Int, w + -w = k 0 := fun w =>
      same (env [w.a, w.b, w.c, w.d]) (q 0 + -(q 0)) ⟨.c 0, .c 0, .c 0, .c 0⟩ (by decide +kernel)
    rw [i, h, s, z, z]; rfl
  have back : ∀ w : Qn Int, w + k 0 = w := fun w =>
    ext' (Int.add_zero _) (Int.add_zero _) (Int.add_zero _) (Int.add_zero _)
  rcases mul0 e with e | e
  · refine .of_eq ?_
    have i : x = y + (x + -y) :=
      same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (q 0) (q 4 + (q 0 + -(q 4))) (by decide +kernel)
    rw [i, e, back]
  · refine ⟨1, -1, Pr.one0, fun h => Int.noConfusion h, ?_⟩
    have i : k 1 * x = k (-1) * y + (x + y) :=
      same (env [x.a, x.b, x.c, x.d, y.a, y.b, y.c, y.d]) (mul' ⟨.c 1, .c 0, .c 0, .c 0⟩ (q 0))
        (add' (mul' ⟨.c (-1), .c 0, .c 0, .c 0⟩ (q 4)) (q 0 + q 4)) (by decide +kernel)
    rw [i, e, back]
end Qn

/-! ## The limit, as statements about the chains -/

/-- a word with variables at a value of each variable, a closed word -/
def clo (r : Nat → Wd) (s : Tm) : Wd := s.ev Wd.tri (.l .F) (.l .B) (.l .T) r
/-- a closed word as a word of the signature -/
def Wd.tm : Wd → Tm
  | .l .F => .F
  | .l .B => .B
  | .l .T => .T
  | .tri a b c => .tri a.tm b.tm c.tm

/-- a tie of the least relation is no tie that no chain concludes -/
theorem chain_of_tie {u v : Wd} (t : Tie u v) (h : Chain u.tm v.tm → False) : False := by
  apply h
  clear h
  intro Word tri F B T K L r
  induction t with
  | carry u v a c _ ih => exact L.carry _ _ _ _ ih
  | pullF a b u v _ ih => exact L.pullF _ _ _ _ ih
  | pullB a b u v _ ih => exact L.pullB _ _ _ _ ih
  | ex p q =>
    have rf : ∀ u : Word, K u u := fun u =>
      L.pullF (tri u u u) u u u (L.meet _ _ _ (L.nest u u u u u) (L.nest u u u u u))
    cases p <;> cases q
    · exact rf _
    · exact L.eFBT
    · exact L.eFTB
    · exact L.eBFT
    · exact rf _
    · exact L.eBTF
    · exact L.eTFB
    · exact L.eTBF
    · exact rf _
  | meet a b c _ _ i1 i2 => exact L.meet _ _ _ i1 i2
  | nest a b l d e => exact L.nest _ _ _ _ _

/-- a closed word as a word of the signature, read among the closed words, is itself -/
theorem tm_ev (r : Nat → Wd) : ∀ u : Wd, clo r u.tm = u
  | .l .F => rfl
  | .l .B => rfl
  | .l .T => rfl
  | .tri a b c => by
      show Wd.tri (clo r a.tm) (clo r b.tm) (clo r c.tm) = _
      rw [tm_ev r a, tm_ev r b, tm_ev r c]
/-- **A metatheorem.** Two closed words with two lengths or two quaternions are tied by no chain -/
theorem quat_no_chain (u v : Wd) (h : u.len = v.len → u.q = v.q → False) (c : Chain u.tm v.tm) : False := by
  have k : Kq (clo (fun _ => .l .T) u.tm) (clo (fun _ => .l .T) v.tm) := c Wd Wd.tri (.l .F) (.l .B) (.l .T) Kq kq_lines _
  rw [tm_ev, tm_ev] at k
  exact h k.1 k.2
/-- **A metatheorem.** Two closed words with one length and one quaternion are tied by a chain -/
theorem quat_chain (u v : Wd) (hl : u.len = v.len) (h : u.q = v.q) (n : Chain u.tm v.tm → False) : False :=
  chain_of_tie (tie_of_pr hl (.of_eq h)) n

/-! ## Strings of words, tied in front of every word -/

/-- a string of words in front of the word `w`, as a word: the words of the string by pairs, and behind an odd number of
them the word `w` and one letter -/
def fr : List Tm → Tm → Tm
  | [], w => w
  | [u], w => .tri u w .T
  | u :: v :: s, w => .tri u v (fr s w)
/-- chains tie the string `s` to the string `t` in front of every closed word -/
def Rel (s t : List Tm) : Prop := ∀ w : Wd, Chain (fr s w.tm) (fr t w.tm)

/-- the values of a string of words at values of the word variables -/
def vals (r : Nat → Wd) : List Tm → List Wd
  | [] => []
  | a :: s => clo r a :: vals r s
/-- closed words as words of the signature -/
def tms : List Wd → List Tm
  | [] => []
  | u :: s => u.tm :: tms s
/-- a string of words at values of the word variables -/
def at_ (r : Nat → Wd) (s : List Tm) : List Tm := tms (vals r s)
/-- `fr` on closed words -/
def frw : List Wd → Wd → Wd
  | [], w => w
  | [u], w => .tri u w (.l .T)
  | u :: v :: s, w => .tri u v (frw s w)
/-- the quaternion of a string -/
def qs : List Wd → Qn Int
  | [] => Qn.k 1
  | u :: s => u.q * qs s
/-- the length of a string -/
def sl : List Wd → Nat
  | [] => 0
  | u :: s => u.len + sl s
/-- whether a string has an odd number of words -/
def od : List Wd → Bool
  | [] => false
  | _ :: s => !(od s)
/-- the letter behind an odd string: its quaternion -/
def tq : Bool → Qn Int
  | true => lq .T
  | false => Qn.k 1
/-- the letter behind an odd string: its length -/
def tn : Bool → Nat
  | true => 1
  | false => 0

theorem nn (b : Bool) : (!(!b)) = b := by cases b <;> rfl
theorem clo_fr (r : Nat → Wd) : ∀ (s : List Tm) (w : Wd), clo r (fr s w.tm) = frw (vals r s) w
  | [], w => tm_ev r w
  | [u], w => by
      show Wd.tri (clo r u) (clo r w.tm) (.l .T) = _
      rw [tm_ev]; rfl
  | u :: v :: s, w => by
      show Wd.tri (clo r u) (clo r v) (clo r (fr s w.tm)) = _
      rw [clo_fr r s w]; rfl
theorem tm_fr : ∀ (s : List Wd) (w : Wd), fr (tms s) w.tm = (frw s w).tm
  | [], _ => rfl
  | [_], _ => rfl
  | u :: v :: s, w => by
      show Tm.tri u.tm v.tm (fr (tms s) w.tm) = Tm.tri u.tm v.tm (frw s w).tm
      rw [tm_fr s w]
theorem q_fr : ∀ (s : List Wd) (w : Wd), (frw s w).q = qs s * (w.q * tq (od s))
  | [], w => by
      show w.q = Qn.k 1 * (w.q * Qn.k 1)
      rw [Qn.one_mul, Qn.mul_one]
  | [u], w => by
      show u.q * w.q * lq .T = u.q * Qn.k 1 * (w.q * lq .T)
      rw [Qn.mul_one, Qn.mul_assoc]
  | u :: v :: s, w => by
      show u.q * v.q * (frw s w).q = u.q * (v.q * qs s) * (w.q * tq (!(!(od s))))
      rw [q_fr s w, nn, Qn.mul_assoc, Qn.mul_assoc u.q, Qn.mul_assoc v.q]
theorem len_fr : ∀ (s : List Wd) (w : Wd), (frw s w).len = sl s + (w.len + tn (od s))
  | [], w => by
      show w.len = 0 + w.len
      rw [Nat.zero_add]
  | [u], w => by
      show u.len + w.len + 1 = u.len + (w.len + 1)
      rw [Nat.add_assoc]
  | u :: v :: s, w => by
      show u.len + v.len + (frw s w).len = u.len + (v.len + sl s) + (w.len + tn (!(!(od s))))
      rw [len_fr s w, nn, Nat.add_assoc, Nat.add_assoc u.len, Nat.add_assoc v.len]

theorem vals_app (r : Nat → Wd) : ∀ s t : List Tm, vals r (s ++ t) = vals r s ++ vals r t
  | [], _ => rfl
  | a :: s, t => congrArg (clo r a :: ·) (vals_app r s t)
theorem qs_app : ∀ s t : List Wd, qs (s ++ t) = qs s * qs t
  | [], t => (Qn.one_mul (qs t)).symm
  | u :: s, t => by
      show u.q * qs (s ++ t) = u.q * qs s * qs t
      rw [qs_app s t, Qn.mul_assoc]
theorem sl_app : ∀ s t : List Wd, sl (s ++ t) = sl s + sl t
  | [], t => (Nat.zero_add (sl t)).symm
  | u :: s, t => by
      show u.len + sl (s ++ t) = u.len + sl s + sl t
      rw [sl_app s t, Nat.add_assoc]
theorem od_app : ∀ s t : List Wd, od (s ++ t) = bif od s then !(od t) else od t
  | [], _ => rfl
  | u :: s, t => by
      show (!(od (s ++ t))) = bif !(od s) then !(od t) else od t
      rw [od_app s t]; cases od s <;> cases od t <;> rfl
theorem od_comm (s t : List Wd) : od (s ++ t) = od (t ++ s) := by
  rw [od_app, od_app]; cases od s <;> cases od t <;> rfl
theorem inv_one : Inv (Qn.k 1) := ⟨Qn.k 1, 1, Pr.one0, Qn.one_mul _, Qn.one_mul _⟩
theorem inv_qs : ∀ s : List Wd, Inv (qs s)
  | [] => inv_one
  | u :: s => inv_mul u.inv (inv_qs s)
theorem inv_tq : ∀ b : Bool, Inv (tq b)
  | true => inv_lq .T
  | false => inv_one

/-- the parity of a count -/
def pn : Nat → Bool
  | 0 => false
  | n + 1 => !(pn n)
theorem pn_add (m : Nat) : ∀ n : Nat, pn (m + n) = bif pn m then !(pn n) else pn n
  | 0 => by show pn m = bif pn m then true else false; cases pn m <;> rfl
  | n + 1 => by
      show (!(pn (m + n))) = bif pn m then !(!(pn n)) else !(pn n)
      rw [pn_add m n]; cases pn m <;> cases pn n <;> rfl
theorem pn_len : ∀ w : Wd, pn w.len = true
  | .l .F => rfl
  | .l .B => rfl
  | .l .T => rfl
  | .tri a b c => by
      show pn (a.len + b.len + c.len) = true
      rw [pn_add, pn_add, pn_len a, pn_len b, pn_len c]; rfl
theorem pn_sl : ∀ s : List Wd, pn (sl s) = od s
  | [] => rfl
  | u :: s => by
      show pn (u.len + sl s) = !(od s)
      rw [pn_add, pn_len, pn_sl s]; rfl

theorem odd_apart (x y : Qn Int) (ix : Inv x) (h1 : x * (lq .T * lq .T) = y * (lq .T * Qn.k 1))
    (h2 : x * (lq .B * lq .T) = y * (lq .B * Qn.k 1)) : False := by
  rw [Qn.mul_one, ← Qn.mul_assoc] at h1
  have e : x * lq .T = y := rcancel (inv_lq .T) h1
  rw [Qn.mul_one, ← e, Qn.mul_assoc] at h2
  exact absurd (congrArg Qn.b (lcancel ix h2)) (by decide +kernel)

/-- strings that chains tie have, at every value of the variables, one length and one quaternion, and an even number of
words both or an odd number both -/
theorem rel_q {s t : List Tm} (h : Rel s t) (r : Nat → Wd) :
    sl (vals r s) = sl (vals r t) ∧ qs (vals r s) = qs (vals r t) := by
  have g : ∀ w : Wd, Kq (frw (vals r s) w) (frw (vals r t) w) := fun w => by
    rw [← clo_fr, ← clo_fr]
    exact h w Wd Wd.tri (.l .F) (.l .B) (.l .T) Kq kq_lines r
  have gT := g (.l .T)
  have gB := (g (.l .B)).2
  have gt := gT.2
  have gl := gT.1
  rw [q_fr, q_fr] at gt gB
  rw [len_fr, len_fr] at gl
  have is := inv_qs (vals r s)
  have it := inv_qs (vals r t)
  generalize od (vals r s) = o at *
  generalize od (vals r t) = o' at *
  cases o <;> cases o'
  · exact ⟨Nat.succ.inj gl, rcancel (inv_mul (inv_lq .T) inv_one) gt⟩
  · exact (odd_apart _ _ it gt.symm gB.symm).elim
  · exact (odd_apart _ _ is gt gB).elim
  · exact ⟨Nat.succ.inj (Nat.succ.inj gl), rcancel (inv_mul (inv_lq .T) (inv_lq .T)) gt⟩
/-- two strings of closed words of one length and with proportional quaternions are tied by a chain in front of every
closed word -/
theorem str_chain (s t : List Wd) (l : sl s = sl t) (p : Pr (qs s) (qs t)) (w : Wd)
    (n : Chain (fr (tms s) w.tm) (fr (tms t) w.tm) → False) : False := by
  have o : od s = od t := by rw [← pn_sl, ← pn_sl, l]
  rw [tm_fr, tm_fr] at n
  refine chain_of_tie (tie_of_pr ?_ ?_) n
  · rw [len_fr, len_fr, o, l]
  · rw [q_fr, q_fr, o]; exact .mul p (.of_eq rfl)
/-- two strings of words whose quaternions commute, at values of the variables, commute by a chain -/
theorem comm_chain (r : Nat → Wd) (s t : List Tm) (h : qs (vals r s) * qs (vals r t) = qs (vals r t) * qs (vals r s))
    (w : Wd) (n : Chain (fr (at_ r (s ++ t)) w.tm) (fr (at_ r (t ++ s)) w.tm) → False) : False := by
  refine str_chain _ _ ?_ ?_ w n
  · rw [vals_app, vals_app, sl_app, sl_app, Nat.add_comm]
  · rw [vals_app, vals_app, qs_app, qs_app]; exact .of_eq h
/-- the quaternions of two strings that chains let commute commute -/
theorem comm_q {s t : List Tm} (h : Rel (s ++ t) (t ++ s)) (r : Nat → Wd) :
    qs (vals r s) * qs (vals r t) = qs (vals r t) * qs (vals r s) := by
  have m := (rel_q h r).2
  rw [vals_app, vals_app, qs_app, qs_app] at m
  exact m
theorem dbl : ∀ p q : Nat, p + p = q + q → p = q
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | p + 1, q + 1, h => by
      have h1 : p + 1 + p = q + 1 + q := Nat.succ.inj h
      rw [Nat.succ_add, Nat.succ_add] at h1
      rw [dbl p q (Nat.succ.inj h1)]

/-! ## The limits -/

/-- **A metatheorem: the Coxeter side.** Two loads `a`, `c`, strings of words of the signature with any word variables,
whose squares are tied by chains and which commute by chains, are tied by chains at every value of their variables. -/
theorem coxeter_limit (a c : List Tm) (sq : Rel (a ++ a) (c ++ c)) (cm : Rel (a ++ c) (c ++ a)) (r : Nat → Wd) (w : Wd)
    (n : Chain (fr (at_ r a) w.tm) (fr (at_ r c) w.tm) → False) : False := by
  have s := rel_q sq r
  rw [vals_app, vals_app, sl_app, sl_app, qs_app, qs_app] at s
  exact str_chain _ _ (dbl _ _ s.1) (Qn.root (comm_q cm r) s.2) w n

/-- **A metatheorem.** If chains state that the load `a` commutes with `c` and with `d`, then at every value of the
variables `a` commutes with every string `e` by a chain, or `c` commutes with `d` by a chain. -/
theorem commute_limit (a c d e : List Tm) (h1 : Rel (a ++ c) (c ++ a)) (h2 : Rel (a ++ d) (d ++ a)) (r : Nat → Wd)
    (w w' : Wd) (n1 : Chain (fr (at_ r (a ++ e)) w.tm) (fr (at_ r (e ++ a)) w.tm) → False)
    (n2 : Chain (fr (at_ r (c ++ d)) w'.tm) (fr (at_ r (d ++ c)) w'.tm) → False) : False := by
  rcases Qn.trans' (comm_q h1 r) (comm_q h2 r) with h | h
  · refine comm_chain r a e ?_ w n1
    rw [h]; exact Qn.k_comm _ _
  · exact comm_chain r c d h w' n2

/-- **A metatheorem: the Artin side.** If chains state the relations `a b a = b a b` and `a c = c a` between three
loads, strings of words of the signature with any word variables, then at every value of the variables `(a b)^3`, the
full twist of `a` and `b`, commutes with `c` by a chain. -/
theorem artin_limit (a b c : List Tm) (h1 : Rel (a ++ b ++ a) (b ++ a ++ b)) (h2 : Rel (a ++ c) (c ++ a)) (r : Nat → Wd)
    (w : Wd) (n : Chain (fr (at_ r (a ++ b ++ a ++ (b ++ a ++ b) ++ c)) w.tm)
      (fr (at_ r (c ++ (a ++ b ++ a ++ (b ++ a ++ b)))) w.tm) → False) : False := by
  have s2 := (rel_q h1 r).2
  have m2 := comm_q h2 r
  have ia := inv_qs (vals r a)
  have ib := inv_qs (vals r b)
  refine comm_chain r _ c ?_ w n
  rw [vals_app, vals_app, vals_app, vals_app, vals_app, qs_app, qs_app, qs_app, qs_app, qs_app]
  rw [vals_app, vals_app, vals_app, vals_app, qs_app, qs_app, qs_app, qs_app] at s2
  generalize qs (vals r a) = x at *
  generalize qs (vals r b) = y at *
  generalize qs (vals r c) = z at *
  rw [← s2]
  -- `x D = D y` and `y D = D x` for `D = x y x`
  have e1 : x * (x * y * x) = x * y * x * y := by
    have a : x * (y * x * y) = x * y * x * y := by
      rw [Qn.mul_assoc y x y, ← Qn.mul_assoc x y, ← Qn.mul_assoc (x * y) x y]
    rw [← s2] at a; exact a
  have e2 : y * (x * y * x) = x * y * x * x := by
    have a : y * (x * y * x) = y * x * y * x := by
      rw [Qn.mul_assoc x y x, ← Qn.mul_assoc y x, ← Qn.mul_assoc (y * x) y x]
    rw [← s2] at a; exact a
  have tw : x * (x * y * x * (x * y * x)) = x * y * x * (x * y * x) * x := by
    rw [← Qn.mul_assoc, e1, Qn.mul_assoc (x * y * x) y, e2, ← Qn.mul_assoc]
  rcases Qn.trans' m2 tw with h | h
  · -- `x` an integer: `x = y`, and `z` commutes with `x`
    have cx : x * y = y * x := by rw [h]; exact Qn.k_comm _ _
    have xy : x = y := by
      have s3 := s2
      rw [cx, Qn.mul_assoc y x y, Qn.mul_assoc y x x, cx] at s3
      have s4 := lcancel ib s3
      rw [← cx] at s4
      exact lcancel ia s4
    rw [← xy]
    have one : ∀ w : Qn Int, w * z = z * w → w * x * z = z * (w * x) := fun w hw => by
      rw [Qn.mul_assoc, m2, ← Qn.mul_assoc, hw, Qn.mul_assoc]
    rw [← Qn.mul_assoc, ← Qn.mul_assoc]
    exact one _ (one _ (one _ (one _ (one _ m2))))
  · exact h.symm

/-! ## The relations of A3, B3 and H3 do not give the tie of `artin_limit`: maps of the plane over the residues mod 5 -/

set_option genInjectivity false in
/-- a point of the plane over the residues mod 5 -/
structure P5 : Type where
  x : Z5
  y : Z5
/-- `s` times a residue -/
def rep : Nat → Z5 → Z5
  | 0, _ => .d0
  | s + 1, y => y.add (rep s y)
theorem rep0 : ∀ s : Nat, rep s .d0 = .d0
  | 0 => rfl
  | s + 1 => by show Z5.add .d0 (rep s .d0) = _; rw [rep0 s]; rfl
/-- `(x, y) ↦ (x + y, y)` -/
def wa (v : P5) : P5 := ⟨v.x.add v.y, v.y⟩
/-- `(x, y) ↦ (x, y + 4 x)` -/
def wb (v : P5) : P5 := ⟨v.x, v.y.add (rep 4 v.x)⟩
/-- `(x, y) ↦ (x + s y + 1, y)` -/
def wc (s : Nat) (v : P5) : P5 := ⟨(v.x.add (rep s v.y)).add .d1, v.y⟩
/-- `(a b)^3` -/
def wz (v : P5) : P5 := wa (wb (wa (wb (wa (wb v)))))

/-- the maps are one to one: the fifth power of each is the identity -/
theorem wa5 : ∀ v : P5, wa (wa (wa (wa (wa v)))) = v
  | ⟨x, y⟩ => by cases x <;> cases y <;> rfl
theorem wb5 : ∀ v : P5, wb (wb (wb (wb (wb v)))) = v
  | ⟨x, y⟩ => by cases x <;> cases y <;> rfl
theorem wc5 (s : Nat) : ∀ v : P5, wc s (wc s (wc s (wc s (wc s v)))) = v
  | ⟨x, y⟩ => by
      show P5.mk ((((((((((x.add (rep s y)).add .d1).add (rep s y)).add .d1).add (rep s y)).add .d1).add (rep s y)).add
        .d1).add (rep s y)).add .d1) y = _
      generalize rep s y = z
      cases x <;> cases z <;> rfl
/-- `a b a = b a b` -/
theorem wab : ∀ v : P5, wa (wb (wa v)) = wb (wa (wb v))
  | ⟨x, y⟩ => by cases x <;> cases y <;> rfl
/-- `a c = c a` -/
theorem wac (s : Nat) : ∀ v : P5, wa (wc s v) = wc s (wa v)
  | ⟨x, y⟩ => by
      show P5.mk (((x.add (rep s y)).add .d1).add y) y = P5.mk (((x.add y).add (rep s y)).add .d1) y
      generalize rep s y = z
      cases x <;> cases y <;> cases z <;> rfl
/-- the bond 3 at `s = 1`: with `wab` and `wac` the relations of A3 -/
theorem wbc3 : ∀ v : P5, wb (wc 1 (wb v)) = wc 1 (wb (wc 1 v))
  | ⟨x, y⟩ => by cases x <;> cases y <;> rfl
/-- the bond 4 at `s = 2`: the relations of B3 -/
theorem wbc4 : ∀ v : P5, wb (wc 2 (wb (wc 2 v))) = wc 2 (wb (wc 2 (wb v)))
  | ⟨x, y⟩ => by cases x <;> cases y <;> rfl
/-- the bond 5 at `s = 4`: the relations of H3 -/
theorem wbc5 : ∀ v : P5, wb (wc 4 (wb (wc 4 (wb v)))) = wc 4 (wb (wc 4 (wb (wc 4 v))))
  | ⟨x, y⟩ => by cases x <;> cases y <;> rfl
/-- at every `s`, `c` and `(a b)^3` do not commute at the point `(0, 0)` -/
theorem w_apart (s : Nat) (h : wz (wc s ⟨.d0, .d0⟩) = wc s (wz ⟨.d0, .d0⟩)) : False := by
  have e : wc s ⟨.d0, .d0⟩ = ⟨.d1, .d0⟩ := by
    show P5.mk ((Z5.add .d0 (rep s .d0)).add .d1) .d0 = _
    rw [rep0]; rfl
  rw [show wz ⟨.d0, .d0⟩ = ⟨.d0, .d0⟩ from rfl, e] at h
  exact Z5.noConfusion (congrArg P5.x h)

namespace Qn
#print axioms add_neg0
#print axioms pl_of_comm
#print axioms comm_of_pl
#print axioms swap3
#print axioms prop1
#print axioms prop2
#print axioms trans'
#print axioms sq
#print axioms norm0
#print axioms mul0
#print axioms root
end Qn
#print axioms chain_of_tie
#print axioms tm_ev
#print axioms quat_no_chain
#print axioms quat_chain
#print axioms nn
#print axioms clo_fr
#print axioms tm_fr
#print axioms q_fr
#print axioms len_fr
#print axioms vals_app
#print axioms qs_app
#print axioms sl_app
#print axioms od_app
#print axioms od_comm
#print axioms inv_one
#print axioms inv_qs
#print axioms inv_tq
#print axioms pn_add
#print axioms pn_len
#print axioms pn_sl
#print axioms odd_apart
#print axioms rel_q
#print axioms str_chain
#print axioms comm_chain
#print axioms comm_q
#print axioms dbl
#print axioms coxeter_limit
#print axioms commute_limit
#print axioms artin_limit
#print axioms rep0
#print axioms wa5
#print axioms wb5
#print axioms wc5
#print axioms wab
#print axioms wac
#print axioms wbc3
#print axioms wbc4
#print axioms wbc5
#print axioms w_apart

end Tristar3.Meta.Rank
