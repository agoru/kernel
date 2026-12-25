module

public import MetaJoin

/-! # Metatheorems: the pull behind, in a twisted model

**A metatheorem**, walled off from the kernel as `MetaLines` says. A pull cancels a word written at some of the three
places of an act. The pull behind (`pullB`, right cancellation) cancels at the first place, the middle cancellation
(`PullMid`, a derived rule of the eleven lines, `Spine.Six.midpull`) at the second, and the pull in front (`pullF`,
left cancellation) at the third. The palindrome half cancels at the first and third (`JoinAt` at `x = y` a letter).

**The middle cancellation and the pull in front do not give the pull behind** (`TW`, a twisted model over the residues
mod 5 and mod 3). An element is a pair `(f, h)` of such residues; the act reads `f [a b c] = h a + f b + f c` and
`h [a b c] = h a + h b + f c`, and the tie is equality of `f`. The letters are `F = ((1,0), (1,0))`,
`B = ((1,1), (1,2))`, `T = ((1,2), (1,1))`. On every word the residues mod 5 of `f` and of `h` are its length mod 5;
no statement here reads them.
- It holds carry, the pull in front, the six exchanges, meet and nest, each as the line of that name (`tw_carry`,
  `tw_pullF`, `tw_eBTF` to `tw_eFBT`, `tw_meet`, `tw_nest`), and the middle cancellation (`tw_mid`).
- The pull behind fails at the written words `[F F F]` and `[F B B]`, which have one `h` and two `f`
  (`tw_not_pullB`).
- The palindrome half fails at the letter `F`, since `[F a F]` and `[B a B]` are tied at every `a` while `F` and `B`
  are apart (`tw_not_pc`).
- The tie `[T T [T T [T T T]]] ~ [T F [F F [F F F]]]` of the chain `ThmEN1.t0009` fails there (`tw_not_t0009`): no
  derivation from the other ten lines and the middle cancellation concludes it, so the pull behind carries that
  chain.
- The three letters are apart (`tw_FB`, `tw_FT`, `tw_BT`).

No collapse rule gives any of them: `Mod (1,1,1)` (`m18`) holds the eleven lines, the join and so the palindrome half,
every chain and with it the tie of `ThmEN1.t0009`, with its letters pairwise apart (`mod_lines`, `mod_join`,
`letters_apart`).

The cancellation of a doubled word at the first two places, `[u u c] ~ [v v c]` giving `u ~ v`, and at the last two,
`[a u u] ~ [a v v]` giving `u ~ v`, are not stated here: each has a form among the rules. Over the eleven lines the
chain `ThmEN1.t0013`, read with `Base6.glue_of`, `Base6.c3_of` and `Base6.n23`, gives `[[T T T] [T T T] w] ~
[[F F F] [F F F] w]`, so the first gives `[T T T] ~ [F F F]`, and the collapse rule `Collapse.Six.col3_TTT_FFF` ties
`T` and `F`; the second does the same from `ThmEN1.t0011`. So each fails in every model of the eleven lines with `T`
and `F` apart.
-/

@[expose] public section

namespace Tristar3.Meta

/-- the middle cancellation: `[a u c] ~ [a v c]` gives `u ~ v`, at every `a`, `u`, `v` and `c` -/
def PullMid {Word : Type} (tri : Word → Word → Word → Word) (K : Word → Word → Prop) : Prop :=
  ∀ a u v c : Word, K (tri a u c) (tri a v c) → K u v

/-! ## The twisted model `TW` -/

set_option genInjectivity false in
/-- the residues mod 5 -/
inductive Z5 : Type where
  | d0 : Z5
  | d1 : Z5
  | d2 : Z5
  | d3 : Z5
  | d4 : Z5

/-- the sum of two residues mod 5 -/
def Z5.add : Z5 → Z5 → Z5
  | .d0, .d0 => .d0
  | .d0, .d1 => .d1
  | .d0, .d2 => .d2
  | .d0, .d3 => .d3
  | .d0, .d4 => .d4
  | .d1, .d0 => .d1
  | .d1, .d1 => .d2
  | .d1, .d2 => .d3
  | .d1, .d3 => .d4
  | .d1, .d4 => .d0
  | .d2, .d0 => .d2
  | .d2, .d1 => .d3
  | .d2, .d2 => .d4
  | .d2, .d3 => .d0
  | .d2, .d4 => .d1
  | .d3, .d0 => .d3
  | .d3, .d1 => .d4
  | .d3, .d2 => .d0
  | .d3, .d3 => .d1
  | .d3, .d4 => .d2
  | .d4, .d0 => .d4
  | .d4, .d1 => .d0
  | .d4, .d2 => .d1
  | .d4, .d3 => .d2
  | .d4, .d4 => .d3

theorem Z5.add_assoc : ∀ x y z : Z5, (x.add y).add z = x.add (y.add z) := by
  intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem Z5.add_comm : ∀ x y : Z5, x.add y = y.add x := by
  intro x y; cases x <;> cases y <;> rfl

theorem Z5.add_rcancel : ∀ x y z : Z5, x.add z = y.add z → x = y := by
  intro x y z h; cases x <;> cases y <;> cases z <;> first | rfl | cases h

set_option genInjectivity false in
/-- a residue mod 5 and a residue mod 3 -/
structure ZT : Type where
  a : Z5
  b : Z3

theorem ZT.ext' {p q : ZT} (h1 : p.a = q.a) (h2 : p.b = q.b) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

/-- the sum, place by place -/
def ZT.add (p q : ZT) : ZT := ⟨p.a.add q.a, p.b.add q.b⟩

theorem ZT.add_assoc (x y z : ZT) : (x.add y).add z = x.add (y.add z) :=
  ZT.ext' (Z5.add_assoc _ _ _) (Z3.add_assoc _ _ _)

theorem ZT.add_comm (x y : ZT) : x.add y = y.add x :=
  ZT.ext' (Z5.add_comm _ _) (Z3.add_comm _ _)

theorem ZT.add_rcancel {x y z : ZT} (h : x.add z = y.add z) : x = y :=
  ZT.ext' (Z5.add_rcancel _ _ _ (congrArg ZT.a h)) (Z3.add_rcancel _ _ _ (congrArg ZT.b h))

theorem ZT.add_lcancel {x y z : ZT} (h : x.add y = x.add z) : y = z := by
  rw [ZT.add_comm x y, ZT.add_comm x z] at h
  exact ZT.add_rcancel h

set_option genInjectivity false in
/-- an element of the twisted model: the pair `(f, h)` -/
structure TW : Type where
  f : ZT
  h : ZT

/-- the act of the twisted model -/
def ttri (a b c : TW) : TW := ⟨(a.h.add b.f).add c.f, (a.h.add b.h).add c.f⟩

/-- the tie of the twisted model: equality of `f` -/
def tK (s t : TW) : Prop := s.f = t.f

/-- the letter `F` -/
def tF : TW := ⟨⟨.d1, .c0⟩, ⟨.d1, .c0⟩⟩
/-- the letter `B` -/
def tB : TW := ⟨⟨.d1, .c1⟩, ⟨.d1, .c2⟩⟩
/-- the letter `T` -/
def tT : TW := ⟨⟨.d1, .c2⟩, ⟨.d1, .c1⟩⟩

/-- carry holds in `TW` -/
theorem tw_carry : ∀ u v a c : TW, tK u v → tK (ttri a u c) (ttri a v c) := by
  intro u v a c h
  show (a.h.add u.f).add c.f = (a.h.add v.f).add c.f
  rw [show u.f = v.f from h]

/-- the pull in front holds in `TW` -/
theorem tw_pullF : ∀ a b u v : TW, tK (ttri a b u) (ttri a b v) → tK u v := by
  intro a b u v h
  exact ZT.add_lcancel (show (a.h.add b.f).add u.f = (a.h.add b.f).add v.f from h)

/-- the exchange `eBTF` holds in `TW` -/
theorem tw_eBTF : tK (ttri tB tT (ttri tT tT tT)) (ttri tT tT (ttri tT tF tT)) := rfl
/-- the exchange `eFTB` holds in `TW` -/
theorem tw_eFTB : tK (ttri tF tT (ttri tT tT tT)) (ttri tT tT (ttri tT tB tT)) := rfl
/-- the exchange `eTFB` holds in `TW` -/
theorem tw_eTFB : tK (ttri tT tF (ttri tF tF tF)) (ttri tF tF (ttri tF tB tF)) := rfl
/-- the exchange `eBFT` holds in `TW` -/
theorem tw_eBFT : tK (ttri tB tF (ttri tF tF tF)) (ttri tF tF (ttri tF tT tF)) := rfl
/-- the exchange `eTBF` holds in `TW` -/
theorem tw_eTBF : tK (ttri tT tB (ttri tB tB tB)) (ttri tB tB (ttri tB tF tB)) := rfl
/-- the exchange `eFBT` holds in `TW` -/
theorem tw_eFBT : tK (ttri tF tB (ttri tB tB tB)) (ttri tB tB (ttri tB tT tB)) := rfl

/-- meet holds in `TW` -/
theorem tw_meet : ∀ a b c : TW, tK a c → tK b c → tK a b :=
  fun _ _ _ h1 h2 => Eq.trans h1 (Eq.symm h2)

/-- nest holds in `TW` -/
theorem tw_nest : ∀ a b l d e : TW, tK (ttri (ttri a b l) d e) (ttri a (ttri b l d) e) := by
  intro a b l d e
  show (((a.h.add b.h).add l.f).add d.f).add e.f = (a.h.add ((b.h.add l.f).add d.f)).add e.f
  rw [← ZT.add_assoc a.h (b.h.add l.f) d.f, ← ZT.add_assoc a.h b.h l.f]

/-- the middle cancellation holds in `TW` -/
theorem tw_mid : PullMid ttri tK := by
  intro a u v c h
  exact ZT.add_lcancel (ZT.add_rcancel (show (a.h.add u.f).add c.f = (a.h.add v.f).add c.f from h))

/-- the pull behind fails in `TW` at the written words `[F F F]` and `[F B B]` -/
theorem tw_not_pullB (h : ∀ a b u v : TW, tK (ttri u a b) (ttri v a b) → tK u v) : False := by
  have e : Z3.c0 = Z3.c2 := congrArg ZT.b (h tF tF (ttri tF tF tF) (ttri tF tB tB) rfl)
  cases e

/-- the palindrome half fails in `TW` at the letter `F`: `[F a F] ~ [B a B]` at every `a`, and `F`, `B` apart -/
theorem tw_not_pc (h : JoinAt ttri tK tF tF) : False := by
  have e : Z3.c0 = Z3.c1 := congrArg ZT.b (h tF tB rfl rfl)
  cases e

/-- the tie `[T T [T T [T T T]]] ~ [T F [F F [F F F]]]` of the chain `ThmEN1.t0009` fails in `TW` -/
theorem tw_not_t0009 (h : tK (ttri tT tT (ttri tT tT (ttri tT tT tT))) (ttri tT tF (ttri tF tF (ttri tF tF tF)))) :
    False := by
  have e : Z3.c2 = Z3.c1 := congrArg ZT.b h
  cases e

/-- `F` and `B` are apart in `TW` -/
theorem tw_FB (h : tK tF tB) : False := by
  have e : Z3.c0 = Z3.c1 := congrArg ZT.b h
  cases e

/-- `F` and `T` are apart in `TW` -/
theorem tw_FT (h : tK tF tT) : False := by
  have e : Z3.c0 = Z3.c2 := congrArg ZT.b h
  cases e

/-- `B` and `T` are apart in `TW` -/
theorem tw_BT (h : tK tB tT) : False := by
  have e : Z3.c1 = Z3.c2 := congrArg ZT.b h
  cases e

#print axioms Z5.add_assoc
#print axioms Z5.add_comm
#print axioms Z5.add_rcancel
#print axioms ZT.ext'
#print axioms ZT.add_assoc
#print axioms ZT.add_comm
#print axioms ZT.add_rcancel
#print axioms ZT.add_lcancel
#print axioms tw_carry
#print axioms tw_pullF
#print axioms tw_eBTF
#print axioms tw_eFTB
#print axioms tw_eTFB
#print axioms tw_eBFT
#print axioms tw_eTBF
#print axioms tw_eFBT
#print axioms tw_meet
#print axioms tw_nest
#print axioms tw_mid
#print axioms tw_not_pullB
#print axioms tw_not_pc
#print axioms tw_not_t0009
#print axioms tw_FB
#print axioms tw_FT
#print axioms tw_BT

end Tristar3.Meta
