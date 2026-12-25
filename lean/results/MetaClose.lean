module

prelude
public import Base6
public import SpineSix

/-! The closing of the fifth powers and mirror cancellation, as terms over the lines. A word `m`, its image `s` at the
frame of the fifth powers and its reading backwards `b` close when `[s b w]` is tied to a lap power `[P Q w]` in front
of every word `w`. Each closing, and each tie of two lap powers, enters a lemma below as that tie in front of one
word, which `Spine.Six.tail2` carries to every word. Two closing words then cancel through the middle place
(`close_fwd`) and are pulled back behind (`close_bwd`): in every relation holding the five core lines, at two closing
words whose lap powers are tied, the images are tied exactly when the words read backwards are. The closing is carried
by the act (`lam_act`), given that the lap powers pass the images (`pass_act`, `pass_comp`), so at each written word
it is a term built along the word (`MetaInst.lean`). Mirror cancellation at a written pair, read through the reversal,
is `close_fwd` there: the images of the two words read backwards, tied, give the two words tied (`MetaInst.mc_*`). It
is mirror cancellation itself (the images tied give the words tied) only where a theorem of the lines ties the images:
read at the act read backwards (`MetaMirror`), one application made for that theorem, it gives that premise. No
statement here quantifies over acts, frames or relations. With the sixth power glued (`g6`) the closing reaches the
letters (`MetaInst.fifth_yx`), and two tied letters tie the third (`collapse_third`). Each a term over the lines it
names, with no axiom. -/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace MetaClose

section Core
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest

/-- the rules of `Base6`, over the five core lines in one order -/
theorem rf (u : Word) : K u u := Base6.refl meet nest pullF u
theorem sy {a b : Word} (h : K a b) : K b a := Base6.symm meet nest pullF h
theorem tr {a b c : Word} (h1 : K a b) (h2 : K b c) : K a c := Base6.trans meet nest pullF h1 h2
theorem gl (a b c d e : Word) : K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  Base6.glue_of carry pullF pullB meet nest a b c d e
theorem n3 (a b c d e : Word) : K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  Base6.n23 carry pullF pullB meet nest a b c d e
theorem k1 {u v : Word} (b c : Word) (h : K u v) : K (tri u b c) (tri v b c) :=
  Base6.c1_of carry pullF pullB meet nest u v b c h
theorem k2 {u v : Word} (a c : Word) (h : K u v) : K (tri a u c) (tri a v c) := carry u v a c h
theorem k3 {u v : Word} (a b : Word) (h : K u v) : K (tri a b u) (tri a b v) :=
  Base6.c3_of carry pullF pullB meet nest u v a b h

/-- the pull through the middle place: `[a [a u c] a]` by the carry, nested to `[[a a u] c a]`, pulled behind along
`c a` and in front along `a a` (the middle pull of the prelude, `PreludePlaces.cancel_2`, written again here) -/
theorem mp (a c u v : Word) (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c a _ _ (Base6.trans meet nest pullF (nest a a u c a)
    (Base6.trans meet nest pullF (carry _ _ a a h) (Base6.symm meet nest pullF (nest a a v c a)))))

/-- the closing, forward: two images `su`, `sv` that close with the words read backwards `ub`, `vb` at tied lap
powers, and are tied, give the tie of `ub` and `vb`. Each of the three ties in front of one word is read at `ub`.
`[sv ub ub] ~ [su ub ub] ~ [P Q ub] ~ [Pv Qv ub] ~ [sv vb ub]`, then the pull through the middle place -/
theorem close_fwd {su sv ub vb P Q Pv Qv t1 t2 t3 : Word}
    (hu : K (tri su ub t1) (tri P Q t1)) (hv : K (tri sv vb t2) (tri Pv Qv t2))
    (hPQ : K (tri P Q t3) (tri Pv Qv t3)) (h : K su sv) : K ub vb :=
  mp carry pullF pullB meet nest sv ub ub vb
    (tr carry pullF pullB meet nest (k1 carry pullF pullB meet nest ub ub (sy carry pullF pullB meet nest h))
      (tr carry pullF pullB meet nest (Spine.Six.tail2 carry pullF pullB meet nest hu ub)
        (tr carry pullF pullB meet nest (Spine.Six.tail2 carry pullF pullB meet nest hPQ ub)
          (sy carry pullF pullB meet nest (Spine.Six.tail2 carry pullF pullB meet nest hv ub)))))

/-- the closing, backward: the words read backwards tied give the images tied. `[su ub ub] ~ [P Q ub] ~
[Pv Qv ub] ~ [sv vb ub] ~ [sv ub ub]`, then the pull behind along `ub ub`. Each of the three ties in front of one
word is read at `ub`. -/
theorem close_bwd {su sv ub vb P Q Pv Qv t1 t2 t3 : Word}
    (hu : K (tri su ub t1) (tri P Q t1)) (hv : K (tri sv vb t2) (tri Pv Qv t2))
    (hPQ : K (tri P Q t3) (tri Pv Qv t3)) (h : K ub vb) : K su sv :=
  pullB ub ub su sv
    (tr carry pullF pullB meet nest (Spine.Six.tail2 carry pullF pullB meet nest hu ub)
      (tr carry pullF pullB meet nest (Spine.Six.tail2 carry pullF pullB meet nest hPQ ub)
        (tr carry pullF pullB meet nest
          (sy carry pullF pullB meet nest (Spine.Six.tail2 carry pullF pullB meet nest hv ub))
          (carry vb ub sv ub (sy carry pullF pullB meet nest h)))))

/-- a lap power that passes three words passes the word they make: `[P Q [a b c]] ~ [[P Q a] b c] ~ [[a P Q] b c]
~ [a [P Q b] c] ~ [a [b P Q] c] ~ [a b [P Q c]] ~ [a b [c P Q]] ~ [[a b c] P Q]` -/
theorem pass_act {P Q a b c : Word} (ha : K (tri P Q a) (tri a P Q)) (hb : K (tri P Q b) (tri b P Q))
    (hc : K (tri P Q c) (tri c P Q)) : K (tri P Q (tri a b c)) (tri (tri a b c) P Q) :=
  tr carry pullF pullB meet nest (sy carry pullF pullB meet nest (gl carry pullF pullB meet nest P Q a b c))
  (tr carry pullF pullB meet nest (k1 carry pullF pullB meet nest b c ha)
  (tr carry pullF pullB meet nest (gl carry pullF pullB meet nest a P Q b c)
  (tr carry pullF pullB meet nest (sy carry pullF pullB meet nest (n3 carry pullF pullB meet nest a P Q b c))
  (tr carry pullF pullB meet nest (k2 carry pullF pullB meet nest a c hb)
  (tr carry pullF pullB meet nest (n3 carry pullF pullB meet nest a b P Q c)
  (tr carry pullF pullB meet nest (k3 carry pullF pullB meet nest a b hc)
    (sy carry pullF pullB meet nest (gl carry pullF pullB meet nest a b c P Q))))))))

/-- two lap powers that pass a word pass it one after the other: `[[P1 Q1 P2] Q2 a] ~ [P1 Q1 [P2 Q2 a]] ~
[P1 Q1 [a P2 Q2]] ~ [[P1 Q1 a] P2 Q2] ~ [[a P1 Q1] P2 Q2] ~ [a P1 [Q1 P2 Q2]] ~ [a [P1 Q1 P2] Q2]` -/
theorem pass_comp {P1 Q1 P2 Q2 a : Word} (h1 : K (tri P1 Q1 a) (tri a P1 Q1)) (h2 : K (tri P2 Q2 a) (tri a P2 Q2)) :
    K (tri (tri P1 Q1 P2) Q2 a) (tri a (tri P1 Q1 P2) Q2) :=
  tr carry pullF pullB meet nest (gl carry pullF pullB meet nest P1 Q1 P2 Q2 a)
  (tr carry pullF pullB meet nest (k3 carry pullF pullB meet nest P1 Q1 h2)
  (tr carry pullF pullB meet nest (sy carry pullF pullB meet nest (gl carry pullF pullB meet nest P1 Q1 a P2 Q2))
  (tr carry pullF pullB meet nest (k1 carry pullF pullB meet nest P2 Q2 h1)
  (tr carry pullF pullB meet nest (gl carry pullF pullB meet nest a P1 Q1 P2 Q2)
    (sy carry pullF pullB meet nest (n3 carry pullF pullB meet nest a P1 Q1 P2 Q2))))))

/-- the closing carried by the act: three words `p`, `q`, `r` that close, with images `sp`, `sq`, `sr` and readings
backwards `bp`, `bq`, `br`, give the closing of `[p q r]`, whose image is `[sp sq sr]` and whose reading backwards is
`[br bq bp]`, at the lap power `[[Pr Qr [Pq Qq Pp]] Qp]`, given that the lap power of `r` passes `sq` and `sp` and
that of `q` passes `sp`, each closing a tie in front of one word. Glue, close `r`, pass its lap power in front, close
`q`, pass, close `p`, glue the lap powers -/
theorem lam_act {sp sq sr bp bq br Pp Qp Pq Qq Pr Qr t1 t2 t3 : Word}
    (hp : K (tri sp bp t1) (tri Pp Qp t1)) (hq : K (tri sq bq t2) (tri Pq Qq t2))
    (hr : K (tri sr br t3) (tri Pr Qr t3))
    (prq : K (tri Pr Qr sq) (tri sq Pr Qr)) (prp : K (tri Pr Qr sp) (tri sp Pr Qr))
    (pqp : K (tri Pq Qq sp) (tri sp Pq Qq)) (w : Word) :
    K (tri (tri sp sq sr) (tri br bq bp) w) (tri (tri Pr Qr (tri Pq Qq Pp)) Qp w) :=
  tr carry pullF pullB meet nest (gl carry pullF pullB meet nest sp sq sr (tri br bq bp) w)
  (tr carry pullF pullB meet nest (k3 carry pullF pullB meet nest sp sq (n3 carry pullF pullB meet nest sr br bq bp w))
  (tr carry pullF pullB meet nest
    (k3 carry pullF pullB meet nest sp sq (Spine.Six.tail2 carry pullF pullB meet nest hr (tri bq bp w)))
  (tr carry pullF pullB meet nest
    (sy carry pullF pullB meet nest (n3 carry pullF pullB meet nest sp sq Pr Qr (tri bq bp w)))
  (tr carry pullF pullB meet nest (k2 carry pullF pullB meet nest sp (tri bq bp w) (sy carry pullF pullB meet nest prq))
  (tr carry pullF pullB meet nest (n3 carry pullF pullB meet nest sp Pr Qr sq (tri bq bp w))
  (tr carry pullF pullB meet nest
    (sy carry pullF pullB meet nest (gl carry pullF pullB meet nest sp Pr Qr sq (tri bq bp w)))
  (tr carry pullF pullB meet nest (k1 carry pullF pullB meet nest sq (tri bq bp w) (sy carry pullF pullB meet nest prp))
  (tr carry pullF pullB meet nest (gl carry pullF pullB meet nest Pr Qr sp sq (tri bq bp w))
  (tr carry pullF pullB meet nest (k3 carry pullF pullB meet nest Pr Qr
    (tr carry pullF pullB meet nest (sy carry pullF pullB meet nest (n3 carry pullF pullB meet nest sp sq bq bp w))
    (tr carry pullF pullB meet nest
      (k2 carry pullF pullB meet nest sp w (Spine.Six.tail2 carry pullF pullB meet nest hq bp))
    (tr carry pullF pullB meet nest (n3 carry pullF pullB meet nest sp Pq Qq bp w)
    (tr carry pullF pullB meet nest (sy carry pullF pullB meet nest (gl carry pullF pullB meet nest sp Pq Qq bp w))
    (tr carry pullF pullB meet nest (k1 carry pullF pullB meet nest bp w (sy carry pullF pullB meet nest pqp))
    (tr carry pullF pullB meet nest (gl carry pullF pullB meet nest Pq Qq sp bp w)
    (tr carry pullF pullB meet nest
      (k3 carry pullF pullB meet nest Pq Qq (Spine.Six.tail2 carry pullF pullB meet nest hp w))
      (sy carry pullF pullB meet nest (gl carry pullF pullB meet nest Pq Qq Pp Qp w))))))))))
  (sy carry pullF pullB meet nest (gl carry pullF pullB meet nest Pr Qr (tri Pq Qq Pp) Qp w)))))))))))

end Core

section Rule
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}

/-- the sixth power, glued: `[[a a [a a a]] a w] ~ [a a [a a [a a w]]]` -/
theorem g6 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri (tri a a (tri a a a)) a w) (tri a a (tri a a (tri a a w))) :=
  tr carry pullF pullB meet nest (gl carry pullF pullB meet nest a a (tri a a a) a w)
    (k3 carry pullF pullB meet nest a a (gl carry pullF pullB meet nest a a a a w))

/-- two tied letters tie the third: `[B T [T T T]] ~ [T T [T F T]] ~ [T T [T T T]]` by the clause and the tie, then
the pull behind -/
theorem collapse_third (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (h : K F T) : K B T :=
  pullB T (tri T T T) B T
    (tr carry pullF pullB meet nest ((Base6.exch_of carry pullF pullB meet nest eBTF) T)
      (k3 carry pullF pullB meet nest T T (k2 carry pullF pullB meet nest T T h)))

end Rule

end MetaClose
end Tristar3

#print axioms Tristar3.MetaClose.rf
#print axioms Tristar3.MetaClose.sy
#print axioms Tristar3.MetaClose.tr
#print axioms Tristar3.MetaClose.gl
#print axioms Tristar3.MetaClose.n3
#print axioms Tristar3.MetaClose.k1
#print axioms Tristar3.MetaClose.k2
#print axioms Tristar3.MetaClose.k3
#print axioms Tristar3.MetaClose.mp
#print axioms Tristar3.MetaClose.close_fwd
#print axioms Tristar3.MetaClose.close_bwd
#print axioms Tristar3.MetaClose.pass_act
#print axioms Tristar3.MetaClose.pass_comp
#print axioms Tristar3.MetaClose.lam_act
#print axioms Tristar3.MetaClose.g6
#print axioms Tristar3.MetaClose.collapse_third
