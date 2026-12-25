module

prelude
public import Base6
public import ENative
public import SpineCentre

/-! The tetrahedral assembly over the lines of the prelude (written by `src/tetra/gen_tetra.py`). Six words `a`, ..., `f`
stand on the TriStars `a b e`, `a d f`, `c d e`, `c b f`; the far pairs `(a, c)`, `(b, d)`, `(e, f)` share none.
The clause of a TriStar at its load `l`, with `m` another load and `n` the third, is the premise `g_mln`,
`[m l [l l l]] ~ [l l [l n l]]`, a closed tie at its pivot as the prelude writes its exchanges; `Base6.exch_of`
reads it in front of every word. Each theorem of `Five` takes the clauses it uses, and the congruences of far pairs it
uses, as binders: a derived rule. The far clauses (`bond_*`, from `bond4_*`) and the sixth powers (`sq_*`,
`sqfar_*`) over the five lines that name no letter; each clause from one TriStar's clause and the far pairs
(`glue_*_of_*`). At the letters, `a = c = x`, `b = d = y`, `e = f = z` (Lean's `T`, `F`, `B`), and at their cubes, each far pair is one
word, so the far clauses and the sixth powers at far pairs are reflexivity there (`Base6.refl`) and are not
written; the sixth powers at two loads of a TriStar, with its clauses given by the exchanges of the prelude or
`ThmEN`'s cube clauses (`sq_*_letters`, `sq_*_cubes`), are chains over the eleven lines,
the same three congruences at each of the four TriStars. Each is derived from the assembly once; a member that one before it in
this file carries is read from it, and no earlier file is read for it.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Tristar3
namespace Tetra

/-- the middle place cancels: the carry, the nest and the two pulls -/
theorem cancel_2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (p r u v : Word)
    (h : K (tri p u r) (tri p v r)) : K u v :=
  pullF p p u v (pullB r p _ _ (Base6.trans meet nest pullF (nest p p u r p)
    (Base6.trans meet nest pullF (carry _ _ p p h) (Base6.symm meet nest pullF (nest p p v r p)))))

section Five
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest
variable {a b c d e f : Word}

/-- compatibility at the three places: the carries at the first, the middle and the third place -/
theorem cong3 {u u' t t' v v' : Word} (h1 : K u u') (h2 : K t t') (h3 : K v v') :
    K (tri u t v) (tri u' t' v') :=
  (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ t v h1) (Base6.trans meet nest pullF (carry _ _ u' v h2) (Base6.c3_of carry pullF pullB meet nest _ _ u' t' h3)))

/-- `bbbb c aaa w ~ bbbb aaa c w` in front of every word: 9 clause steps -/
theorem bond4_caaa_b
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri b b (tri b b (tri c a (tri a a w)))) (tri b b (tri b b (tri a a (tri a c w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri c a (tri a a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri c a (tri a a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c a (tri a a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fbc) (tri a a (tri a w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri b b (tri b a (tri a a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b (tri b a (tri a a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri a a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_bae) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri b b (tri a a (tri a e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b (tri a a (tri a e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a (tri a e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri e w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ f b ((Base6.exch_of carry pullF pullB meet nest g_bae) (tri e w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri b a (tri a a (tri e e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b a (tri a a (tri e e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri e e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e w b) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.refl meet nest pullF (tri e w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b f ((Base6.exch_of carry pullF pullB meet nest g_bae) (tri e e w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri a a (tri a e (tri e e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a (tri a e (tri e e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri e e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_fad) (tri e e (tri e w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri a a (tri d e (tri e e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri d e (tri e e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d e (tri e e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_dec) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri a a (tri e e (tri e c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri e e (tri e c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e (tri e c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri c w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bae) (tri e e (tri c w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri a a (tri a e (tri e c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a (tri a e (tri e c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri e c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri c w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bae) (tri e c w)))) (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b a (tri a a (tri e c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri a a (tri e c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri e c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e c w b) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.refl meet nest pullF (tri c w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bae) (tri c w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri a a (tri a c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri a a (tri a c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a (tri a c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a c w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri c w b))))))))))))))))))))))

/-- the far clause `c aaa w ~ aaa c w` in front of every word: `bond4_caaa_b`, `b b` pulled off in front twice -/
theorem bond_caaa_b
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  (pullF b b _ _ (pullF b b _ _ (bond4_caaa_b carry pullF pullB meet nest g_bae g_fad g_dec g_fbc w)))

/-- `dddd c aaa w ~ dddd aaa c w` in front of every word: 9 clause steps -/
theorem bond4_caaa_d
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri d d (tri d d (tri c a (tri a a w)))) (tri d d (tri d d (tri a a (tri a c w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri c a (tri a a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri c a (tri a a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c a (tri a a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_edc) (tri a a (tri a w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri d d (tri d a (tri a a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d (tri d a (tri a a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri a a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_daf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri d d (tri a a (tri a f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d (tri a a (tri a f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a (tri a f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri f w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ e d ((Base6.exch_of carry pullF pullB meet nest g_daf) (tri f w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri d a (tri a a (tri f f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d a (tri a a (tri f f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri f f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f w d) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.refl meet nest pullF (tri f w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d e ((Base6.exch_of carry pullF pullB meet nest g_daf) (tri f f w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri a a (tri a f (tri f f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a (tri a f (tri f f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri f f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_eab) (tri f f (tri f w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri a a (tri b f (tri f f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b f (tri f f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b f (tri f f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_bfc) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri a a (tri f f (tri f c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri f f (tri f c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f (tri f c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri c w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_daf) (tri f f (tri c w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri a a (tri a f (tri f c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a (tri a f (tri f c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri f c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri c w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_daf) (tri f c w)))) (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d a (tri a a (tri f c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri a a (tri f c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri f c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f c w d) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.refl meet nest pullF (tri c w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_daf) (tri c w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri a a (tri a c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri a a (tri a c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a (tri a c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a c w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri c w d))))))))))))))))))))))

/-- the far clause `c aaa w ~ aaa c w` in front of every word: `bond4_caaa_d`, `d d` pulled off in front twice -/
theorem bond_caaa_d
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  (pullF d d _ _ (pullF d d _ _ (bond4_caaa_d carry pullF pullB meet nest g_eab g_daf g_edc g_bfc w)))

/-- `eeee c aaa w ~ eeee aaa c w` in front of every word: 9 clause steps -/
theorem bond4_caaa_e
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri e e (tri e e (tri c a (tri a a w)))) (tri e e (tri e e (tri a a (tri a c w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri c a (tri a a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri c a (tri a a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c a (tri a a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dec) (tri a a (tri a w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri e e (tri e a (tri a a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e (tri e a (tri a a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri a a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_eab) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri e e (tri a a (tri a b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e (tri a a (tri a b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a (tri a b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri b w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ d e ((Base6.exch_of carry pullF pullB meet nest g_eab) (tri b w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri e a (tri a a (tri b b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e a (tri a a (tri b b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b w e) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.refl meet nest pullF (tri b w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e d ((Base6.exch_of carry pullF pullB meet nest g_eab) (tri b b w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri a a (tri a b (tri b b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a (tri a b (tri b b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri b b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_daf) (tri b b (tri b w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri a a (tri f b (tri b b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri f b (tri b b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f b (tri b b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_fbc) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri a a (tri b b (tri b c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b b (tri b c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b (tri b c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri c w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eab) (tri b b (tri c w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri a a (tri a b (tri b c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a (tri a b (tri b c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri b c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri c w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eab) (tri b c w)))) (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e a (tri a a (tri b c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri a a (tri b c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b c w e) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.refl meet nest pullF (tri c w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eab) (tri c w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri a a (tri a c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri a a (tri a c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a (tri a c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a c w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri c w e))))))))))))))))))))))

/-- the far clause `c aaa w ~ aaa c w` in front of every word: `bond4_caaa_e`, `e e` pulled off in front twice -/
theorem bond_caaa_e
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  (pullF e e _ _ (pullF e e _ _ (bond4_caaa_e carry pullF pullB meet nest g_eab g_daf g_dec g_fbc w)))

/-- `ffff c aaa w ~ ffff aaa c w` in front of every word: 9 clause steps -/
theorem bond4_caaa_f
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri f f (tri f f (tri c a (tri a a w)))) (tri f f (tri f f (tri a a (tri a c w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri c a (tri a a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri c a (tri a a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c a (tri a a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bfc) (tri a a (tri a w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri f f (tri f a (tri a a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f (tri f a (tri a a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri a a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_fad) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri f f (tri a a (tri a d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f (tri a a (tri a d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a (tri a d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri d w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ b f ((Base6.exch_of carry pullF pullB meet nest g_fad) (tri d w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri f a (tri a a (tri d d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f a (tri a a (tri d d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri d d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d w f) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.refl meet nest pullF (tri d w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f b ((Base6.exch_of carry pullF pullB meet nest g_fad) (tri d d w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri a a (tri a d (tri d d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a (tri a d (tri d d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri d d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_bae) (tri d d (tri d w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri a a (tri e d (tri d d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri e d (tri d d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e d (tri d d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_edc) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri a a (tri d d (tri d c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri d d (tri d c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d (tri d c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri c w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fad) (tri d d (tri c w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri a a (tri a d (tri d c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a (tri a d (tri d c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri d c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri c w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fad) (tri d c w)))) (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f a (tri a a (tri d c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri a a (tri d c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri d c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d c w f) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.refl meet nest pullF (tri c w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fad) (tri c w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri a a (tri a c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri a a (tri a c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a (tri a c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a c w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri c w f))))))))))))))))))))))

/-- the far clause `c aaa w ~ aaa c w` in front of every word: `bond4_caaa_f`, `f f` pulled off in front twice -/
theorem bond_caaa_f
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  (pullF f f _ _ (pullF f f _ _ (bond4_caaa_f carry pullF pullB meet nest g_bae g_fad g_edc g_bfc w)))

/-- `bbbb a ccc w ~ bbbb ccc a w` in front of every word: 9 clause steps -/
theorem bond4_accc_b
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri b b (tri b b (tri a c (tri c c w)))) (tri b b (tri b b (tri c c (tri c a w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri a c (tri c c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri a c (tri c c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a c (tri c c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eba) (tri c c (tri c w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri b b (tri b c (tri c c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b (tri b c (tri c c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri c c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_bcf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri b b (tri c c (tri c f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b (tri c c (tri c f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c (tri c f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri f w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ e b ((Base6.exch_of carry pullF pullB meet nest g_bcf) (tri f w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri b c (tri c c (tri f f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b c (tri c c (tri f f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri f f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f w b) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.refl meet nest pullF (tri f w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b e ((Base6.exch_of carry pullF pullB meet nest g_bcf) (tri f f w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri c c (tri c f (tri f f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c (tri c f (tri f f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri f f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_ecd) (tri f f (tri f w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri c c (tri d f (tri f f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri d f (tri f f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d f (tri f f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_dfa) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri c c (tri f f (tri f a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri f f (tri f a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f (tri f a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri a w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bcf) (tri f f (tri a w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri c c (tri c f (tri f a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c (tri c f (tri f a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri f a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri a w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bcf) (tri f a w)))) (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b c (tri c c (tri f a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri c c (tri f a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri f a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f a w b) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.refl meet nest pullF (tri a w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bcf) (tri a w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri c c (tri c a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri c c (tri c a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c (tri c a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c a w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri a w b))))))))))))))))))))))

/-- the far clause `a ccc w ~ ccc a w` in front of every word: `bond4_accc_b`, `b b` pulled off in front twice -/
theorem bond_accc_b
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  (pullF b b _ _ (pullF b b _ _ (bond4_accc_b carry pullF pullB meet nest g_eba g_dfa g_ecd g_bcf w)))

/-- `dddd a ccc w ~ dddd ccc a w` in front of every word: 9 clause steps -/
theorem bond4_accc_d
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri d d (tri d d (tri a c (tri c c w)))) (tri d d (tri d d (tri c c (tri c a w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri a c (tri c c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri a c (tri c c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a c (tri c c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fda) (tri c c (tri c w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri d d (tri d c (tri c c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d (tri d c (tri c c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri c c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_dce) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri d d (tri c c (tri c e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d (tri c c (tri c e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c (tri c e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri e w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ f d ((Base6.exch_of carry pullF pullB meet nest g_dce) (tri e w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri d c (tri c c (tri e e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d c (tri c c (tri e e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri e e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e w d) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.refl meet nest pullF (tri e w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d f ((Base6.exch_of carry pullF pullB meet nest g_dce) (tri e e w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri c c (tri c e (tri e e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c (tri c e (tri e e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri e e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_fcb) (tri e e (tri e w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri c c (tri b e (tri e e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri b e (tri e e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b e (tri e e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_bea) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri c c (tri e e (tri e a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri e e (tri e a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e (tri e a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri a w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dce) (tri e e (tri a w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri c c (tri c e (tri e a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c (tri c e (tri e a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri e a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri a w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dce) (tri e a w)))) (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d c (tri c c (tri e a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri c c (tri e a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri e a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e a w d) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.refl meet nest pullF (tri a w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dce) (tri a w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri c c (tri c a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri c c (tri c a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c (tri c a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c a w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri a w d))))))))))))))))))))))

/-- the far clause `a ccc w ~ ccc a w` in front of every word: `bond4_accc_d`, `d d` pulled off in front twice -/
theorem bond_accc_d
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  (pullF d d _ _ (pullF d d _ _ (bond4_accc_d carry pullF pullB meet nest g_bea g_fda g_dce g_fcb w)))

/-- `eeee a ccc w ~ eeee ccc a w` in front of every word: 9 clause steps -/
theorem bond4_accc_e
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri e e (tri e e (tri a c (tri c c w)))) (tri e e (tri e e (tri c c (tri c a w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri a c (tri c c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri a c (tri c c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a c (tri c c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bea) (tri c c (tri c w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri e e (tri e c (tri c c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e (tri e c (tri c c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri c c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_ecd) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri e e (tri c c (tri c d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e (tri c c (tri c d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c (tri c d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri d w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ b e ((Base6.exch_of carry pullF pullB meet nest g_ecd) (tri d w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri e c (tri c c (tri d d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e c (tri c c (tri d d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri d d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d w e) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.refl meet nest pullF (tri d w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e b ((Base6.exch_of carry pullF pullB meet nest g_ecd) (tri d d w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri c c (tri c d (tri d d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c (tri c d (tri d d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri d d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_bcf) (tri d d (tri d w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri c c (tri f d (tri d d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri f d (tri d d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f d (tri d d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_fda) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri c c (tri d d (tri d a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri d d (tri d a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d (tri d a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri a w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ecd) (tri d d (tri a w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri c c (tri c d (tri d a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c (tri c d (tri d a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri d a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri a w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ecd) (tri d a w)))) (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e c (tri c c (tri d a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri c c (tri d a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri d a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d a w e) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.refl meet nest pullF (tri a w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ecd) (tri a w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri c c (tri c a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri c c (tri c a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c (tri c a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c a w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri a w e))))))))))))))))))))))

/-- the far clause `a ccc w ~ ccc a w` in front of every word: `bond4_accc_e`, `e e` pulled off in front twice -/
theorem bond_accc_e
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  (pullF e e _ _ (pullF e e _ _ (bond4_accc_e carry pullF pullB meet nest g_bea g_fda g_ecd g_bcf w)))

/-- `ffff a ccc w ~ ffff ccc a w` in front of every word: 9 clause steps -/
theorem bond4_accc_f
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri f f (tri f f (tri a c (tri c c w)))) (tri f f (tri f f (tri c c (tri c a w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri a c (tri c c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri a c (tri c c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a c (tri c c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dfa) (tri c c (tri c w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri f f (tri f c (tri c c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f (tri f c (tri c c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri c c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_fcb) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri f f (tri c c (tri c b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f (tri c c (tri c b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c (tri c b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri b w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ d f ((Base6.exch_of carry pullF pullB meet nest g_fcb) (tri b w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri f c (tri c c (tri b b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f c (tri c c (tri b b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri b b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b w f) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.refl meet nest pullF (tri b w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f d ((Base6.exch_of carry pullF pullB meet nest g_fcb) (tri b b w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri c c (tri c b (tri b b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c (tri c b (tri b b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri b b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_dce) (tri b b (tri b w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri c c (tri e b (tri b b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri e b (tri b b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e b (tri b b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_eba) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri c c (tri b b (tri b a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri b b (tri b a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b (tri b a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri a w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fcb) (tri b b (tri a w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri c c (tri c b (tri b a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c (tri c b (tri b a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri b a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri a w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fcb) (tri b a w)))) (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f c (tri c c (tri b a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri c c (tri b a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri b a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b a w f) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.refl meet nest pullF (tri a w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fcb) (tri a w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri c c (tri c a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri c c (tri c a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c (tri c a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c a w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri a w f))))))))))))))))))))))

/-- the far clause `a ccc w ~ ccc a w` in front of every word: `bond4_accc_f`, `f f` pulled off in front twice -/
theorem bond_accc_f
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  (pullF f f _ _ (pullF f f _ _ (bond4_accc_f carry pullF pullB meet nest g_eba g_dfa g_dce g_fcb w)))

/-- `aaaa d bbb w ~ aaaa bbb d w` in front of every word: 9 clause steps -/
theorem bond4_dbbb_a
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri a a (tri a a (tri d b (tri b b w)))) (tri a a (tri a a (tri b b (tri b d w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri d b (tri b b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri d b (tri b b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d b (tri b b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fad) (tri b b (tri b w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri a a (tri a b (tri b b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a (tri a b (tri b b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri b b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_abe) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri a a (tri b b (tri b e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a (tri b b (tri b e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b (tri b e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri e w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ f a ((Base6.exch_of carry pullF pullB meet nest g_abe) (tri e w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri a b (tri b b (tri e e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a b (tri b b (tri e e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri e e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e w a) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.refl meet nest pullF (tri e w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a f ((Base6.exch_of carry pullF pullB meet nest g_abe) (tri e e w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri b b (tri b e (tri e e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b (tri b e (tri e e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri e e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_fbc) (tri e e (tri e w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri b b (tri c e (tri e e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri c e (tri e e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c e (tri e e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_ced) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri b b (tri e e (tri e d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri e e (tri e d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e (tri e d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri d w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_abe) (tri e e (tri d w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b b (tri b e (tri e d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b (tri b e (tri e d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri e d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri d w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_abe) (tri e d w)))) (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a b (tri b b (tri e d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri b b (tri e d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri e d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e d w a) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.refl meet nest pullF (tri d w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_abe) (tri d w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri b b (tri b d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b b (tri b d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b (tri b d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b d w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri d w a))))))))))))))))))))))

/-- the far clause `d bbb w ~ bbb d w` in front of every word: `bond4_dbbb_a`, `a a` pulled off in front twice -/
theorem bond_dbbb_a
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  (pullF a a _ _ (pullF a a _ _ (bond4_dbbb_a carry pullF pullB meet nest g_abe g_fad g_ced g_fbc w)))

/-- `cccc d bbb w ~ cccc bbb d w` in front of every word: 9 clause steps -/
theorem bond4_dbbb_c
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri c c (tri c c (tri d b (tri b b w)))) (tri c c (tri c c (tri b b (tri b d w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri d b (tri b b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri d b (tri b b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d b (tri b b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ecd) (tri b b (tri b w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri c c (tri c b (tri b b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c (tri c b (tri b b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri b b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_cbf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri c c (tri b b (tri b f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c (tri b b (tri b f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b (tri b f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri f w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ e c ((Base6.exch_of carry pullF pullB meet nest g_cbf) (tri f w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri c b (tri b b (tri f f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c b (tri b b (tri f f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri f f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f w c) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.refl meet nest pullF (tri f w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c e ((Base6.exch_of carry pullF pullB meet nest g_cbf) (tri f f w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri b b (tri b f (tri f f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b (tri b f (tri f f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri f f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_eba) (tri f f (tri f w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri b b (tri a f (tri f f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri a f (tri f f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a f (tri f f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_afd) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri b b (tri f f (tri f d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri f f (tri f d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f (tri f d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri d w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cbf) (tri f f (tri d w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri b b (tri b f (tri f d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b (tri b f (tri f d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri f d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri d w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cbf) (tri f d w)))) (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c b (tri b b (tri f d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri b b (tri f d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri f d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f d w c) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.refl meet nest pullF (tri d w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cbf) (tri d w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri b b (tri b d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri b b (tri b d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b (tri b d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b d w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri d w c))))))))))))))))))))))

/-- the far clause `d bbb w ~ bbb d w` in front of every word: `bond4_dbbb_c`, `c c` pulled off in front twice -/
theorem bond_dbbb_c
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  (pullF c c _ _ (pullF c c _ _ (bond4_dbbb_c carry pullF pullB meet nest g_eba g_afd g_ecd g_cbf w)))

/-- `eeee d bbb w ~ eeee bbb d w` in front of every word: 9 clause steps -/
theorem bond4_dbbb_e
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri e e (tri e e (tri d b (tri b b w)))) (tri e e (tri e e (tri b b (tri b d w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri d b (tri b b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri d b (tri b b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d b (tri b b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ced) (tri b b (tri b w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri e e (tri e b (tri b b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e (tri e b (tri b b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri b b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_eba) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri e e (tri b b (tri b a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e (tri b b (tri b a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b (tri b a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri a w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ c e ((Base6.exch_of carry pullF pullB meet nest g_eba) (tri a w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri e b (tri b b (tri a a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e b (tri b b (tri a a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri a a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a w e) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.refl meet nest pullF (tri a w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e c ((Base6.exch_of carry pullF pullB meet nest g_eba) (tri a a w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri b b (tri b a (tri a a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b (tri b a (tri a a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri a a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_cbf) (tri a a (tri a w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri b b (tri f a (tri a a w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri f a (tri a a w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f a (tri a a w) e) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_fad) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri b b (tri a a (tri a d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri a a (tri a d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a (tri a d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri d w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eba) (tri a a (tri d w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri b b (tri b a (tri a d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b (tri b a (tri a d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri a d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d w e) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri d w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eba) (tri a d w)))) (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e b (tri b b (tri a d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri b b (tri a d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri a d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a d w e) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.refl meet nest pullF (tri d w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eba) (tri d w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri b b (tri b d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri b b (tri b d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b (tri b d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b d w e) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri d w e))))))))))))))))))))))

/-- the far clause `d bbb w ~ bbb d w` in front of every word: `bond4_dbbb_e`, `e e` pulled off in front twice -/
theorem bond_dbbb_e
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  (pullF e e _ _ (pullF e e _ _ (bond4_dbbb_e carry pullF pullB meet nest g_eba g_fad g_ced g_cbf w)))

/-- `ffff d bbb w ~ ffff bbb d w` in front of every word: 9 clause steps -/
theorem bond4_dbbb_f
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri f f (tri f f (tri d b (tri b b w)))) (tri f f (tri f f (tri b b (tri b d w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri d b (tri b b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri d b (tri b b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d b (tri b b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_afd) (tri b b (tri b w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri f f (tri f b (tri b b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f (tri f b (tri b b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri b b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_fbc) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri f f (tri b b (tri b c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f (tri b b (tri b c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b (tri b c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri c w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ a f ((Base6.exch_of carry pullF pullB meet nest g_fbc) (tri c w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri f b (tri b b (tri c c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f b (tri b b (tri c c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri c c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c w f) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.refl meet nest pullF (tri c w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f a ((Base6.exch_of carry pullF pullB meet nest g_fbc) (tri c c w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri b b (tri b c (tri c c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b (tri b c (tri c c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri c c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_abe) (tri c c (tri c w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri b b (tri e c (tri c c w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri e c (tri c c w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e c (tri c c w) f) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_ecd) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri b b (tri c c (tri c d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri c c (tri c d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c (tri c d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri d w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fbc) (tri c c (tri d w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri b b (tri b c (tri c d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b (tri b c (tri c d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri c d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d w f) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri d w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fbc) (tri c d w)))) (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f b (tri b b (tri c d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri b b (tri c d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri c d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c d w f) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.refl meet nest pullF (tri d w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fbc) (tri d w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri b b (tri b d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri b b (tri b d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b (tri b d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b d w f) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri d w f))))))))))))))))))))))

/-- the far clause `d bbb w ~ bbb d w` in front of every word: `bond4_dbbb_f`, `f f` pulled off in front twice -/
theorem bond_dbbb_f
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (w : Word) :
    K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  (pullF f f _ _ (pullF f f _ _ (bond4_dbbb_f carry pullF pullB meet nest g_abe g_afd g_ecd g_fbc w)))

/-- `aaaa b ddd w ~ aaaa ddd b w` in front of every word: 9 clause steps -/
theorem bond4_bddd_a
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri a a (tri a a (tri b d (tri d d w)))) (tri a a (tri a a (tri d d (tri d b w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri b d (tri d d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri b d (tri d d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b d (tri d d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eab) (tri d d (tri d w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri a a (tri a d (tri d d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a (tri a d (tri d d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri d d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_adf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri a a (tri d d (tri d f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a (tri d d (tri d f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d (tri d f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri f w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ e a ((Base6.exch_of carry pullF pullB meet nest g_adf) (tri f w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri a d (tri d d (tri f f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a d (tri d d (tri f f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri f f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f w a) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.refl meet nest pullF (tri f w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a e ((Base6.exch_of carry pullF pullB meet nest g_adf) (tri f f w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri d d (tri d f (tri f f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d (tri d f (tri f f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri f f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_edc) (tri f f (tri f w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri d d (tri c f (tri f f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri c f (tri f f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c f (tri f f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_cfb) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri d d (tri f f (tri f b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri f f (tri f b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f (tri f b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri b w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_adf) (tri f f (tri b w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri d d (tri d f (tri f b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d (tri d f (tri f b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri f b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri b w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_adf) (tri f b w)))) (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a d (tri d d (tri f b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri d d (tri f b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri f b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f b w a) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.refl meet nest pullF (tri b w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_adf) (tri b w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri d d (tri d b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri d d (tri d b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d (tri d b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d b w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri b w a))))))))))))))))))))))

/-- the far clause `b ddd w ~ ddd b w` in front of every word: `bond4_bddd_a`, `a a` pulled off in front twice -/
theorem bond_bddd_a
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  (pullF a a _ _ (pullF a a _ _ (bond4_bddd_a carry pullF pullB meet nest g_eab g_adf g_edc g_cfb w)))

/-- `cccc b ddd w ~ cccc ddd b w` in front of every word: 9 clause steps -/
theorem bond4_bddd_c
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri c c (tri c c (tri b d (tri d d w)))) (tri c c (tri c c (tri d d (tri d b w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri b d (tri d d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri b d (tri d d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b d (tri d d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fcb) (tri d d (tri d w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri c c (tri c d (tri d d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c (tri c d (tri d d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri d d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_cde) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri c c (tri d d (tri d e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c (tri d d (tri d e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d (tri d e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri e w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ f c ((Base6.exch_of carry pullF pullB meet nest g_cde) (tri e w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri c d (tri d d (tri e e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c d (tri d d (tri e e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri e e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e w c) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.refl meet nest pullF (tri e w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c f ((Base6.exch_of carry pullF pullB meet nest g_cde) (tri e e w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri d d (tri d e (tri e e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d (tri d e (tri e e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri e e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_fda) (tri e e (tri e w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri d d (tri a e (tri e e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri a e (tri e e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a e (tri e e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_aeb) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri d d (tri e e (tri e b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri e e (tri e b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e (tri e b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri b w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cde) (tri e e (tri b w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri d d (tri d e (tri e b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d (tri d e (tri e b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri e b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri b w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cde) (tri e b w)))) (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c d (tri d d (tri e b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri d d (tri e b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri e b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e b w c) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.refl meet nest pullF (tri b w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cde) (tri b w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri d d (tri d b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri d d (tri d b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d (tri d b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d b w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri b w c))))))))))))))))))))))

/-- the far clause `b ddd w ~ ddd b w` in front of every word: `bond4_bddd_c`, `c c` pulled off in front twice -/
theorem bond_bddd_c
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  (pullF c c _ _ (pullF c c _ _ (bond4_bddd_c carry pullF pullB meet nest g_aeb g_fda g_cde g_fcb w)))

/-- `eeee b ddd w ~ eeee ddd b w` in front of every word: 9 clause steps -/
theorem bond4_bddd_e
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri e e (tri e e (tri b d (tri d d w)))) (tri e e (tri e e (tri d d (tri d b w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri b d (tri d d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri b d (tri d d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b d (tri d d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_aeb) (tri d d (tri d w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri e e (tri e d (tri d d w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e (tri e d (tri d d w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri d d w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_edc) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri e e (tri d d (tri d c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e (tri d d (tri d c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d (tri d c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri c w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ a e ((Base6.exch_of carry pullF pullB meet nest g_edc) (tri c w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri e d (tri d d (tri c c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e d (tri d d (tri c c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri c c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c w e) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.refl meet nest pullF (tri c w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e a ((Base6.exch_of carry pullF pullB meet nest g_edc) (tri c c w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri d d (tri d c (tri c c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d (tri d c (tri c c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri c c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_adf) (tri c c (tri c w e)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri d d (tri f c (tri c c w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri f c (tri c c w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f c (tri c c w) e) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_fcb) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri d d (tri c c (tri c b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri c c (tri c b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c (tri c b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri b w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_edc) (tri c c (tri b w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri d d (tri d c (tri c b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d (tri d c (tri c b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri c b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b w e) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri b w e)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_edc) (tri c b w)))) (cancel_2 carry pullF pullB meet nest e e _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e d (tri d d (tri c b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri d d (tri c b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri c b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c b w e) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.refl meet nest pullF (tri b w e)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_edc) (tri b w e))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri e e (tri d d (tri d b w))) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri d d (tri d b w)) e) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d (tri d b w) e) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d b w e) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri b w e))))))))))))))))))))))

/-- the far clause `b ddd w ~ ddd b w` in front of every word: `bond4_bddd_e`, `e e` pulled off in front twice -/
theorem bond_bddd_e
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (w : Word) :
    K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  (pullF e e _ _ (pullF e e _ _ (bond4_bddd_e carry pullF pullB meet nest g_aeb g_adf g_edc g_fcb w)))

/-- `ffff b ddd w ~ ffff ddd b w` in front of every word: 9 clause steps -/
theorem bond4_bddd_f
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri f f (tri f f (tri b d (tri d d w)))) (tri f f (tri f f (tri d d (tri d b w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri b d (tri d d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri b d (tri d d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b d (tri d d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cfb) (tri d d (tri d w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri f f (tri f d (tri d d w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f (tri f d (tri d d w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri d d w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_fda) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri f f (tri d d (tri d a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f (tri d d (tri d a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d (tri d a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri a w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ c f ((Base6.exch_of carry pullF pullB meet nest g_fda) (tri a w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri f d (tri d d (tri a a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f d (tri d d (tri a a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri a a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a w f) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.refl meet nest pullF (tri a w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f c ((Base6.exch_of carry pullF pullB meet nest g_fda) (tri a a w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri d d (tri d a (tri a a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d (tri d a (tri a a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri a a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_cde) (tri a a (tri a w f)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri d d (tri e a (tri a a w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri e a (tri a a w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e a (tri a a w) f) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_eab) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri d d (tri a a (tri a b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri a a (tri a b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a (tri a b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri b w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fda) (tri a a (tri b w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri d d (tri d a (tri a b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d (tri d a (tri a b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri a b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b w f) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri b w f)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fda) (tri a b w)))) (cancel_2 carry pullF pullB meet nest f f _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f d (tri d d (tri a b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri d d (tri a b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri a b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a b w f) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.refl meet nest pullF (tri b w f)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fda) (tri b w f))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri f f (tri d d (tri d b w))) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri d d (tri d b w)) f) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d (tri d b w) f) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d b w f) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri b w f))))))))))))))))))))))

/-- the far clause `b ddd w ~ ddd b w` in front of every word: `bond4_bddd_f`, `f f` pulled off in front twice -/
theorem bond_bddd_f
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  (pullF f f _ _ (pullF f f _ _ (bond4_bddd_f carry pullF pullB meet nest g_eab g_fda g_cde g_cfb w)))

/-- `aaaa f eee w ~ aaaa eee f w` in front of every word: 9 clause steps -/
theorem bond4_feee_a
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri a a (tri a a (tri f e (tri e e w)))) (tri a a (tri a a (tri e e (tri e f w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri f e (tri e e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri f e (tri e e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f e (tri e e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_daf) (tri e e (tri e w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri a a (tri a e (tri e e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a (tri a e (tri e e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri e e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_aeb) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri a a (tri e e (tri e b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a a (tri e e (tri e b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e (tri e b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri b w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ d a ((Base6.exch_of carry pullF pullB meet nest g_aeb) (tri b w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri a e (tri e e (tri b b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d a e (tri e e (tri b b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri b b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b w a) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.refl meet nest pullF (tri b w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a d ((Base6.exch_of carry pullF pullB meet nest g_aeb) (tri b b w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a d (tri e e (tri e b (tri b b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e (tri e b (tri b b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri b b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_dec) (tri b b (tri b w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri e e (tri c b (tri b b w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri c b (tri b b w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c b (tri b b w) a) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_cbf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri e e (tri b b (tri b f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri b b (tri b f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b b (tri b f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri f w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_aeb) (tri b b (tri f w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri e e (tri e b (tri b f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e (tri e b (tri b f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e b (tri b f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f w a) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri f w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_aeb) (tri b f w)))) (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a e (tri e e (tri b f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e (tri e e (tri b f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri b f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b f w a) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.refl meet nest pullF (tri f w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_aeb) (tri f w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri e e (tri e f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri e e (tri e f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e (tri e f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e f w a) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri f w a))))))))))))))))))))))

/-- the far clause `f eee w ~ eee f w` in front of every word: `bond4_feee_a`, `a a` pulled off in front twice -/
theorem bond_feee_a
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  (pullF a a _ _ (pullF a a _ _ (bond4_feee_a carry pullF pullB meet nest g_aeb g_daf g_dec g_cbf w)))

/-- `bbbb f eee w ~ bbbb eee f w` in front of every word: 9 clause steps -/
theorem bond4_feee_b
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri b b (tri b b (tri f e (tri e e w)))) (tri b b (tri b b (tri e e (tri e f w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri f e (tri e e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri f e (tri e e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f e (tri e e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cbf) (tri e e (tri e w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri b b (tri b e (tri e e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b (tri b e (tri e e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri e e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_bea) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri b b (tri e e (tri e a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b b (tri e e (tri e a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e (tri e a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri a w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ c b ((Base6.exch_of carry pullF pullB meet nest g_bea) (tri a w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri b e (tri e e (tri a a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c b e (tri e e (tri a a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri a a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a w b) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.refl meet nest pullF (tri a w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b c ((Base6.exch_of carry pullF pullB meet nest g_bea) (tri a a w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b c (tri e e (tri e a (tri a a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e (tri e a (tri a a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri a a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_ced) (tri a a (tri a w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri e e (tri d a (tri a a w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri d a (tri a a w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d a (tri a a w) b) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_daf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri e e (tri a a (tri a f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri a a (tri a f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a a (tri a f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri f w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bea) (tri a a (tri f w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri e e (tri e a (tri a f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e (tri e a (tri a f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e a (tri a f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f w b) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri f w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bea) (tri a f w)))) (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b e (tri e e (tri a f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e (tri e e (tri a f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri a f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a f w b) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.refl meet nest pullF (tri f w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bea) (tri f w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri e e (tri e f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri e e (tri e f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e (tri e f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e f w b) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri f w b))))))))))))))))))))))

/-- the far clause `f eee w ~ eee f w` in front of every word: `bond4_feee_b`, `b b` pulled off in front twice -/
theorem bond_feee_b
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (w : Word) :
    K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  (pullF b b _ _ (pullF b b _ _ (bond4_feee_b carry pullF pullB meet nest g_bea g_daf g_ced g_cbf w)))

/-- `cccc f eee w ~ cccc eee f w` in front of every word: 9 clause steps -/
theorem bond4_feee_c
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri c c (tri c c (tri f e (tri e e w)))) (tri c c (tri c c (tri e e (tri e f w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri f e (tri e e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri f e (tri e e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f e (tri e e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bcf) (tri e e (tri e w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri c c (tri c e (tri e e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c (tri c e (tri e e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri e e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c b (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_ced) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri c c (tri e e (tri e d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c c (tri e e (tri e d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e (tri e d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri d w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ b c ((Base6.exch_of carry pullF pullB meet nest g_ced) (tri d w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri c e (tri e e (tri d d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b c e (tri e e (tri d d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ b c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri d d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d w c) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.refl meet nest pullF (tri d w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c b ((Base6.exch_of carry pullF pullB meet nest g_ced) (tri d d w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c b (tri e e (tri e d (tri d d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e e (tri e d (tri d d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri d d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_bea) (tri d d (tri d w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri e e (tri a d (tri d d w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri a d (tri d d w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e a d (tri d d w) c) (Base6.c3_of carry pullF pullB meet nest _ _ e a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_adf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri e e (tri d d (tri d f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri d d (tri d f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d d (tri d f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri f w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ced) (tri d d (tri f w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri e e (tri e d (tri d f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e (tri e d (tri d f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e d (tri d f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f w c) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri f w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ced) (tri d f w)))) (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c e (tri e e (tri d f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e (tri e e (tri d f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri d f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e d f w c) (Base6.c3_of carry pullF pullB meet nest _ _ e d (Base6.refl meet nest pullF (tri f w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ced) (tri f w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri e e (tri e f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri e e (tri e f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e e (tri e f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e f w c) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri f w c))))))))))))))))))))))

/-- the far clause `f eee w ~ eee f w` in front of every word: `bond4_feee_c`, `c c` pulled off in front twice -/
theorem bond_feee_c
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  (pullF c c _ _ (pullF c c _ _ (bond4_feee_c carry pullF pullB meet nest g_bea g_adf g_ced g_bcf w)))

/-- `dddd f eee w ~ dddd eee f w` in front of every word: 9 clause steps -/
theorem bond4_feee_d
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri d d (tri d d (tri f e (tri e e w)))) (tri d d (tri d d (tri e e (tri e f w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri f e (tri e e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri f e (tri e e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f e (tri e e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_adf) (tri e e (tri e w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri d d (tri d e (tri e e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d (tri d e (tri e e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri e e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri e w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d a (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_dec) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri d d (tri e e (tri e c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d d (tri e e (tri e c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e (tri e c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri c w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ a d ((Base6.exch_of carry pullF pullB meet nest g_dec) (tri c w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri d e (tri e e (tri c c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a d e (tri e e (tri c c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ a d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri c c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c w d) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.refl meet nest pullF (tri c w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d a ((Base6.exch_of carry pullF pullB meet nest g_dec) (tri c c w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d a (tri e e (tri e c (tri c c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e e (tri e c (tri c c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri c c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_aeb) (tri c c (tri c w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri e e (tri b c (tri c c w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri b c (tri c c w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e b c (tri c c w) d) (Base6.c3_of carry pullF pullB meet nest _ _ e b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.c3_of carry pullF pullB meet nest _ _ e e ((Base6.exch_of carry pullF pullB meet nest g_bcf) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri e e (tri c c (tri c f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri c c (tri c f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c c (tri c f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri f w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dec) (tri c c (tri f w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri e e (tri e c (tri c f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e (tri e c (tri c f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e c (tri c f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f w d) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri f w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dec) (tri c f w)))) (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d e (tri e e (tri c f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e (tri e e (tri c f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e e (tri c f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e c f w d) (Base6.c3_of carry pullF pullB meet nest _ _ e c (Base6.refl meet nest pullF (tri f w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dec) (tri f w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri e e (tri e f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri e e (tri e f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e e (tri e f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest e e f w d) (Base6.c3_of carry pullF pullB meet nest _ _ e e (Base6.refl meet nest pullF (tri f w d))))))))))))))))))))))

/-- the far clause `f eee w ~ eee f w` in front of every word: `bond4_feee_d`, `d d` pulled off in front twice -/
theorem bond_feee_d
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (w : Word) :
    K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  (pullF d d _ _ (pullF d d _ _ (bond4_feee_d carry pullF pullB meet nest g_aeb g_adf g_dec g_bcf w)))

/-- `aaaa e fff w ~ aaaa fff e w` in front of every word: 9 clause steps -/
theorem bond4_efff_a
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri a a (tri a a (tri e f (tri f f w)))) (tri a a (tri a a (tri f f (tri f e w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri e f (tri f f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri e f (tri f f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a e f (tri f f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bae) (tri f f (tri f w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri a a (tri a f (tri f f w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a (tri a f (tri f f w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri f f w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_afd) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri a a (tri f f (tri f d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a a (tri f f (tri f d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f (tri f d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri d w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ b a ((Base6.exch_of carry pullF pullB meet nest g_afd) (tri d w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri a f (tri f f (tri d d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b a f (tri f f (tri d d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri d d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d w a) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.refl meet nest pullF (tri d w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a b ((Base6.exch_of carry pullF pullB meet nest g_afd) (tri d d w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a b (tri f f (tri f d (tri d d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f (tri f d (tri d d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri d d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a ((Base6.exch_of carry pullF pullB meet nest g_bfc) (tri d d (tri d w a)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri f f (tri c d (tri d d w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri c d (tri d d w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c d (tri d d w) a) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri d w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_cde) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri f f (tri d d (tri d e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri d d (tri d e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d d (tri d e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri e w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_afd) (tri d d (tri e w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri f f (tri f d (tri d e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f (tri f d (tri d e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f d (tri d e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d e w a) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.refl meet nest pullF (tri e w a)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_afd) (tri d e w)))) (cancel_2 carry pullF pullB meet nest a a _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a f (tri f f (tri d e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a f (tri f f (tri d e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri d e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d e w a) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.refl meet nest pullF (tri e w a)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_afd) (tri e w a))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri f f (tri f e w))) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri f f (tri f e w)) a) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f (tri f e w) a) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f e w a) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri e w a))))))))))))))))))))))

/-- the far clause `e fff w ~ fff e w` in front of every word: `bond4_efff_a`, `a a` pulled off in front twice -/
theorem bond_efff_a
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  (pullF a a _ _ (pullF a a _ _ (bond4_efff_a carry pullF pullB meet nest g_bae g_afd g_cde g_bfc w)))

/-- `bbbb e fff w ~ bbbb fff e w` in front of every word: 9 clause steps -/
theorem bond4_efff_b
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri b b (tri b b (tri e f (tri f f w)))) (tri b b (tri b b (tri f f (tri f e w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri e f (tri f f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri e f (tri f f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b e f (tri f f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_abe) (tri f f (tri f w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri b b (tri b f (tri f f w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b (tri b f (tri f f w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri f f w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b a (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_bfc) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri b b (tri f f (tri f c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b b (tri f f (tri f c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f (tri f c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri c w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ a b ((Base6.exch_of carry pullF pullB meet nest g_bfc) (tri c w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri b f (tri f f (tri c c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a b f (tri f f (tri c c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ a b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri c c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c w b) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.refl meet nest pullF (tri c w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b a ((Base6.exch_of carry pullF pullB meet nest g_bfc) (tri c c w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b a (tri f f (tri f c (tri c c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a f f (tri f c (tri c c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ a f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri c c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b ((Base6.exch_of carry pullF pullB meet nest g_afd) (tri c c (tri c w b)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri f f (tri d c (tri c c w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri d c (tri c c w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f d c (tri c c w) b) (Base6.c3_of carry pullF pullB meet nest _ _ f d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri c w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_dce) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri f f (tri c c (tri c e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri c c (tri c e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c c (tri c e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri e w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bfc) (tri c c (tri e w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri f f (tri f c (tri c e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f (tri f c (tri c e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f c (tri c e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c e w b) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.refl meet nest pullF (tri e w b)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bfc) (tri c e w)))) (cancel_2 carry pullF pullB meet nest b b _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b f (tri f f (tri c e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b f (tri f f (tri c e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri c e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f c e w b) (Base6.c3_of carry pullF pullB meet nest _ _ f c (Base6.refl meet nest pullF (tri e w b)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bfc) (tri e w b))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri b b (tri f f (tri f e w))) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b (tri f f (tri f e w)) b) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b f f (tri f e w) b) (Base6.c3_of carry pullF pullB meet nest _ _ b f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f e w b) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri e w b))))))))))))))))))))))

/-- the far clause `e fff w ~ fff e w` in front of every word: `bond4_efff_b`, `b b` pulled off in front twice -/
theorem bond_efff_b
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (w : Word) :
    K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  (pullF b b _ _ (pullF b b _ _ (bond4_efff_b carry pullF pullB meet nest g_abe g_afd g_dce g_bfc w)))

/-- `cccc e fff w ~ cccc fff e w` in front of every word: 9 clause steps -/
theorem bond4_efff_c
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri c c (tri c c (tri e f (tri f f w)))) (tri c c (tri c c (tri f f (tri f e w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri e f (tri f f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri e f (tri f f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c e f (tri f f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dce) (tri f f (tri f w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri c c (tri c f (tri f f w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c (tri c f (tri f f w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri f f w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_cfb) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri c c (tri f f (tri f b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c c (tri f f (tri f b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f (tri f b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri b w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ d c ((Base6.exch_of carry pullF pullB meet nest g_cfb) (tri b w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri c f (tri f f (tri b b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d c f (tri f f (tri b b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri b b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b w c) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.refl meet nest pullF (tri b w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c d ((Base6.exch_of carry pullF pullB meet nest g_cfb) (tri b b w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c d (tri f f (tri f b (tri b b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f (tri f b (tri b b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri b b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c ((Base6.exch_of carry pullF pullB meet nest g_dfa) (tri b b (tri b w c)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri f f (tri a b (tri b b w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri a b (tri b b w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a b (tri b b w) c) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b b w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri b w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_abe) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri f f (tri b b (tri b e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri b b (tri b e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b b (tri b e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri e w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cfb) (tri b b (tri e w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri f f (tri f b (tri b e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f (tri f b (tri b e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f b (tri b e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest b b e w c) (Base6.c3_of carry pullF pullB meet nest _ _ b b (Base6.refl meet nest pullF (tri e w c)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cfb) (tri b e w)))) (cancel_2 carry pullF pullB meet nest c c _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c f (tri f f (tri b e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c f (tri f f (tri b e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri b e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b e w c) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.refl meet nest pullF (tri e w c)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cfb) (tri e w c))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri c c (tri f f (tri f e w))) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c c c (tri f f (tri f e w)) c) (Base6.c3_of carry pullF pullB meet nest _ _ c c (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f (tri f e w) c) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f e w c) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri e w c))))))))))))))))))))))

/-- the far clause `e fff w ~ fff e w` in front of every word: `bond4_efff_c`, `c c` pulled off in front twice -/
theorem bond_efff_c
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  (pullF c c _ _ (pullF c c _ _ (bond4_efff_c carry pullF pullB meet nest g_abe g_dfa g_dce g_cfb w)))

/-- `dddd e fff w ~ dddd fff e w` in front of every word: 9 clause steps -/
theorem bond4_efff_d
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri d d (tri d d (tri e f (tri f f w)))) (tri d d (tri d d (tri f f (tri f e w)))) :=
  (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri e f (tri f f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri e f (tri f f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d e f (tri f f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d e (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cde) (tri f f (tri f w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri d d (tri d f (tri f f w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d (tri d f (tri f f w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri f f w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri f w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d c (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_dfa) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri d d (tri f f (tri f a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d d (tri f f (tri f a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f (tri f a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri a w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ c d ((Base6.exch_of carry pullF pullB meet nest g_dfa) (tri a w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri d f (tri f f (tri a a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c d f (tri f f (tri a a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ c d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri a a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a w d) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.refl meet nest pullF (tri a w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d c ((Base6.exch_of carry pullF pullB meet nest g_dfa) (tri a a w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d c (tri f f (tri f a (tri a a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest c f f (tri f a (tri a a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ c f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri a a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d ((Base6.exch_of carry pullF pullB meet nest g_cfb) (tri a a (tri a w d)))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri f f (tri b a (tri a a w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri b a (tri a a w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f b a (tri a a w) d) (Base6.c3_of carry pullF pullB meet nest _ _ f b (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri a w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.c3_of carry pullF pullB meet nest _ _ f f ((Base6.exch_of carry pullF pullB meet nest g_bae) w))) (Base6.trans meet nest pullF (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri f f (tri a a (tri a e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri a a (tri a e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a a (tri a e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri e w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dfa) (tri a a (tri e w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri f f (tri f a (tri a e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f (tri f a (tri a e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f a (tri a e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a e w d) (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.refl meet nest pullF (tri e w d)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dfa) (tri a e w)))) (cancel_2 carry pullF pullB meet nest d d _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d f (tri f f (tri a e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d f (tri f f (tri a e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f f (tri a e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f a e w d) (Base6.c3_of carry pullF pullB meet nest _ _ f a (Base6.refl meet nest pullF (tri e w d)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dfa) (tri e w d))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri d d (tri f f (tri f e w))) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d d d (tri f f (tri f e w)) d) (Base6.c3_of carry pullF pullB meet nest _ _ d d (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest d f f (tri f e w) d) (Base6.c3_of carry pullF pullB meet nest _ _ d f (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest f f e w d) (Base6.c3_of carry pullF pullB meet nest _ _ f f (Base6.refl meet nest pullF (tri e w d))))))))))))))))))))))

/-- the far clause `e fff w ~ fff e w` in front of every word: `bond4_efff_d`, `d d` pulled off in front twice -/
theorem bond_efff_d
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (w : Word) :
    K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  (pullF d d _ _ (pullF d d _ _ (bond4_efff_d carry pullF pullB meet nest g_bae g_dfa g_cde g_cfb w)))

/-- the sixth powers of `a` and `b` in front of every word, at the TriStar `abe`: three of its clauses, the lap -/
theorem sq_ab
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri b b (tri b b (tri b b W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_eab) (Base6.exch_of carry pullF pullB meet nest g_eba) (Base6.exch_of carry pullF pullB meet nest g_aeb) W)

/-- the sixth powers of `a` and `e` in front of every word, at the TriStar `abe`: three of its clauses, the lap -/
theorem sq_ae
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri e e (tri e e (tri e e W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_bae) (Base6.exch_of carry pullF pullB meet nest g_bea) (Base6.exch_of carry pullF pullB meet nest g_abe) W)

/-- the sixth powers of `b` and `e` in front of every word, at the TriStar `abe`: three of its clauses, the lap -/
theorem sq_be
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (W : Word) :
    K (tri b b (tri b b (tri b b W))) (tri e e (tri e e (tri e e W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_abe) (Base6.exch_of carry pullF pullB meet nest g_aeb) (Base6.exch_of carry pullF pullB meet nest g_bae) W)

/-- the sixth powers of `a` and `d` in front of every word, at the TriStar `adf`: three of its clauses, the lap -/
theorem sq_ad
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri d d (tri d d (tri d d W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_fad) (Base6.exch_of carry pullF pullB meet nest g_fda) (Base6.exch_of carry pullF pullB meet nest g_afd) W)

/-- the sixth powers of `a` and `f` in front of every word, at the TriStar `adf`: three of its clauses, the lap -/
theorem sq_af
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri f f (tri f f (tri f f W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_daf) (Base6.exch_of carry pullF pullB meet nest g_dfa) (Base6.exch_of carry pullF pullB meet nest g_adf) W)

/-- the sixth powers of `d` and `f` in front of every word, at the TriStar `adf`: three of its clauses, the lap -/
theorem sq_df
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (W : Word) :
    K (tri d d (tri d d (tri d d W))) (tri f f (tri f f (tri f f W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_adf) (Base6.exch_of carry pullF pullB meet nest g_afd) (Base6.exch_of carry pullF pullB meet nest g_daf) W)

/-- the sixth powers of `c` and `d` in front of every word, at the TriStar `cde`: three of its clauses, the lap -/
theorem sq_cd
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri d d (tri d d (tri d d W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_ecd) (Base6.exch_of carry pullF pullB meet nest g_edc) (Base6.exch_of carry pullF pullB meet nest g_ced) W)

/-- the sixth powers of `c` and `e` in front of every word, at the TriStar `cde`: three of its clauses, the lap -/
theorem sq_ce
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri e e (tri e e (tri e e W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_dce) (Base6.exch_of carry pullF pullB meet nest g_dec) (Base6.exch_of carry pullF pullB meet nest g_cde) W)

/-- the sixth powers of `d` and `e` in front of every word, at the TriStar `cde`: three of its clauses, the lap -/
theorem sq_de
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (W : Word) :
    K (tri d d (tri d d (tri d d W))) (tri e e (tri e e (tri e e W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_cde) (Base6.exch_of carry pullF pullB meet nest g_ced) (Base6.exch_of carry pullF pullB meet nest g_dce) W)

/-- the sixth powers of `c` and `b` in front of every word, at the TriStar `cbf`: three of its clauses, the lap -/
theorem sq_cb
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri b b (tri b b (tri b b W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_fcb) (Base6.exch_of carry pullF pullB meet nest g_fbc) (Base6.exch_of carry pullF pullB meet nest g_cfb) W)

/-- the sixth powers of `c` and `f` in front of every word, at the TriStar `cbf`: three of its clauses, the lap -/
theorem sq_cf
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (W : Word) :
    K (tri c c (tri c c (tri c c W))) (tri f f (tri f f (tri f f W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_bcf) (Base6.exch_of carry pullF pullB meet nest g_bfc) (Base6.exch_of carry pullF pullB meet nest g_cbf) W)

/-- the sixth powers of `b` and `f` in front of every word, at the TriStar `cbf`: three of its clauses, the lap -/
theorem sq_bf
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (W : Word) :
    K (tri b b (tri b b (tri b b W))) (tri f f (tri f f (tri f f W))) :=
  (Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest g_cbf) (Base6.exch_of carry pullF pullB meet nest g_cfb) (Base6.exch_of carry pullF pullB meet nest g_bcf) W)

/-- the sixth powers of the far pair `a`, `c` in front of every word, through the load `b`: two laps -/
theorem sqfar_ac
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (W : Word) :
    K (tri a a (tri a a (tri a a W))) (tri c c (tri c c (tri c c W))) :=
  (Base6.trans meet nest pullF (sq_ab carry pullF pullB meet nest g_eab g_eba g_aeb W) (Base6.symm meet nest pullF (sq_cb carry pullF pullB meet nest g_fcb g_fbc g_cfb W)))

/-- the sixth powers of the far pair `b`, `d` in front of every word, through the load `a`: two laps -/
theorem sqfar_bd
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (W : Word) :
    K (tri b b (tri b b (tri b b W))) (tri d d (tri d d (tri d d W))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (sq_ab carry pullF pullB meet nest g_eab g_eba g_aeb W)) (sq_ad carry pullF pullB meet nest g_fad g_fda g_afd W))

/-- the sixth powers of the far pair `e`, `f` in front of every word, through the load `a`: two laps -/
theorem sqfar_ef
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (W : Word) :
    K (tri e e (tri e e (tri e e W))) (tri f f (tri f f (tri f f W))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (sq_ae carry pullF pullB meet nest g_bae g_abe g_bea W)) (sq_af carry pullF pullB meet nest g_daf g_adf g_dfa W))

/-- the clause `d aaa w ~ aaa f w` from `g_bae` of the TriStar `abe` and the far pairs -/
theorem glue_daf_of_abe
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri d a (tri a a w)) (tri a a (tri a f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bae) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) hef (Base6.refl meet nest pullF w)))))

/-- the clause `f aaa w ~ aaa d w` from `g_eab` of the TriStar `abe` and the far pairs -/
theorem glue_fad_of_abe
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri f a (tri a a w)) (tri a a (tri a d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eab) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) hbd (Base6.refl meet nest pullF w)))))

/-- the clause `a ddd w ~ ddd f w` from `g_abe` of the TriStar `abe` and the far pairs -/
theorem glue_adf_of_abe
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri a d (tri d d w)) (tri d d (tri d f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_abe) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd hef (Base6.refl meet nest pullF w)))))

/-- the clause `f ddd w ~ ddd a w` from `g_eba` of the TriStar `abe` and the far pairs -/
theorem glue_fda_of_abe
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri f d (tri d d w)) (tri d d (tri d a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eba) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w)))))

/-- the clause `a fff w ~ fff d w` from `g_aeb` of the TriStar `abe` and the far pairs -/
theorem glue_afd_of_abe
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri a f (tri f f w)) (tri f f (tri f d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_aeb) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef hbd (Base6.refl meet nest pullF w)))))

/-- the clause `d fff w ~ fff a w` from `g_bea` of the TriStar `abe` and the far pairs -/
theorem glue_dfa_of_abe
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri d f (tri f f w)) (tri f f (tri f a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bea) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w)))))

/-- the clause `d ccc w ~ ccc e w` from `g_bae` of the TriStar `abe` and the far pairs -/
theorem glue_dce_of_abe
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri d c (tri c c w)) (tri c c (tri c e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bae) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w)))))

/-- the clause `e ccc w ~ ccc d w` from `g_eab` of the TriStar `abe` and the far pairs -/
theorem glue_ecd_of_abe
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri e c (tri c c w)) (tri c c (tri c d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eab) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac hbd (Base6.refl meet nest pullF w)))))

/-- the clause `c ddd w ~ ddd e w` from `g_abe` of the TriStar `abe` and the far pairs -/
theorem glue_cde_of_abe
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri c d (tri d d w)) (tri d d (tri d e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_abe) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w)))))

/-- the clause `e ddd w ~ ddd c w` from `g_eba` of the TriStar `abe` and the far pairs -/
theorem glue_edc_of_abe
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri e d (tri d d w)) (tri d d (tri d c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eba) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd hac (Base6.refl meet nest pullF w)))))

/-- the clause `c eee w ~ eee d w` from `g_aeb` of the TriStar `abe` and the far pairs -/
theorem glue_ced_of_abe
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri c e (tri e e w)) (tri e e (tri e d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_aeb) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) hbd (Base6.refl meet nest pullF w)))))

/-- the clause `d eee w ~ eee c w` from `g_bea` of the TriStar `abe` and the far pairs -/
theorem glue_dec_of_abe
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri d e (tri e e w)) (tri e e (tri e c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bea) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) hac (Base6.refl meet nest pullF w)))))

/-- the clause `b ccc w ~ ccc f w` from `g_bae` of the TriStar `abe` and the far pairs -/
theorem glue_bcf_of_abe
    (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri b c (tri c c w)) (tri c c (tri c f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bae) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac hef (Base6.refl meet nest pullF w)))))

/-- the clause `f ccc w ~ ccc b w` from `g_eab` of the TriStar `abe` and the far pairs -/
theorem glue_fcb_of_abe
    (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri f c (tri c c w)) (tri c c (tri c b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eab) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w)))))

/-- the clause `c bbb w ~ bbb f w` from `g_abe` of the TriStar `abe` and the far pairs -/
theorem glue_cbf_of_abe
    (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri c b (tri b b w)) (tri b b (tri b f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_abe) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) hef (Base6.refl meet nest pullF w)))))

/-- the clause `f bbb w ~ bbb c w` from `g_eba` of the TriStar `abe` and the far pairs -/
theorem glue_fbc_of_abe
    (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri f b (tri b b w)) (tri b b (tri b c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_eba) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) hac (Base6.refl meet nest pullF w)))))

/-- the clause `c fff w ~ fff b w` from `g_aeb` of the TriStar `abe` and the far pairs -/
theorem glue_cfb_of_abe
    (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri c f (tri f f w)) (tri f f (tri f b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_aeb) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w)))))

/-- the clause `b fff w ~ fff c w` from `g_bea` of the TriStar `abe` and the far pairs -/
theorem glue_bfc_of_abe
    (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri b f (tri f f w)) (tri f f (tri f c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bea) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef hac (Base6.refl meet nest pullF w)))))

/-- the clause `b aaa w ~ aaa e w` from `g_daf` of the TriStar `adf` and the far pairs -/
theorem glue_bae_of_adf
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri b a (tri a a w)) (tri a a (tri a e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_daf) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e aaa w ~ aaa b w` from `g_fad` of the TriStar `adf` and the far pairs -/
theorem glue_eab_of_adf
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri e a (tri a a w)) (tri a a (tri a b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fad) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF a) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `a bbb w ~ bbb e w` from `g_adf` of the TriStar `adf` and the far pairs -/
theorem glue_abe_of_adf
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri a b (tri b b w)) (tri b b (tri b e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_adf) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e bbb w ~ bbb a w` from `g_fda` of the TriStar `adf` and the far pairs -/
theorem glue_eba_of_adf
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri e b (tri b b w)) (tri b b (tri b a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fda) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w)))))

/-- the clause `a eee w ~ eee b w` from `g_afd` of the TriStar `adf` and the far pairs -/
theorem glue_aeb_of_adf
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri a e (tri e e w)) (tri e e (tri e b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF a) hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_afd) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `b eee w ~ eee a w` from `g_dfa` of the TriStar `adf` and the far pairs -/
theorem glue_bea_of_adf
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri b e (tri e e w)) (tri e e (tri e a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dfa) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF a) (Base6.refl meet nest pullF w)))))

/-- the clause `d ccc w ~ ccc e w` from `g_daf` of the TriStar `adf` and the far pairs -/
theorem glue_dce_of_adf
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri d c (tri c c w)) (tri c c (tri c e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_daf) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e ccc w ~ ccc d w` from `g_fad` of the TriStar `adf` and the far pairs -/
theorem glue_ecd_of_adf
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri e c (tri c c w)) (tri c c (tri c d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fad) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w)))))

/-- the clause `c ddd w ~ ddd e w` from `g_adf` of the TriStar `adf` and the far pairs -/
theorem glue_cde_of_adf
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri c d (tri d d w)) (tri d d (tri d e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_adf) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e ddd w ~ ddd c w` from `g_fda` of the TriStar `adf` and the far pairs -/
theorem glue_edc_of_adf
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri e d (tri d d w)) (tri d d (tri d c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fda) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) hac (Base6.refl meet nest pullF w)))))

/-- the clause `c eee w ~ eee d w` from `g_afd` of the TriStar `adf` and the far pairs -/
theorem glue_ced_of_adf
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri c e (tri e e w)) (tri e e (tri e d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_afd) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w)))))

/-- the clause `d eee w ~ eee c w` from `g_dfa` of the TriStar `adf` and the far pairs -/
theorem glue_dec_of_adf
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri d e (tri e e w)) (tri e e (tri e c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dfa) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) hac (Base6.refl meet nest pullF w)))))

/-- the clause `b ccc w ~ ccc f w` from `g_daf` of the TriStar `adf` and the far pairs -/
theorem glue_bcf_of_adf
    (g_daf : K (tri d a (tri a a a)) (tri a a (tri a f a)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri b c (tri c c w)) (tri c c (tri c f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_daf) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w)))))

/-- the clause `f ccc w ~ ccc b w` from `g_fad` of the TriStar `adf` and the far pairs -/
theorem glue_fcb_of_adf
    (g_fad : K (tri f a (tri a a a)) (tri a a (tri a d a)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri f c (tri c c w)) (tri c c (tri c b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fad) w) (cong3 carry pullF pullB meet nest hac hac (cong3 carry pullF pullB meet nest hac (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `c bbb w ~ bbb f w` from `g_adf` of the TriStar `adf` and the far pairs -/
theorem glue_cbf_of_adf
    (g_adf : K (tri a d (tri d d d)) (tri d d (tri d f d)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri c b (tri b b w)) (tri b b (tri b f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_adf) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w)))))

/-- the clause `f bbb w ~ bbb c w` from `g_fda` of the TriStar `adf` and the far pairs -/
theorem glue_fbc_of_adf
    (g_fda : K (tri f d (tri d d d)) (tri d d (tri d a d)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri f b (tri b b w)) (tri b b (tri b c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fda) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) hac (Base6.refl meet nest pullF w)))))

/-- the clause `c fff w ~ fff b w` from `g_afd` of the TriStar `adf` and the far pairs -/
theorem glue_cfb_of_adf
    (g_afd : K (tri a f (tri f f f)) (tri f f (tri f d f)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri c f (tri f f w)) (tri f f (tri f b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_afd) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `b fff w ~ fff c w` from `g_dfa` of the TriStar `adf` and the far pairs -/
theorem glue_bfc_of_adf
    (g_dfa : K (tri d f (tri f f f)) (tri f f (tri f a f)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri b f (tri f f w)) (tri f f (tri f c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dfa) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) hac (Base6.refl meet nest pullF w)))))

/-- the clause `b aaa w ~ aaa e w` from `g_dce` of the TriStar `cde` and the far pairs -/
theorem glue_bae_of_cde
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri b a (tri a a w)) (tri a a (tri a e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dce) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w)))))

/-- the clause `e aaa w ~ aaa b w` from `g_ecd` of the TriStar `cde` and the far pairs -/
theorem glue_eab_of_cde
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri e a (tri a a w)) (tri a a (tri a b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ecd) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `a bbb w ~ bbb e w` from `g_cde` of the TriStar `cde` and the far pairs -/
theorem glue_abe_of_cde
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri a b (tri b b w)) (tri b b (tri b e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cde) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w)))))

/-- the clause `e bbb w ~ bbb a w` from `g_edc` of the TriStar `cde` and the far pairs -/
theorem glue_eba_of_cde
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri e b (tri b b w)) (tri b b (tri b a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_edc) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `a eee w ~ eee b w` from `g_ced` of the TriStar `cde` and the far pairs -/
theorem glue_aeb_of_cde
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri a e (tri e e w)) (tri e e (tri e b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ced) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `b eee w ~ eee a w` from `g_dec` of the TriStar `cde` and the far pairs -/
theorem glue_bea_of_cde
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri b e (tri e e w)) (tri e e (tri e a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dec) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.refl meet nest pullF e) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF e) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `d aaa w ~ aaa f w` from `g_dce` of the TriStar `cde` and the far pairs -/
theorem glue_daf_of_cde
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri d a (tri a a w)) (tri a a (tri a f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dce) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) hef (Base6.refl meet nest pullF w)))))

/-- the clause `f aaa w ~ aaa d w` from `g_ecd` of the TriStar `cde` and the far pairs -/
theorem glue_fad_of_cde
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri f a (tri a a w)) (tri a a (tri a d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ecd) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w)))))

/-- the clause `a ddd w ~ ddd f w` from `g_cde` of the TriStar `cde` and the far pairs -/
theorem glue_adf_of_cde
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri a d (tri d d w)) (tri d d (tri d f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cde) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) hef (Base6.refl meet nest pullF w)))))

/-- the clause `f ddd w ~ ddd a w` from `g_edc` of the TriStar `cde` and the far pairs -/
theorem glue_fda_of_cde
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri f d (tri d d w)) (tri d d (tri d a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_edc) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF d) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `a fff w ~ fff d w` from `g_ced` of the TriStar `cde` and the far pairs -/
theorem glue_afd_of_cde
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri a f (tri f f w)) (tri f f (tri f d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ced) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF d) (Base6.refl meet nest pullF w)))))

/-- the clause `d fff w ~ fff a w` from `g_dec` of the TriStar `cde` and the far pairs -/
theorem glue_dfa_of_cde
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri d f (tri f f w)) (tri f f (tri f a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF d) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dec) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `b ccc w ~ ccc f w` from `g_dce` of the TriStar `cde` and the far pairs -/
theorem glue_bcf_of_cde
    (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri b c (tri c c w)) (tri c c (tri c f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dce) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) hef (Base6.refl meet nest pullF w)))))

/-- the clause `f ccc w ~ ccc b w` from `g_ecd` of the TriStar `cde` and the far pairs -/
theorem glue_fcb_of_cde
    (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri f c (tri c c w)) (tri c c (tri c b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ecd) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `c bbb w ~ bbb f w` from `g_cde` of the TriStar `cde` and the far pairs -/
theorem glue_cbf_of_cde
    (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri c b (tri b b w)) (tri b b (tri b f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cde) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) hef (Base6.refl meet nest pullF w)))))

/-- the clause `f bbb w ~ bbb c w` from `g_edc` of the TriStar `cde` and the far pairs -/
theorem glue_fbc_of_cde
    (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri f b (tri b b w)) (tri b b (tri b c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) hbd (cong3 carry pullF pullB meet nest hbd hbd (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_edc) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w)))))

/-- the clause `c fff w ~ fff b w` from `g_ced` of the TriStar `cde` and the far pairs -/
theorem glue_cfb_of_cde
    (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri c f (tri f f w)) (tri f f (tri f b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_ced) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w)))))

/-- the clause `b fff w ~ fff c w` from `g_dec` of the TriStar `cde` and the far pairs -/
theorem glue_bfc_of_cde
    (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri b f (tri f f w)) (tri f f (tri f c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hbd (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_dec) w) (cong3 carry pullF pullB meet nest hef hef (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w)))))

/-- the clause `b aaa w ~ aaa e w` from `g_bcf` of the TriStar `cbf` and the far pairs -/
theorem glue_bae_of_cbf
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri b a (tri a a w)) (tri a a (tri a e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bcf) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e aaa w ~ aaa b w` from `g_fcb` of the TriStar `cbf` and the far pairs -/
theorem glue_eab_of_cbf
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri e a (tri a a w)) (tri a a (tri a b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fcb) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w)))))

/-- the clause `a bbb w ~ bbb e w` from `g_cbf` of the TriStar `cbf` and the far pairs -/
theorem glue_abe_of_cbf
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri a b (tri b b w)) (tri b b (tri b e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cbf) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e bbb w ~ bbb a w` from `g_fbc` of the TriStar `cbf` and the far pairs -/
theorem glue_eba_of_cbf
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri e b (tri b b w)) (tri b b (tri b a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fbc) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF b) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `a eee w ~ eee b w` from `g_cfb` of the TriStar `cbf` and the far pairs -/
theorem glue_aeb_of_cbf
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri a e (tri e e w)) (tri e e (tri e b w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cfb) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF b) (Base6.refl meet nest pullF w)))))

/-- the clause `b eee w ~ eee a w` from `g_bfc` of the TriStar `cbf` and the far pairs -/
theorem glue_bea_of_cbf
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (hac : K a c)
    (hef : K e f)
    (w : Word) :
    K (tri b e (tri e e w)) (tri e e (tri e a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF b) hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bfc) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `d aaa w ~ aaa f w` from `g_bcf` of the TriStar `cbf` and the far pairs -/
theorem glue_daf_of_cbf
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri d a (tri a a w)) (tri a a (tri a f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bcf) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w)))))

/-- the clause `f aaa w ~ aaa d w` from `g_fcb` of the TriStar `cbf` and the far pairs -/
theorem glue_fad_of_cbf
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri f a (tri a a w)) (tri a a (tri a d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) hac (cong3 carry pullF pullB meet nest hac hac (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fcb) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) (Base6.symm meet nest pullF hac) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hac) hbd (Base6.refl meet nest pullF w)))))

/-- the clause `a ddd w ~ ddd f w` from `g_cbf` of the TriStar `cbf` and the far pairs -/
theorem glue_adf_of_cbf
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri a d (tri d d w)) (tri d d (tri d f w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cbf) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w)))))

/-- the clause `f ddd w ~ ddd a w` from `g_fbc` of the TriStar `cbf` and the far pairs -/
theorem glue_fda_of_cbf
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri f d (tri d d w)) (tri d d (tri d a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fbc) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `a fff w ~ fff d w` from `g_cfb` of the TriStar `cbf` and the far pairs -/
theorem glue_afd_of_cbf
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri a f (tri f f w)) (tri f f (tri f d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hac (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cfb) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) hbd (Base6.refl meet nest pullF w)))))

/-- the clause `d fff w ~ fff a w` from `g_bfc` of the TriStar `cbf` and the far pairs -/
theorem glue_dfa_of_cbf
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (hac : K a c)
    (hbd : K b d)
    (w : Word) :
    K (tri d f (tri f f w)) (tri f f (tri f a w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bfc) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.refl meet nest pullF f) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF f) (Base6.symm meet nest pullF hac) (Base6.refl meet nest pullF w)))))

/-- the clause `d ccc w ~ ccc e w` from `g_bcf` of the TriStar `cbf` and the far pairs -/
theorem glue_dce_of_cbf
    (g_bcf : K (tri b c (tri c c c)) (tri c c (tri c f c)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri d c (tri c c w)) (tri c c (tri c e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bcf) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e ccc w ~ ccc d w` from `g_fcb` of the TriStar `cbf` and the far pairs -/
theorem glue_ecd_of_cbf
    (g_fcb : K (tri f c (tri c c c)) (tri c c (tri c b c)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri e c (tri c c w)) (tri c c (tri c d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fcb) w) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF c) (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) hbd (Base6.refl meet nest pullF w)))))

/-- the clause `c ddd w ~ ddd e w` from `g_cbf` of the TriStar `cbf` and the far pairs -/
theorem glue_cde_of_cbf
    (g_cbf : K (tri c b (tri b b b)) (tri b b (tri b f b)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri c d (tri d d w)) (tri d d (tri d e w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cbf) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF w)))))

/-- the clause `e ddd w ~ ddd c w` from `g_fbc` of the TriStar `cbf` and the far pairs -/
theorem glue_edc_of_cbf
    (g_fbc : K (tri f b (tri b b b)) (tri b b (tri b c b)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri e d (tri d d w)) (tri d d (tri d c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest hef (Base6.symm meet nest pullF hbd) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) (Base6.symm meet nest pullF hbd) (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_fbc) w) (cong3 carry pullF pullB meet nest hbd hbd (cong3 carry pullF pullB meet nest hbd (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w)))))

/-- the clause `c eee w ~ eee d w` from `g_cfb` of the TriStar `cbf` and the far pairs -/
theorem glue_ced_of_cbf
    (g_cfb : K (tri c f (tri f f f)) (tri f f (tri f b f)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri c e (tri e e w)) (tri e e (tri e d w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.refl meet nest pullF c) hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_cfb) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) hbd (Base6.refl meet nest pullF w)))))

/-- the clause `d eee w ~ eee c w` from `g_bfc` of the TriStar `cbf` and the far pairs -/
theorem glue_dec_of_cbf
    (g_bfc : K (tri b f (tri f f f)) (tri f f (tri f c f)))
    (hbd : K b d)
    (hef : K e f)
    (w : Word) :
    K (tri d e (tri e e w)) (tri e e (tri e c w)) :=
  (Base6.trans meet nest pullF (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hbd) hef (cong3 carry pullF pullB meet nest hef hef (Base6.refl meet nest pullF w))) (Base6.trans meet nest pullF ((Base6.exch_of carry pullF pullB meet nest g_bfc) w) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.symm meet nest pullF hef) (cong3 carry pullF pullB meet nest (Base6.symm meet nest pullF hef) (Base6.refl meet nest pullF c) (Base6.refl meet nest pullF w)))))

end Five

/-! The other placement: one load on each vertex, `p`, `q`, `r`, `s`, on the TriStars `p q r`, `p q s`, `p r s`,
`q r s`. The clause of a TriStar at its load `l`, with `m` another load and `n` the third, is the premise
`v_mln`. Two TriStars share two loads; their clauses at one of them, with the other, tie their third loads.
Each theorem takes the two clauses it uses as binders: a derived rule over the five lines that name no letter. -/
section Vertices
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest
variable {p q r s : Word}

/-- `p ~ q`: the TriStars `prs` and `qrs` share the loads `r`, `s`; their clauses at `r` with `s`
have one left side, so `[r r [r p r]] ~ [r r [r q r]]`, then the front and the middle cancellation -/
theorem vert_pq_at_r
    (v_srp : K (tri s r (tri r r r)) (tri r r (tri r p r)))
    (v_srq : K (tri s r (tri r r r)) (tri r r (tri r q r))) :
    K p q :=
  cancel_2 carry pullF pullB meet nest r r p q (pullF r r _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_srp) v_srq))

/-- `p ~ q`: the TriStars `prs` and `qrs` share the loads `s`, `r`; their clauses at `s` with `r`
have one left side, so `[s s [s p s]] ~ [s s [s q s]]`, then the front and the middle cancellation -/
theorem vert_pq_at_s
    (v_rsp : K (tri r s (tri s s s)) (tri s s (tri s p s)))
    (v_rsq : K (tri r s (tri s s s)) (tri s s (tri s q s))) :
    K p q :=
  cancel_2 carry pullF pullB meet nest s s p q (pullF s s _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_rsp) v_rsq))

/-- `p ~ r`: the TriStars `pqs` and `qrs` share the loads `q`, `s`; their clauses at `q` with `s`
have one left side, so `[q q [q p q]] ~ [q q [q r q]]`, then the front and the middle cancellation -/
theorem vert_pr_at_q
    (v_sqp : K (tri s q (tri q q q)) (tri q q (tri q p q)))
    (v_sqr : K (tri s q (tri q q q)) (tri q q (tri q r q))) :
    K p r :=
  cancel_2 carry pullF pullB meet nest q q p r (pullF q q _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_sqp) v_sqr))

/-- `p ~ r`: the TriStars `pqs` and `qrs` share the loads `s`, `q`; their clauses at `s` with `q`
have one left side, so `[s s [s p s]] ~ [s s [s r s]]`, then the front and the middle cancellation -/
theorem vert_pr_at_s
    (v_qsp : K (tri q s (tri s s s)) (tri s s (tri s p s)))
    (v_qsr : K (tri q s (tri s s s)) (tri s s (tri s r s))) :
    K p r :=
  cancel_2 carry pullF pullB meet nest s s p r (pullF s s _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_qsp) v_qsr))

/-- `p ~ s`: the TriStars `pqr` and `qrs` share the loads `q`, `r`; their clauses at `q` with `r`
have one left side, so `[q q [q p q]] ~ [q q [q s q]]`, then the front and the middle cancellation -/
theorem vert_ps_at_q
    (v_rqp : K (tri r q (tri q q q)) (tri q q (tri q p q)))
    (v_rqs : K (tri r q (tri q q q)) (tri q q (tri q s q))) :
    K p s :=
  cancel_2 carry pullF pullB meet nest q q p s (pullF q q _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_rqp) v_rqs))

/-- `p ~ s`: the TriStars `pqr` and `qrs` share the loads `r`, `q`; their clauses at `r` with `q`
have one left side, so `[r r [r p r]] ~ [r r [r s r]]`, then the front and the middle cancellation -/
theorem vert_ps_at_r
    (v_qrp : K (tri q r (tri r r r)) (tri r r (tri r p r)))
    (v_qrs : K (tri q r (tri r r r)) (tri r r (tri r s r))) :
    K p s :=
  cancel_2 carry pullF pullB meet nest r r p s (pullF r r _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_qrp) v_qrs))

/-- `q ~ r`: the TriStars `pqs` and `prs` share the loads `p`, `s`; their clauses at `p` with `s`
have one left side, so `[p p [p q p]] ~ [p p [p r p]]`, then the front and the middle cancellation -/
theorem vert_qr_at_p
    (v_spq : K (tri s p (tri p p p)) (tri p p (tri p q p)))
    (v_spr : K (tri s p (tri p p p)) (tri p p (tri p r p))) :
    K q r :=
  cancel_2 carry pullF pullB meet nest p p q r (pullF p p _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_spq) v_spr))

/-- `q ~ r`: the TriStars `pqs` and `prs` share the loads `s`, `p`; their clauses at `s` with `p`
have one left side, so `[s s [s q s]] ~ [s s [s r s]]`, then the front and the middle cancellation -/
theorem vert_qr_at_s
    (v_psq : K (tri p s (tri s s s)) (tri s s (tri s q s)))
    (v_psr : K (tri p s (tri s s s)) (tri s s (tri s r s))) :
    K q r :=
  cancel_2 carry pullF pullB meet nest s s q r (pullF s s _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_psq) v_psr))

/-- `q ~ s`: the TriStars `pqr` and `prs` share the loads `p`, `r`; their clauses at `p` with `r`
have one left side, so `[p p [p q p]] ~ [p p [p s p]]`, then the front and the middle cancellation -/
theorem vert_qs_at_p
    (v_rpq : K (tri r p (tri p p p)) (tri p p (tri p q p)))
    (v_rps : K (tri r p (tri p p p)) (tri p p (tri p s p))) :
    K q s :=
  cancel_2 carry pullF pullB meet nest p p q s (pullF p p _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_rpq) v_rps))

/-- `q ~ s`: the TriStars `pqr` and `prs` share the loads `r`, `p`; their clauses at `r` with `p`
have one left side, so `[r r [r q r]] ~ [r r [r s r]]`, then the front and the middle cancellation -/
theorem vert_qs_at_r
    (v_prq : K (tri p r (tri r r r)) (tri r r (tri r q r)))
    (v_prs : K (tri p r (tri r r r)) (tri r r (tri r s r))) :
    K q s :=
  cancel_2 carry pullF pullB meet nest r r q s (pullF r r _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_prq) v_prs))

/-- `r ~ s`: the TriStars `pqr` and `pqs` share the loads `p`, `q`; their clauses at `p` with `q`
have one left side, so `[p p [p r p]] ~ [p p [p s p]]`, then the front and the middle cancellation -/
theorem vert_rs_at_p
    (v_qpr : K (tri q p (tri p p p)) (tri p p (tri p r p)))
    (v_qps : K (tri q p (tri p p p)) (tri p p (tri p s p))) :
    K r s :=
  cancel_2 carry pullF pullB meet nest p p r s (pullF p p _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_qpr) v_qps))

/-- `r ~ s`: the TriStars `pqr` and `pqs` share the loads `q`, `p`; their clauses at `q` with `p`
have one left side, so `[q q [q r q]] ~ [q q [q s q]]`, then the front and the middle cancellation -/
theorem vert_rs_at_q
    (v_pqr : K (tri p q (tri q q q)) (tri q q (tri q r q)))
    (v_pqs : K (tri p q (tri q q q)) (tri q q (tri q s q))) :
    K r s :=
  cancel_2 carry pullF pullB meet nest q q r s (pullF q q _ _ (Base6.trans meet nest pullF (Base6.symm meet nest pullF v_pqr) v_pqs))

end Vertices

section Letters
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest

/-- `sq_ab` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_ab_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  (sq_ab carry pullF pullB meet nest eBTF eBFT eTBF W)

/-- `sq_ab` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube -/
theorem sq_ab_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  (sq_ab carry pullF pullB meet nest (ThmEN.cube_eBTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri T T T)) (ThmEN.cube_eBFT carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri F F F)) (ThmEN.cube_eTBF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri B B B)) W)

/-- `sq_ae` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_ae_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  (sq_ae carry pullF pullB meet nest eFTB eTFB eFBT W)

/-- `sq_ae` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem sq_ae_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest W)

/-- `sq_be` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_be_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  (sq_be carry pullF pullB meet nest eFTB eTFB eTBF W)

/-- `sq_be` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem sq_be_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest W)

/-- `sq_ad` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_ad_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  (sq_ad carry pullF pullB meet nest eBTF eBFT eTBF W)

/-- `sq_ad` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes`, the same statement) -/
theorem sq_ad_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  (sq_ab_cubes carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest W)

/-- `sq_af` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_af_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  (sq_af carry pullF pullB meet nest eFTB eTFB eFBT W)

/-- `sq_af` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem sq_af_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest W)

/-- `sq_df` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_df_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  (sq_df carry pullF pullB meet nest eFTB eTFB eTBF W)

/-- `sq_df` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem sq_df_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest W)

/-- `sq_cd` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_cd_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  (sq_cd carry pullF pullB meet nest eBTF eBFT eTBF W)

/-- `sq_cd` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes`, the same statement) -/
theorem sq_cd_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  (sq_ab_cubes carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest W)

/-- `sq_ce` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_ce_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  (sq_ce carry pullF pullB meet nest eFTB eTFB eFBT W)

/-- `sq_ce` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem sq_ce_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest W)

/-- `sq_de` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_de_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  (sq_de carry pullF pullB meet nest eFTB eTFB eTBF W)

/-- `sq_de` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem sq_de_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest W)

/-- `sq_cb` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_cb_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
  (sq_cb carry pullF pullB meet nest eBTF eBFT eTBF W)

/-- `sq_cb` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes`, the same statement) -/
theorem sq_cb_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) :=
  (sq_ab_cubes carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest W)

/-- `sq_cf` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_cf_letters (W : Word) :
    K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
  (sq_cf carry pullF pullB meet nest eFTB eTFB eFBT W)

/-- `sq_cf` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem sq_cf_cubes (W : Word) :
    K (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri T T T) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest W)

/-- `sq_bf` at the letters: a = c = x, b = d = y, e = f = z -/
theorem sq_bf_letters (W : Word) :
    K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
  (sq_bf carry pullF pullB meet nest eFTB eTFB eTBF W)

/-- `sq_bf` at the cubes: a = c = x, b = d = y, e = f = z, each word its cube (`sq_ab_cubes` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem sq_bf_cubes (W : Word) :
    K (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri F F F) W))) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri B B B) W))) :=
  (sq_ab_cubes carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest W)

end Letters

end Tetra
end Tristar3

#print axioms Tristar3.Tetra.cancel_2
#print axioms Tristar3.Tetra.cong3
#print axioms Tristar3.Tetra.bond4_caaa_b
#print axioms Tristar3.Tetra.bond_caaa_b
#print axioms Tristar3.Tetra.bond4_caaa_d
#print axioms Tristar3.Tetra.bond_caaa_d
#print axioms Tristar3.Tetra.bond4_caaa_e
#print axioms Tristar3.Tetra.bond_caaa_e
#print axioms Tristar3.Tetra.bond4_caaa_f
#print axioms Tristar3.Tetra.bond_caaa_f
#print axioms Tristar3.Tetra.bond4_accc_b
#print axioms Tristar3.Tetra.bond_accc_b
#print axioms Tristar3.Tetra.bond4_accc_d
#print axioms Tristar3.Tetra.bond_accc_d
#print axioms Tristar3.Tetra.bond4_accc_e
#print axioms Tristar3.Tetra.bond_accc_e
#print axioms Tristar3.Tetra.bond4_accc_f
#print axioms Tristar3.Tetra.bond_accc_f
#print axioms Tristar3.Tetra.bond4_dbbb_a
#print axioms Tristar3.Tetra.bond_dbbb_a
#print axioms Tristar3.Tetra.bond4_dbbb_c
#print axioms Tristar3.Tetra.bond_dbbb_c
#print axioms Tristar3.Tetra.bond4_dbbb_e
#print axioms Tristar3.Tetra.bond_dbbb_e
#print axioms Tristar3.Tetra.bond4_dbbb_f
#print axioms Tristar3.Tetra.bond_dbbb_f
#print axioms Tristar3.Tetra.bond4_bddd_a
#print axioms Tristar3.Tetra.bond_bddd_a
#print axioms Tristar3.Tetra.bond4_bddd_c
#print axioms Tristar3.Tetra.bond_bddd_c
#print axioms Tristar3.Tetra.bond4_bddd_e
#print axioms Tristar3.Tetra.bond_bddd_e
#print axioms Tristar3.Tetra.bond4_bddd_f
#print axioms Tristar3.Tetra.bond_bddd_f
#print axioms Tristar3.Tetra.bond4_feee_a
#print axioms Tristar3.Tetra.bond_feee_a
#print axioms Tristar3.Tetra.bond4_feee_b
#print axioms Tristar3.Tetra.bond_feee_b
#print axioms Tristar3.Tetra.bond4_feee_c
#print axioms Tristar3.Tetra.bond_feee_c
#print axioms Tristar3.Tetra.bond4_feee_d
#print axioms Tristar3.Tetra.bond_feee_d
#print axioms Tristar3.Tetra.bond4_efff_a
#print axioms Tristar3.Tetra.bond_efff_a
#print axioms Tristar3.Tetra.bond4_efff_b
#print axioms Tristar3.Tetra.bond_efff_b
#print axioms Tristar3.Tetra.bond4_efff_c
#print axioms Tristar3.Tetra.bond_efff_c
#print axioms Tristar3.Tetra.bond4_efff_d
#print axioms Tristar3.Tetra.bond_efff_d
#print axioms Tristar3.Tetra.sq_ab
#print axioms Tristar3.Tetra.sq_ae
#print axioms Tristar3.Tetra.sq_be
#print axioms Tristar3.Tetra.sq_ad
#print axioms Tristar3.Tetra.sq_af
#print axioms Tristar3.Tetra.sq_df
#print axioms Tristar3.Tetra.sq_cd
#print axioms Tristar3.Tetra.sq_ce
#print axioms Tristar3.Tetra.sq_de
#print axioms Tristar3.Tetra.sq_cb
#print axioms Tristar3.Tetra.sq_cf
#print axioms Tristar3.Tetra.sq_bf
#print axioms Tristar3.Tetra.sqfar_ac
#print axioms Tristar3.Tetra.sqfar_bd
#print axioms Tristar3.Tetra.sqfar_ef
#print axioms Tristar3.Tetra.glue_daf_of_abe
#print axioms Tristar3.Tetra.glue_fad_of_abe
#print axioms Tristar3.Tetra.glue_adf_of_abe
#print axioms Tristar3.Tetra.glue_fda_of_abe
#print axioms Tristar3.Tetra.glue_afd_of_abe
#print axioms Tristar3.Tetra.glue_dfa_of_abe
#print axioms Tristar3.Tetra.glue_dce_of_abe
#print axioms Tristar3.Tetra.glue_ecd_of_abe
#print axioms Tristar3.Tetra.glue_cde_of_abe
#print axioms Tristar3.Tetra.glue_edc_of_abe
#print axioms Tristar3.Tetra.glue_ced_of_abe
#print axioms Tristar3.Tetra.glue_dec_of_abe
#print axioms Tristar3.Tetra.glue_bcf_of_abe
#print axioms Tristar3.Tetra.glue_fcb_of_abe
#print axioms Tristar3.Tetra.glue_cbf_of_abe
#print axioms Tristar3.Tetra.glue_fbc_of_abe
#print axioms Tristar3.Tetra.glue_cfb_of_abe
#print axioms Tristar3.Tetra.glue_bfc_of_abe
#print axioms Tristar3.Tetra.glue_bae_of_adf
#print axioms Tristar3.Tetra.glue_eab_of_adf
#print axioms Tristar3.Tetra.glue_abe_of_adf
#print axioms Tristar3.Tetra.glue_eba_of_adf
#print axioms Tristar3.Tetra.glue_aeb_of_adf
#print axioms Tristar3.Tetra.glue_bea_of_adf
#print axioms Tristar3.Tetra.glue_dce_of_adf
#print axioms Tristar3.Tetra.glue_ecd_of_adf
#print axioms Tristar3.Tetra.glue_cde_of_adf
#print axioms Tristar3.Tetra.glue_edc_of_adf
#print axioms Tristar3.Tetra.glue_ced_of_adf
#print axioms Tristar3.Tetra.glue_dec_of_adf
#print axioms Tristar3.Tetra.glue_bcf_of_adf
#print axioms Tristar3.Tetra.glue_fcb_of_adf
#print axioms Tristar3.Tetra.glue_cbf_of_adf
#print axioms Tristar3.Tetra.glue_fbc_of_adf
#print axioms Tristar3.Tetra.glue_cfb_of_adf
#print axioms Tristar3.Tetra.glue_bfc_of_adf
#print axioms Tristar3.Tetra.glue_bae_of_cde
#print axioms Tristar3.Tetra.glue_eab_of_cde
#print axioms Tristar3.Tetra.glue_abe_of_cde
#print axioms Tristar3.Tetra.glue_eba_of_cde
#print axioms Tristar3.Tetra.glue_aeb_of_cde
#print axioms Tristar3.Tetra.glue_bea_of_cde
#print axioms Tristar3.Tetra.glue_daf_of_cde
#print axioms Tristar3.Tetra.glue_fad_of_cde
#print axioms Tristar3.Tetra.glue_adf_of_cde
#print axioms Tristar3.Tetra.glue_fda_of_cde
#print axioms Tristar3.Tetra.glue_afd_of_cde
#print axioms Tristar3.Tetra.glue_dfa_of_cde
#print axioms Tristar3.Tetra.glue_bcf_of_cde
#print axioms Tristar3.Tetra.glue_fcb_of_cde
#print axioms Tristar3.Tetra.glue_cbf_of_cde
#print axioms Tristar3.Tetra.glue_fbc_of_cde
#print axioms Tristar3.Tetra.glue_cfb_of_cde
#print axioms Tristar3.Tetra.glue_bfc_of_cde
#print axioms Tristar3.Tetra.glue_bae_of_cbf
#print axioms Tristar3.Tetra.glue_eab_of_cbf
#print axioms Tristar3.Tetra.glue_abe_of_cbf
#print axioms Tristar3.Tetra.glue_eba_of_cbf
#print axioms Tristar3.Tetra.glue_aeb_of_cbf
#print axioms Tristar3.Tetra.glue_bea_of_cbf
#print axioms Tristar3.Tetra.glue_daf_of_cbf
#print axioms Tristar3.Tetra.glue_fad_of_cbf
#print axioms Tristar3.Tetra.glue_adf_of_cbf
#print axioms Tristar3.Tetra.glue_fda_of_cbf
#print axioms Tristar3.Tetra.glue_afd_of_cbf
#print axioms Tristar3.Tetra.glue_dfa_of_cbf
#print axioms Tristar3.Tetra.glue_dce_of_cbf
#print axioms Tristar3.Tetra.glue_ecd_of_cbf
#print axioms Tristar3.Tetra.glue_cde_of_cbf
#print axioms Tristar3.Tetra.glue_edc_of_cbf
#print axioms Tristar3.Tetra.glue_ced_of_cbf
#print axioms Tristar3.Tetra.glue_dec_of_cbf
#print axioms Tristar3.Tetra.vert_pq_at_r
#print axioms Tristar3.Tetra.vert_pq_at_s
#print axioms Tristar3.Tetra.vert_pr_at_q
#print axioms Tristar3.Tetra.vert_pr_at_s
#print axioms Tristar3.Tetra.vert_ps_at_q
#print axioms Tristar3.Tetra.vert_ps_at_r
#print axioms Tristar3.Tetra.vert_qr_at_p
#print axioms Tristar3.Tetra.vert_qr_at_s
#print axioms Tristar3.Tetra.vert_qs_at_p
#print axioms Tristar3.Tetra.vert_qs_at_r
#print axioms Tristar3.Tetra.vert_rs_at_p
#print axioms Tristar3.Tetra.vert_rs_at_q
#print axioms Tristar3.Tetra.sq_ab_letters
#print axioms Tristar3.Tetra.sq_ab_cubes
#print axioms Tristar3.Tetra.sq_ae_letters
#print axioms Tristar3.Tetra.sq_ae_cubes
#print axioms Tristar3.Tetra.sq_be_letters
#print axioms Tristar3.Tetra.sq_be_cubes
#print axioms Tristar3.Tetra.sq_ad_letters
#print axioms Tristar3.Tetra.sq_ad_cubes
#print axioms Tristar3.Tetra.sq_af_letters
#print axioms Tristar3.Tetra.sq_af_cubes
#print axioms Tristar3.Tetra.sq_df_letters
#print axioms Tristar3.Tetra.sq_df_cubes
#print axioms Tristar3.Tetra.sq_cd_letters
#print axioms Tristar3.Tetra.sq_cd_cubes
#print axioms Tristar3.Tetra.sq_ce_letters
#print axioms Tristar3.Tetra.sq_ce_cubes
#print axioms Tristar3.Tetra.sq_de_letters
#print axioms Tristar3.Tetra.sq_de_cubes
#print axioms Tristar3.Tetra.sq_cb_letters
#print axioms Tristar3.Tetra.sq_cb_cubes
#print axioms Tristar3.Tetra.sq_cf_letters
#print axioms Tristar3.Tetra.sq_cf_cubes
#print axioms Tristar3.Tetra.sq_bf_letters
#print axioms Tristar3.Tetra.sq_bf_cubes
