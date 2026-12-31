module

prelude
public import Base6
public import SpineSix
public import SpineShift
public import SpineTurns

/-! The congruence of E, `z x^3 z ~ y z x z y`, and the commutations it is equivalent to. Modulo the lap, the words
`a = x^2 y^4`, `b = x^2 z^4`, `c = x^4 y^2` and `d = x^4 z^2` are a free basis of the layer. Over the eleven lines the
congruence gives that any two of them commute (`layer_comm_*`), and the commutation of `b` and `c` alone gives it back
(`layer_of_comm_bc`, `layer_of_comm`). It gives itself at the letters renamed (`layer_at_*`) and is given by each of these five readings
(`layer_from_*`). It gives that the cubes of twelve words are powers of `x` (`layer_cube1` to `layer_cube12`), and is given
by two of these cubes (`layer_of_cubes`).

Every one of these has a tie of written words as its premise, so each is a derived rule. A derivation is one chain. Its
words stand in the brackets of its statement, `[a b [c d [...]]]`, and each step applies one rule at one place and leaves
every other letter as it stands: an exchange `p q^3 ~ q^3 r`, a lap `p^6 ~ q^6`, or the premise. Where a chain needs
letters in front of its two words, they are the same in front of both and are pulled off at the end. The letters `T`,
`F`, `B` are the `x`, `y`, `z` of the comments. The first section, over the five lines that name no letter, reads a tie
of two rows at a place of a longer row. -/

set_option linter.unusedSectionVars false

@[expose] public section

namespace Tristar3
namespace LayerRules

section Places
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest

/-! ### A tie of two rows read at a place of a longer row -/

/-- a tie of two words of five letters holds in front of two words -/
theorem row5 {a b c d e a' b' c' d' e' : Word} (h : K (tri a b (tri c d e)) (tri a' b' (tri c' d' e'))) (y V : Word) :
    K (tri a b (tri c d (tri e y V))) (tri a' b' (tri c' d' (tri e' y V))) :=
  have g : ∀ p q r s t : Word, K (tri (tri p q (tri r s t)) y V) (tri p q (tri r s (tri t y V))) := fun p q r s t =>
    Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest p q (tri r s t) y V)
      (Base6.c3_of carry pullF pullB meet nest _ _ p q (Base6.glue_of carry pullF pullB meet nest r s t y V))
  Base6.trans meet nest pullF (Base6.symm meet nest pullF (g a b c d e))
    (Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ y V h) (g a' b' c' d' e'))

/-- a tie of two words of five letters holds behind one word and in front of one -/
theorem in5 {a b c d e a' b' c' d' e' : Word} (h : K (tri a b (tri c d e)) (tri a' b' (tri c' d' e'))) (x V : Word) :
    K (tri x a (tri b c (tri d e V))) (tri x a' (tri b' c' (tri d' e' V))) :=
  have g : ∀ p q r s t : Word, K (tri x (tri p q (tri r s t)) V) (tri x p (tri q r (tri s t V))) := fun p q r s t =>
    Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest x p q (tri r s t) V)
      (Base6.c3_of carry pullF pullB meet nest _ _ x p (Base6.n23 carry pullF pullB meet nest q r s t V))
  Base6.trans meet nest pullF (Base6.symm meet nest pullF (g a b c d e))
    (Base6.trans meet nest pullF (carry _ _ x V h) (g a' b' c' d' e'))

/-- a tie of two words of seven letters holds behind one word and in front of one -/
theorem in7 {a b c d e f g a' b' c' d' e' f' g' : Word}
    (h : K (tri a b (tri c d (tri e f g))) (tri a' b' (tri c' d' (tri e' f' g')))) (x V : Word) :
    K (tri x a (tri b c (tri d e (tri f g V)))) (tri x a' (tri b' c' (tri d' e' (tri f' g' V)))) :=
  have k : ∀ p q r s t u v : Word, K (tri x (tri p q (tri r s (tri t u v))) V) (tri x p (tri q r (tri s t (tri u v V)))) :=
    fun p q r s t u v => Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest x p q (tri r s (tri t u v)) V)
      (Base6.c3_of carry pullF pullB meet nest _ _ x p (Base6.trans meet nest pullF
        (Base6.n23 carry pullF pullB meet nest q r s (tri t u v) V)
        (Base6.c3_of carry pullF pullB meet nest _ _ q r (Base6.n23 carry pullF pullB meet nest s t u v V))))
  Base6.trans meet nest pullF (Base6.symm meet nest pullF (k a b c d e f g))
    (Base6.trans meet nest pullF (carry _ _ x V h) (k a' b' c' d' e' f' g'))

/-- a tie of two rows of four words in front of one word holds behind every word -/
theorem end4 {p1 p2 p3 p4 q1 q2 q3 q4 t : Word} (h : K (tri p1 p2 (tri p3 p4 t)) (tri q1 q2 (tri q3 q4 t))) (x : Word) :
    K (tri x p1 (tri p2 p3 p4)) (tri x q1 (tri q2 q3 q4)) :=
  Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest x p1 p2 p3 p4))
    (Base6.trans meet nest pullF (Spine.Six.flip4FB carry pullF pullB meet nest h x)
      (Base6.glue_of carry pullF pullB meet nest x q1 q2 q3 q4))

/-- a tie of two rows of six words in front of one word holds behind every word -/
theorem end6 {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 t : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 t))) (tri q1 q2 (tri q3 q4 (tri q5 q6 t)))) (x : Word) :
    K (tri x p1 (tri p2 p3 (tri p4 p5 p6))) (tri x q1 (tri q2 q3 (tri q4 q5 q6))) :=
  have g : ∀ a b c d e f : Word, K (tri (tri (tri x a b) c d) e f) (tri x a (tri b c (tri d e f))) :=
    fun a b c d e f => Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest (tri x a b) c d e f)
      (Base6.glue_of carry pullF pullB meet nest x a b c (tri d e f))
  Base6.trans meet nest pullF (Base6.symm meet nest pullF (g p1 p2 p3 p4 p5 p6))
    (Base6.trans meet nest pullF (Spine.Six.flip6FB carry pullF pullB meet nest h x) (g q1 q2 q3 q4 q5 q6))

/-- a row of 18 words tied in front of one word is tied in front of every word: the first words glued until twelve are
left -/
theorem tail18 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12
  q13 q14 q15 q16 q17 q18 t : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 (tri p13 p14 (tri p15 p16 (tri p17 p18 t)))))))))
      (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 (tri q13 q14 (tri q15 q16 (tri q17 q18 t)))))))))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 (tri p13 p14 (tri p15 p16 (tri p17 p18 w)))))))))
      (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 (tri q13 q14 (tri q15 q16 (tri q17 q18 w))))))))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Spine.Shift.tail12 carry pullF pullB meet nest (Base6.trans meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)
    (Base6.trans meet nest pullF h (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _
    _)))))))) w) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet
    nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.glue_of carry pullF pullB meet nest _ _ _
    _ _)))))))

/-- a row of 24 words tied in front of one word is tied in front of every word: the first words glued until twelve are
left -/
theorem tail24 {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 q1 q2 q3 q4 q5
  q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23 q24 t : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 (tri p13 p14 (tri p15 p16 (tri p17 p18 (tri p19 p20 (tri p21 p22 (tri p23 p24 t))))))))))))
      (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 (tri q13 q14 (tri q15 q16 (tri q17 q18 (tri q19 q20 (tri q21 q22 (tri q23 q24 t))))))))))))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 (tri p7 p8 (tri p9 p10 (tri p11 p12 (tri p13 p14 (tri p15 p16 (tri p17 p18 (tri p19 p20 (tri p21 p22 (tri p23 p24 w))))))))))))
      (tri q1 q2 (tri q3 q4 (tri q5 q6 (tri q7 q8 (tri q9 q10 (tri q11 q12 (tri q13 q14 (tri q15 q16 (tri q17 q18 (tri q19 q20 (tri q21 q22 (tri q23 q24 w)))))))))))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _))
    (Base6.trans meet nest pullF (Spine.Shift.tail12 carry pullF pullB meet nest (Base6.trans meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)
    (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF h (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)) (Base6.symm meet nest pullF (Base6.glue_of carry pullF
    pullB meet nest _ _ _ _ _)))))))))))))) w) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest
    _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet
    nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry
    pullF pullB meet nest _ _ _ _ _) (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest _ _ _ _
    _) (Base6.glue_of carry pullF pullB meet nest _ _ _ _ _)))))))))))))

end Places
end LayerRules

namespace GroupRules

section Lines
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that `x^2 y^4` and `x^2 z^4` commute -/
theorem layer_comm_ab (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F F (tri F F (tri T T (tri B B (tri B B w))))))
      (tri T T (tri B B (tri B B (tri T T (tri F F (tri F F w)))))) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)) (Base6.trans meet nest
    pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT _)) (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eFBT _ _ _) (Base6.exch_of carry pullF pullB meet nest eFBT _))) (Spine.Six.shift4 carry pullF pullB
    meet nest eFBT _ _ _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _))))))) (Base6.symm meet nest pullF
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _)))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ B T (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)
    (Base6.exch_of carry pullF pullB meet nest eTBF _))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eTBF _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
    eTFB _)) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that `x^2 y^4` and `x^4 y^2` commute; the chain runs behind `y z x^2`, which is pulled
off -/
theorem layer_comm_ac (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F F (tri F F (tri T T (tri T T (tri F F w))))))
      (tri T T (tri T T (tri F F (tri T T (tri F F (tri F F w)))))) :=
  (pullF T T _ _ (pullF F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT
    _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest
    eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.c3_of carry pullF pullB meet nest _ _ F T
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _
    _) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.exch_of carry pullF pullB meet nest eBTF _)))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eTFB _) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBFT _))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (LayerRules.row5 carry
    pullF pullB meet nest h1 _ _)) (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _))))) (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.symm meet nest pullF (Spine.Six.shift4
    carry pullF pullB meet nest eBTF _ _ _)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that `x^2 y^4` and `x^4 z^2` commute; the chain runs behind `y z x^2`, which is pulled
off -/
theorem layer_comm_ad (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F F (tri F F (tri T T (tri T T (tri B B w))))))
      (tri T T (tri T T (tri B B (tri T T (tri F F (tri F F w)))))) :=
  (pullF T T _ _ (pullF F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _) (Base6.exch_of carry pullF
    pullB meet nest eFTB _))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _)
    (Base6.exch_of carry pullF pullB meet nest eFTB _))))) (Base6.symm meet nest pullF (Spine.Centre.lapB carry pullF
    pullB meet nest eFTB eBFT eFBT _)))) (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB T) _ _ _))) (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet
    nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _)))) (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (LayerRules.row5 carry pullF pullB meet nest h1 _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Spine.Centre.lapF (T := B) (F := F)
    (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _)))
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _)))))))) (Base6.trans meet nest pullF
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet
    nest eTBF eTFB eFTB T) _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Spine.Centre.lapB carry pullF
    pullB meet nest eFTB eBFT eFBT _)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that `x^2 z^4` and `x^4 y^2` commute; the chain runs behind `z y x^2`, which is pulled
off -/
theorem layer_comm_bc (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri B B (tri B B (tri T T (tri T T (tri F F w))))))
      (tri T T (tri T T (tri F F (tri T T (tri B B (tri B B w)))))) :=
  (pullF T T _ _ (pullF B F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.shift4 carry
    pullF pullB meet nest eFTB _ _ _) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _)
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Spine.Six.shift4 carry
    pullF pullB meet nest eFBT _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (LayerRules.in5
    carry pullF pullB meet nest h1 _ _)) (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)))))) (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Centre.lapB carry pullF pullB meet
    nest eFTB eBFT eFBT _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest
    _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _))
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eBTF _)))))) (Base6.trans meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB
    carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest
    eFTB eBFT eFBT _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eFTB _ _ _)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _))) (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eBFT _))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF
    pullB meet nest eTBF eTFB eFTB T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Spine.Centre.lapF
    carry pullF pullB meet nest eBTF eBFT eFBT _)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that `x^2 z^4` and `x^4 z^2` commute; the chain runs behind `z y x^2`, which is pulled
off -/
theorem layer_comm_bd (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri B B (tri B B (tri T T (tri T T (tri B B w))))))
      (tri T T (tri T T (tri B B (tri T T (tri B B (tri B B w)))))) :=
  (pullF T T _ _ (pullF B F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _) (Base6.exch_of carry pullF pullB meet nest eBTF _))
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet
    nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _)))) (Base6.symm meet nest pullF
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _)))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eFTB _)))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _
    _)) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ B B (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF (T
    := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB T) _ _ _))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.c3_of carry pullF pullB
    meet nest _ _ T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Spine.Six.shift4 carry pullF
    pullB meet nest eFTB _ _ _)))) (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)) (Base6.trans meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBFT _) (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Spine.Six.shift4 carry pullF pullB
    meet nest eFTB _ _ _))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (LayerRules.row5 carry
    pullF pullB meet nest h1 _ _)) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _
    _)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that `x^4 y^2` and `x^4 z^2` commute; the chain runs behind `y z x^2`, which is pulled
off -/
theorem layer_comm_cd (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri T T (tri F F (tri T T (tri T T (tri B B w))))))
      (tri T T (tri T T (tri B B (tri T T (tri T T (tri F F w)))))) :=
  (pullF T T _ _ (pullF F B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)))) (LayerRules.in5 carry pullF pullB meet nest h1 _ _))
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
    eBTF _)) (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF
    pullB meet nest eFTB eBFT eFBT T) _ _ _)))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet
    nest eFBT _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eFBT _)))))))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (LayerRules.row5 carry pullF pullB meet nest h1 _ _)) (Base6.exch_of
    carry pullF pullB meet nest eBTF _))))))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet
    nest eFBT _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _
    _) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB
    meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet
    nest pullF (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _)))
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))) (Base6.symm meet nest pullF (Spine.Centre.lapB
    carry pullF pullB meet nest eFTB eBFT eFBT _))))) (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT
    _))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `x^2 z^4` commuting with `x^4 y^2` gives the congruence of E; the chain runs behind `x^2 z^5 y^5`, which is pulled
off -/
theorem layer_of_comm_bc (v : Word) (h : K (tri T T (tri B B (tri B B (tri T T (tri T T (tri F F v)))))) (tri T T (tri
  T T (tri F F (tri T T (tri B B (tri B B v))))))) :
    K (tri B T (tri T T B))
      (tri F B (tri T B F)) :=
  (pullF F F _ _ (pullF F F _ _ (pullF B F _ _ (pullF B B _ _ (pullF B B _ _ (pullF T T _ _ (Base6.trans meet nest
    pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _)))))) (Spine.Six.shift4 carry pullF
    pullB meet nest eBTF _ _ _)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _)
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _))
    (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eTBF _))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Shift.shift12 carry pullF
    pullB meet nest (Spine.Shift.tail12 carry pullF pullB meet nest h T) _ _ _)) (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.exch_of carry
    pullF pullB meet nest eFTB _)) (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _)))))) (Base6.trans meet
    nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (LayerRules.end4 carry pullF pullB meet nest eTBF _)))) (Base6.symm meet nest
    pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT
    T) _ _ _)))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _) (Base6.c3_of carry pullF pullB
    meet nest _ _ B B (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _)))) (Base6.symm meet nest pullF
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet
    nest eTBF eTFB eFTB T) _ _ _))))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `x^2 y^4` and `x^2 z^4`, both commuting with `x^4 y^2`, give the congruence of E: `layer_of_comm_bc`, since the
second tie alone gives it -/
theorem layer_of_comm (v : Word) (_h1 : K (tri T T (tri F F (tri F F (tri T T (tri T T (tri F F v)))))) (tri T T (tri
  T T (tri F F (tri T T (tri F F (tri F F v))))))) (h2 : K (tri T T (tri B B (tri B B (tri T T (tri T T (tri F F
  v)))))) (tri T T (tri T T (tri F F (tri T T (tri B B (tri B B v))))))) :
    K (tri B T (tri T T B))
      (tri F B (tri T B F)) :=
  (layer_of_comm_bc carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest v h2)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives `y x^3 y ~ z y x y z`, the same with (x, y, z) read as (x, z, y); the chain runs behind
`x^4`, which is pulled off -/
theorem layer_at_TBF (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri F T (tri T T F))
      (tri B F (tri T F B)) :=
  (pullF T T _ _ (pullF T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (LayerRules.end4 carry pullF pullB
    meet nest eBTF _))))) (Base6.trans meet nest pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _)
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF (LayerRules.end4 carry pullF pullB
    meet nest eFTB _) (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.exch_of carry pullF pullB meet nest
    eBTF _))) (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives `z y^3 z ~ x z y z x`, the same with (x, y, z) read as (y, x, z); the chain runs behind
`z^4`, which is pulled off -/
theorem layer_at_FTB (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri B F (tri F F B))
      (tri T B (tri F B T)) :=
  (pullF B B _ _ (pullF B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
    meet nest eTBF _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eTBF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of
    carry pullF pullB meet nest eTBF _)))))) (LayerRules.in5 carry pullF pullB meet nest h1 _ _)) (Base6.trans meet
    nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ B T (LayerRules.end4 carry pullF pullB meet nest eFBT _)) (Spine.Six.shift4 carry pullF pullB
    meet nest eTBF _ _ _))) (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _)))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives `x y^3 x ~ z x y x z`, the same with (x, y, z) read as (y, z, x); the chain runs behind
`x^3 z^3`, which is pulled off -/
theorem layer_at_FBT (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T F (tri F F T))
      (tri B T (tri F T B)) :=
  (pullF B B _ _ (pullF T B _ _ (pullF T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (LayerRules.end4 carry pullF pullB
    meet nest eBFT _)))) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _))
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ T B (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _) (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (LayerRules.end4 carry pullF pullB meet nest eTFB _)
    (Base6.exch_of carry pullF pullB meet nest eBFT _))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _)))))) (Spine.Six.shift4 carry pullF
    pullB meet nest eBTF _ _ _)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.exch_of
    carry pullF pullB meet nest eFBT _)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives `y z^3 y ~ x y z y x`, the same with (x, y, z) read as (z, x, y); the chain runs behind
`x^3 y^3`, which is pulled off -/
theorem layer_at_BTF (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri F B (tri B B F))
      (tri T F (tri B F T)) :=
  (pullF F F _ _ (pullF T F _ _ (pullF T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T F
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
    (LayerRules.end4 carry pullF pullB meet nest eTBF _))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBFT _))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _)))
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ B F (LayerRules.end4 carry pullF pullB meet nest eFBT
    _)))) (LayerRules.row5 carry pullF pullB meet nest h1 _ _))) (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ T F
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eTBF _))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _
    _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB
    meet nest eTFB _)))))) (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.trans meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives `x z^3 x ~ y x z x y`, the same with (x, y, z) read as (z, y, x); the chain runs behind
`y^4`, which is pulled off -/
theorem layer_at_BFT (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T B (tri B B T))
      (tri F T (tri B T F)) :=
  (pullF F F _ _ (pullF F F _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ F B
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _
    _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTFB _)) (Base6.symm meet nest pullF (LayerRules.end4 carry pullF pullB
    meet nest eBFT _)))))))) (Base6.trans meet nest pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _)
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.exch_of carry pullF pullB meet nest eBFT _)) (Base6.trans meet nest pullF (Spine.Six.shift4
    carry pullF pullB meet nest eTFB _ _ _) (Base6.exch_of carry pullF pullB meet nest eBFT _))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 y x^3` is `x^18` -/
theorem layer_cube1 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F T (tri T T (tri T T (tri F T (tri T T (tri T T (tri F T (tri T T w)))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of
    carry pullF pullB meet nest eFTB _))) (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _)))) (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _))) (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _))
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry
    pullF pullB meet nest eFBT _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.c3_of carry pullF
    pullB meet nest _ _ B T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.exch_of carry pullF pullB meet nest eBFT _)) (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _))))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _))
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _))))))) (Base6.trans meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ F B
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eFTB _)))))) (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTFB _)) (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 y^2` is `x^12`; the chain runs behind `z^2 y x`, which is pulled
off -/
theorem layer_cube2 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F F (tri T T (tri F F (tri T T (tri F F w))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  (pullF F T _ _ (pullF B B _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ B B (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.trans meet nest pullF
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)) (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT
    _))))) (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Spine.Centre.lapF (T := B) (F :=
    F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _))) (Spine.Centre.lapB carry pullF pullB meet nest eFTB
    eBFT eFBT _)))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eFTB _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _
    _ T T (Base6.trans meet nest pullF (LayerRules.row5 carry pullF pullB meet nest h1 _ _) (Base6.c3_of carry pullF
    pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _))
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eBTF _)))))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.c3_of carry pullF pullB
    meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x z x^3 y^3` is `x^24` -/
theorem layer_cube3 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T B (tri T T (tri T F (tri F F (tri T B (tri T T (tri T F (tri F F (tri T B (tri T T (tri T F (tri F F w))))))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
    _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eFTB _)))))) (Base6.exch_of carry pullF pullB meet nest eTFB _)) (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (LayerRules.row5 carry pullF pullB meet nest h1 _ _)) (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.Six.shift4 carry pullF pullB
    meet nest eBTF _ _ _))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _)
    (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of
    carry pullF pullB meet nest eBTF _))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest
    eTFB _) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.Six.shift4 carry
    pullF pullB meet nest eBTF _ _ _)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT
    _)))))))) (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (LayerRules.in5 carry pullF
    pullB meet nest h1 _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest
    _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT
    _)))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB
    _)) (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB
    meet nest eFTB eBFT eFBT T) _ _ _)))))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
    eTFB _)))))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _) (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet
    nest eTBF eTFB eFTB _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.Centre.lapF carry pullF pullB meet
    nest eBTF eBFT eFBT _))))) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 z x^3` is `x^18` -/
theorem layer_cube4 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri B T (tri T T (tri T T (tri B T (tri T T (tri T T (tri B T (tri T T w)))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eBTF _)))) (Base6.symm meet nest
    pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT
    T) _ _ _))))) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _))) (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.symm meet nest pullF (Spine.Six.shift4 carry
    pullF pullB meet nest eFTB _ _ _)))) (Base6.exch_of carry pullF pullB meet nest eTFB _))) (Base6.trans meet nest
    pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Spine.Six.shift4
    carry pullF pullB meet nest eFBT _ _ _)) (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)))
    (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _)))) (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eTFB _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry
    pullF pullB meet nest eTFB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.symm meet nest pullF (LayerRules.row5 carry pullF pullB meet nest h1 _ _))))))))
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _) (Base6.c3_of carry pullF pullB
    meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry
    pullF pullB meet nest eFTB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eFTB _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet
    nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))))) (Spine.Centre.lapF carry pullF
    pullB meet nest eBTF eBFT eFBT _)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 y^2 z^4` is `x^24` -/
theorem layer_cube5 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F F (tri B B (tri B B (tri T T (tri F F (tri B B (tri B B (tri T T (tri F F (tri B B (tri B B w))))))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
    _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet
    nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.exch_of carry pullF pullB meet nest eFBT _)))
    (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _) (Base6.exch_of carry pullF
    pullB meet nest eTBF _))))) (Base6.symm meet nest pullF (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF
    pullB meet nest eTBF eTFB eFTB _)))) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))
    (Base6.symm meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))))) (Base6.symm meet
    nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF
    pullB meet nest eTBF eTFB eFTB T) _ _ _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
    _ B F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _))
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _)))))) (Base6.symm meet nest
    pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _))))) (Base6.trans meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBFT _) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Spine.Six.shift4 carry pullF
    pullB meet nest eBFT _ _ _))))) (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.trans meet nest
    pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.exch_of carry pullF pullB meet nest eFBT _))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB
    meet nest eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTBF
    _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest
    eFTB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c3_of
    carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c3_of carry pullF
    pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB
    _)))))))))))))))) (Base6.trans meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _)) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eBTF _ _ _) (Base6.exch_of carry pullF pullB meet nest eBTF _)))) (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTFB _)) (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _)))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 y^2 z^2 x^3 y^3` is `x^36`; the chain runs behind `x^6`, which is
pulled off -/
theorem layer_cube6 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F F (tri B B (tri T T (tri T F (tri F F (tri T T (tri F F (tri B B (tri T T (tri T F (tri F F (tri T T (tri F F (tri B B (tri T T (tri T F (tri F F w))))))))))))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))))))))))) :=
  (pullF T T _ _ (pullF T T _ _ (pullF T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eBFT _ _ _)))) (LayerRules.in5 carry pullF pullB meet nest h1 _ _)))))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)) (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Centre.lapF (T :=
    B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.trans meet nest pullF (Base6.c3_of
    carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eBTF _)))) (Base6.trans meet nest pullF (LayerRules.row5 carry pullF
    pullB meet nest h1 _ _) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.c3_of
    carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.trans meet nest
    pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _) (Base6.c3_of carry pullF pullB meet nest _ _ T F
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _)) (Base6.c3_of carry pullF pullB
    meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Six.shift4
    carry pullF pullB meet nest eBFT _ _ _)) (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest
    eBTF _)))))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _) (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.trans meet nest pullF (LayerRules.in5 carry pullF pullB
    meet nest h1 _ _) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry
    pullF pullB meet nest eBFT _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eBFT _))))) (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _
    _))))))))))))))))))) (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _)) (Base6.trans meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTFB _) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Spine.Centre.lapF (T
    := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _
    B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ B B (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)
    (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _
    _)))))))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Spine.Six.shift6 carry pullF
    pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)))))) (Base6.symm meet nest
    pullF (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _))))
    (Base6.exch_of carry pullF pullB meet nest eTFB _)))) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eTBF _ _ _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _
    _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))) (Base6.trans meet nest pullF
    (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Centre.lapF carry pullF
    pullB meet nest eBTF eBFT eFBT _))) (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _))))) (Base6.trans meet nest pullF (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB
    meet nest eTBF eTFB eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))) (Base6.trans meet nest pullF
    (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB
    _))))))))))))) (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Centre.lapB carry pullF pullB meet nest eFTB
    eBFT eFBT _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet
    nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet
    nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT
    _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest
    _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB
    meet nest eBTF eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF
    pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _
    _))))))))))))) (Base6.trans meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T
    T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Spine.Centre.lapF carry pullF
    pullB meet nest eBTF eBFT eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB
    meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _)))))))))))))))))))))))))) (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet
    nest eFTB eBFT eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _
    _))))))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest
    _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF
    pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest
    _ _ F F (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))) (Spine.Centre.lapF carry pullF pullB
    meet nest eBTF eBFT eFBT _)))))))) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 y x^4 y^3` is `x^30` -/
theorem layer_cube7 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F T (tri T T (tri T F (tri F F (tri T T (tri F T (tri T T (tri T F (tri F F (tri T T (tri F T (tri T T (tri T F (tri F F w)))))))))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))))))))) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)) (Base6.c3_of carry
    pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBFT _)) (Base6.c3_of carry pullF pullB meet nest _ _ B F
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.exch_of carry pullF pullB meet nest eTFB _)) (Base6.trans meet nest pullF (Spine.Six.shift4
    carry pullF pullB meet nest eTFB _ _ _) (Base6.exch_of carry pullF pullB meet nest eTFB _)))) (Spine.Six.shift4
    carry pullF pullB meet nest eTFB _ _ _))) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))))
    (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _) (Base6.trans meet nest
    pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _))) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eBTF _ _ _))))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _)
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eFTB _ _ _) (Base6.trans meet nest pullF (LayerRules.row5 carry pullF pullB meet nest h1 _ _)
    (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ T B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest
    pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eFBT _))
    (Base6.exch_of carry pullF pullB meet nest eTBF _))) (Base6.exch_of carry pullF pullB meet nest eFBT _)))
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTBF _) (Base6.c3_of carry pullF pullB
    meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (LayerRules.in5 carry pullF pullB meet
    nest h1 _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eBTF _))))))))))))))))
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _) (Base6.c3_of carry pullF pullB
    meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eTBF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ T T (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.symm meet nest
    pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)))) (Base6.trans meet nest pullF
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)
    (Base6.exch_of carry pullF pullB meet nest eBFT _)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB
    meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _))))) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 y^2 x^5 z^3` is `x^36`; the chain runs behind `x^6`, which is
pulled off -/
theorem layer_cube8 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri F F (tri T T (tri T T (tri T B (tri B B (tri T T (tri F F (tri T T (tri T T (tri T B (tri B B (tri T T (tri F F (tri T T (tri T T (tri T B (tri B B w))))))))))))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))))))))))) :=
  (pullF T T _ _ (pullF T T _ _ (pullF T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)) (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
    _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry
    pullF pullB meet nest eTBF _)) (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _))) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _)))))) (Spine.Centre.lapF (T := B) (F := F) (B := T) carry
    pullF pullB meet nest eTBF eTFB eFTB _)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _
    B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)) (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT
    _))))) (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Spine.Centre.lapF (T := B) (F :=
    F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _))) (Spine.Centre.lapB carry pullF pullB meet nest eFTB
    eBFT eFBT _))))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _)
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (LayerRules.row5 carry pullF pullB meet nest h1 _ _))) (Base6.symm meet nest pullF (Spine.Six.shift4
    carry pullF pullB meet nest eBTF _ _ _))))))) (Base6.symm meet nest pullF (Spine.Centre.lapF (T := B) (F := F) (B
    := T) carry pullF pullB meet nest eTBF eTFB eFTB _))))) (Base6.trans meet nest pullF (Spine.Centre.lapF (T := B)
    (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eFTB _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBFT _)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry
    pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF pullB meet nest eFBT _))) (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eFTB _)))))))))))) (Base6.trans meet nest pullF (Spine.Six.shift6 carry
    pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _) (Base6.trans meet
    nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _)))) (LayerRules.row5 carry pullF
    pullB meet nest h1 _ _)))))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eTFB _)) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest
    _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.exch_of carry pullF
    pullB meet nest eFTB _)) (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _))))))) (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBTF _))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBTF _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)))))) (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry
    pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _
    _))) (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)))) (Base6.symm meet nest pullF
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))))) (Spine.Centre.lapF carry pullF pullB meet
    nest eBTF eBFT eFBT _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF
    pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF
    pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry
    pullF pullB meet nest _ _ T T (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))) (Base6.symm meet
    nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))))) (Spine.Centre.lapF carry pullF
    pullB meet nest eBTF eBFT eFBT _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6
    carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT
    eFBT _)))) (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB
    meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF
    pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB
    meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB
    meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry
    pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Spine.Centre.lapB carry pullF
    pullB meet nest eFTB eBFT eFBT _))))) (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)))))))
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))))))) (Spine.Centre.lapB carry pullF pullB meet
    nest eFTB eBFT eFBT _))))))) (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)))))))
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))))))) (Spine.Centre.lapB carry pullF pullB meet
    nest eFTB eBFT eFBT _)))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x z x z^3` is `x^18` -/
theorem layer_cube9 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T B (tri T B (tri B B (tri T B (tri T B (tri B B (tri T B (tri T B (tri B B w)))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _
    _)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.exch_of
    carry pullF pullB meet nest eTBF _))) (Base6.symm meet nest pullF (Spine.Centre.lapF (T := B) (F := F) (B := T)
    carry pullF pullB meet nest eTBF eTFB eFTB _)))) (Base6.exch_of carry pullF pullB meet nest eTFB _))))
    (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _) (Base6.exch_of carry pullF
    pullB meet nest eTFB _))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _
    _)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eTFB _)) (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)))) (Base6.symm meet nest pullF (LayerRules.row5 carry
    pullF pullB meet nest h1 _ _))))))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF
    _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Spine.Six.shift4
    carry pullF pullB meet nest eFTB _ _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (LayerRules.in5 carry pullF pullB meet nest h1 _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF
    pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
    (Base6.exch_of carry pullF pullB meet nest eFBT _)) (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _
    _)))))))))))) (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _)) (Base6.trans meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.c3_of carry pullF
    pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry
    pullF pullB meet nest eFTB eBFT eFBT T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)))))
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x z y^4` is `x^18` -/
theorem layer_cube10 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T B (tri F F (tri F F (tri T B (tri F F (tri F F (tri T B (tri F F (tri F F w)))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _) (Base6.exch_of
    carry pullF pullB meet nest eTFB _)))) (Base6.trans meet nest pullF (Spine.Centre.lapF (T := B) (F := F) (B := T)
    carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.c3_of
    carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT
    _ _ _)))))))) (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF (LayerRules.in5 carry pullF
    pullB meet nest h1 _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.exch_of carry pullF pullB
    meet nest eTBF _)) (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.trans meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eTBF _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.exch_of
    carry pullF pullB meet nest eBFT _))))))) (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet
    nest eFTB eBFT eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _
    _ T T (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _) (Base6.trans meet
    nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _)) (Spine.Six.shift4 carry
    pullF pullB meet nest eBTF _ _ _)) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (LayerRules.row5 carry pullF pullB
    meet nest h1 _ _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eFTB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.symm
    meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)) (Base6.c3_of carry pullF pullB
    meet nest _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB
    meet nest eTFB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Spine.Centre.lapF carry pullF pullB meet
    nest eBTF eBFT eFBT _)))))))))) (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB
    meet nest eBTF eBFT eFBT T) _ _ _))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 z^2 y^4` is `x^24` -/
theorem layer_cube11 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri B B (tri F F (tri F F (tri T T (tri B B (tri F F (tri F F (tri T T (tri B B (tri F F (tri F F w))))))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))))))))) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
    _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.c3_of carry
    pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _
    _) (Base6.exch_of carry pullF pullB meet nest eBFT _))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eTFB _ _ _) (Base6.exch_of carry pullF pullB meet nest eTFB _))))) (Spine.Centre.lapF (T := B) (F
    := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _)))))) (Base6.symm meet nest pullF (Spine.Six.shift4
    carry pullF pullB meet nest eBFT _ _ _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
    _ F B (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBFT _)) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.exch_of carry pullF pullB meet nest eFBT _))))
    (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.c3_of carry pullF
    pullB meet nest _ _ B B (Base6.trans meet nest pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _)
    (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _)) (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _)) (Base6.trans meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBTF _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eBTF _)))))))))))))))))) (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _)
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF
    pullB meet nest _ _ T B (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)))))))
    (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _))))))) (Base6.trans meet nest pullF (Spine.Centre.lapB
    carry pullF pullB meet nest eFTB eBFT eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry
    pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (LayerRules.row5 carry pullF pullB meet nest h1 _ _)) (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _)))) (Base6.symm meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eTBF _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _
    _))))) (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT
    T) _ _ _)))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the congruence of E gives that the cube of `x^2 z x^4 z^3` is `x^30` -/
theorem layer_cube12 (w : Word) (h1 : K (tri B T (tri T T B)) (tri F B (tri T B F))) :
    K (tri T T (tri B T (tri T T (tri T B (tri B B (tri T T (tri B T (tri T T (tri T B (tri B B (tri T T (tri B T (tri T T (tri T B (tri B B w)))))))))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))))))))) :=
  (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF (Base6.trans meet nest pullF
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _))) (Base6.symm meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBTF _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet
    nest eFBT _)))) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _))))
    (Base6.trans meet nest pullF (Base6.trans meet nest pullF (LayerRules.in5 carry pullF pullB meet nest h1 _ _)
    (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ B T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet
    nest _ _ T T (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _
    _ T B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.exch_of carry pullF pullB meet nest eBTF _)))) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF
    pullB meet nest eFBT _ _ _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFBT _))
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _) (Base6.trans meet nest pullF (Base6.exch_of carry pullF
    pullB meet nest eBTF _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _)))))) (LayerRules.in5 carry pullF pullB meet nest h1 _
    _)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTFB
    _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eBFT _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eTFB _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _))))))))))))
    (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _) (Base6.c3_of carry pullF
    pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest pullF
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))))))) (Spine.Six.shift4 carry pullF pullB meet
    nest eTBF _ _ _)))) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFBT _ _ _)
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of
    carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF
    pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest
    _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _
    _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT
    _)))))))))))))))) (Spine.Six.shift4 carry pullF pullB meet nest eTBF _ _ _)) (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry
    pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet
    nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eFBT _)) (Spine.Six.shift6 carry pullF pullB meet nest
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT T) _ _ _))))))) (Base6.symm meet nest pullF
    (LayerRules.row5 carry pullF pullB meet nest h1 _ _))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB
    meet nest _ _ B T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet
    nest pullF (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _))
    (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _ _
    _)))) (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _))))))
    (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the cube of `x^2 y x^3` being `x^18` gives `y x^5 y ~ x y^5 x`; the chain runs behind `x^2 y x^5 y x^5`, which is
pulled off -/
theorem layer_cube1_short (v : Word) (h1 : K (tri T T (tri F T (tri T T (tri T T (tri F T (tri T T (tri T T (tri F T
  (tri T T v))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T v)))))))))) :
    K (tri F T (tri T T (tri T T F)))
      (tri T F (tri F F (tri F F T))) :=
  (pullF T T _ _ (pullF T T _ _ (pullF F T _ _ (pullF T T _ _ (pullF T T _ _ (pullF F T _ _ (pullF T T _ _
    (Base6.trans meet nest pullF (LayerRules.tail18 carry pullF pullB meet nest h1 _) (Base6.c3_of carry pullF pullB
    meet nest _ _ T T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet
    nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
    (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))) (Base6.trans meet
    nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.c3_of
    carry pullF pullB meet nest _ _ T B (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of
    carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _))))) (Base6.exch_of carry pullF pullB meet nest eTFB _))))))) (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eFTB _)) (Base6.c3_of carry pullF pullB
    meet nest _ _ F T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T
    T (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ F F (LayerRules.end6
    carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT T) _))) (Base6.trans
    meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBFT _ _ _) (Base6.c3_of carry pullF pullB meet nest
    _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Spine.Centre.lapF carry
    pullF pullB meet nest eBTF eBFT eFBT _))))))) (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF
    carry pullF pullB meet nest eBTF eBFT eFBT T) _ _ _))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the cube of `x^2 y^2 z^4` being `x^24` gives `x^2 y^2 z^4 x^2 y^2 ~ z^2 y^4 x^4 z^2`; the chain runs behind `x^2
y^2 z^4 x^2 y^2 z^4`, which is pulled off -/
theorem layer_cube5_short (v w : Word) (h2 : K (tri T T (tri F F (tri B B (tri B B (tri T T (tri F F (tri B B (tri B B
  (tri T T (tri F F (tri B B (tri B B v)))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
  (tri T T (tri T T (tri T T (tri T T (tri T T v))))))))))))) :
    K (tri T T (tri F F (tri B B (tri B B (tri T T (tri F F w))))))
      (tri B B (tri F F (tri F F (tri T T (tri T T (tri B B w)))))) :=
  (pullF B B _ _ (pullF B B _ _ (pullF F F _ _ (pullF T T _ _ (pullF B B _ _ (pullF B B _ _ (pullF F F _ _ (pullF T T
    _ _ (Base6.trans meet nest pullF (LayerRules.tail24 carry pullF pullB meet nest h2 _) (Base6.c3_of carry pullF
    pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF
    pullB meet nest eBTF eBFT eFBT _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet
    nest pullF (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)))) (Base6.trans meet nest pullF
    (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF (Spine.Centre.lapF carry
    pullF pullB meet nest eBTF eBFT eFBT _)))) (Base6.trans meet nest pullF (Spine.Centre.lapF (T := B) (F := F) (B :=
    T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.c3_of
    carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet
    nest _ _ F F (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet
    nest eBTF eBFT eFBT _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Spine.Centre.lapF (T := B) (F := F) (B
    := T) carry pullF pullB meet nest eTBF eTFB eFTB _))))) (Base6.trans meet nest pullF (Spine.Centre.lapF (T := B)
    (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.c3_of carry pullF pullB meet nest _ _ B B (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT
    _)))))) (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT eFBT _) (Base6.c3_of
    carry pullF pullB meet nest _ _ T T (Base6.symm meet nest pullF (Spine.Centre.lapF carry pullF pullB meet nest
    eBTF eBFT eFBT _)))))))))) (Base6.trans meet nest pullF (Spine.Centre.lapB carry pullF pullB meet nest eFTB eBFT
    eFBT _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Centre.lapF carry pullF pullB meet nest eBTF eBFT eFBT _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F
    (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF pullB meet nest eTBF eTFB eFTB _))))))))))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the cubes of `x^2 y x^3` and of `x^2 y^2 z^4` being powers of `x` give the congruence of E, by the two short ties
above; the chain runs behind `x z^4 y^5`, which is pulled off -/
theorem layer_of_cubes (v : Word) (h1 : K (tri T T (tri F T (tri T T (tri T T (tri F T (tri T T (tri T T (tri F T (tri
  T T v))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T v)))))))))) (h2 : K
  (tri T T (tri F F (tri B B (tri B B (tri T T (tri F F (tri B B (tri B B (tri T T (tri F F (tri B B (tri B B
  v)))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
  (tri T T v))))))))))))) :
    K (tri B T (tri T T B))
      (tri F B (tri T B F)) :=
  (pullF F F _ _ (pullF F F _ _ (pullF B F _ _ (pullF B B _ _ (pullF T B _ _ (Base6.trans meet nest pullF (Base6.trans
    meet nest pullF (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.c3_of carry
    pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBFT _)
    (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eBTF
    _)) (Base6.trans meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eFTB _ _ _) (Base6.exch_of carry
    pullF pullB meet nest eFTB _)))))))) (Base6.exch_of carry pullF pullB meet nest eTBF _)) (Base6.trans meet nest
    pullF (Base6.symm meet nest pullF (Spine.Shift.shift12 carry pullF pullB meet nest (layer_cube5_short carry pullF
    pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest v T h2) _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B T
    (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans
    meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF (LayerRules.end4
    carry pullF pullB meet nest eTFB _))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4
    carry pullF pullB meet nest eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.symm meet nest
    pullF (Base6.exch_of carry pullF pullB meet nest eBTF _))))))) (Base6.trans meet nest pullF (Base6.symm meet nest
    pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF (T := B) (F := F) (B := T) carry pullF
    pullB meet nest eTBF eTFB eFTB T) _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry
    pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB
    meet nest eFTB _))))))) (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB meet
    nest eBTF eBFT eFBT T) _ _ _))))) (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.exch_of carry
    pullF pullB meet nest eBTF _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.trans meet nest pullF
    (LayerRules.in7 carry pullF pullB meet nest (layer_cube1_short carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT
    meet nest v h1) _ _) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _
    F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.exch_of carry pullF pullB meet nest eFTB _)))))))
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _
    _)) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Base6.exch_of carry pullF pullB meet nest eBTF _)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF
    (Spine.Six.shift4 carry pullF pullB meet nest eBTF _ _ _)) (Base6.c3_of carry pullF pullB meet nest _ _ B B
    (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.exch_of carry pullF pullB meet nest eBTF _))
    (Base6.symm meet nest pullF (Spine.Six.shift6 carry pullF pullB meet nest (Spine.Centre.lapF carry pullF pullB
    meet nest eBTF eBFT eFBT T) _ _ _)))))))))))))))

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `y x^3 y ~ z y x y z` gives the congruence of E: `GroupRules.layer_at_TBF` with (x, y, z) read as (x, z, y) -/
theorem layer_from_TBF (h : K (tri F T (tri T T F)) (tri B F (tri T F B))) :
    K (tri B T (tri T T B)) (tri F B (tri T B F)) :=
  (GroupRules.layer_at_TBF (T := T) (F := B) (B := F) carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `z y^3 z ~ x z y z x` gives the congruence of E: `GroupRules.layer_at_FTB` with (x, y, z) read as (y, x, z) -/
theorem layer_from_FTB (h : K (tri B F (tri F F B)) (tri T B (tri F B T))) :
    K (tri B T (tri T T B)) (tri F B (tri T B F)) :=
  (GroupRules.layer_at_FTB (T := F) (F := T) (B := B) carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `x y^3 x ~ z x y x z` gives the congruence of E: `GroupRules.layer_at_BTF` with (x, y, z) read as (y, z, x) -/
theorem layer_from_FBT (h : K (tri T F (tri F F T)) (tri B T (tri F T B))) :
    K (tri B T (tri T T B)) (tri F B (tri T B F)) :=
  (GroupRules.layer_at_BTF (T := F) (F := B) (B := T) carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `y z^3 y ~ x y z y x` gives the congruence of E: `GroupRules.layer_at_FBT` with (x, y, z) read as (z, x, y) -/
theorem layer_from_BTF (h : K (tri F B (tri B B F)) (tri T F (tri B F T))) :
    K (tri B T (tri T T B)) (tri F B (tri T B F)) :=
  (GroupRules.layer_at_FBT (T := B) (F := T) (B := F) carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest h)

include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- `x z^3 x ~ y x z x y` gives the congruence of E: `GroupRules.layer_at_BFT` with (x, y, z) read as (z, y, x) -/
theorem layer_from_BFT (h : K (tri T B (tri B B T)) (tri F T (tri B T F))) :
    K (tri B T (tri T T B)) (tri F B (tri T B F)) :=
  (GroupRules.layer_at_BFT (T := B) (F := F) (B := T) carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest h)

end Lines
end GroupRules
end Tristar3
