module

prelude
public import Base6

/-! Written by `results/src/count/gen_split.py`. The count split's collapse form over the eleven lines: a tie
of two one-letter words of different counts, `K a^n a^(n+d)`, makes `a^d` a neutral in front and behind, at every word
`w`. `a` and `w` are
word variables, so each statement holds at every word `a`, a letter among them. A word `x1 x2 ... xk` is written as
its canonical tree `[x1 x2 [x3 x4 [...]]]`. Each theorem is one instance of a line or of a lemma of `Base6`, with the
regroupings by the nesting. Every theorem takes the lines it uses as hypotheses, and no axiom. -/

@[expose] public section

set_option linter.unusedVariables false

namespace Tristar3
namespace Split11


namespace n1d2

theorem s1 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a a)) :
    K (tri a a w) (tri a a (tri a a w)) :=
  (Base6.trans meet nest pullF (carry a (tri a a a) a w h) (Base6.n23 carry pullF pullB meet nest a a a a w))
theorem s2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a a)) :
    K w (tri a a w) :=
  (pullF a a w (tri a a w) (s1 a w carry pullF pullB meet nest h))
/-- the neutral in front: `a^2 w ~ w` -/
theorem front2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a a)) :
    K (tri a a w) w :=
  (Base6.symm meet nest pullF (s2 a w carry pullF pullB meet nest h))
theorem s4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a a)) :
    K (tri w a a) (tri w a (tri a a a)) :=
  (Base6.c3_of carry pullF pullB meet nest a (tri a a a) w a h)
theorem s5 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a a)) :
    K w (tri w a a) :=
  (pullB a a w (tri w a a) (Base6.trans meet nest pullF (s4 a w carry pullF pullB meet nest h) (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest w a a a a))))
/-- the neutral behind: `w a^2 ~ w` -/
theorem back2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a a)) :
    K (tri w a a) w :=
  (Base6.symm meet nest pullF (s5 a w carry pullF pullB meet nest h))
/-- the lap is a neutral: `a^6 w ~ w` -/
theorem lap {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a a)) :
    K (tri a a (tri a a (tri a a w))) w :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF (front2 a (tri a a (tri a a w)) carry pullF pullB meet nest h) (front2 a (tri a a w) carry pullF pullB meet nest h)) (front2 a w carry pullF pullB meet nest h))

end n1d2


namespace n3d4

theorem s1 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K a (tri a a (tri a a a)) :=
  (pullF a a a (tri a a (tri a a a)) h)
/-- the premise pulled to `a ~ a^5` -/
theorem s2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K a (tri a a (tri a a a)) :=
  (s1 a w carry pullF pullB meet nest h)
theorem s3 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K (tri a a w) (tri a a (tri a a (tri a a w))) :=
  (Base6.trans meet nest pullF (carry a (tri a a (tri a a a)) a w (s2 a w carry pullF pullB meet nest h)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a a) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a a) w) (tri a a (tri a a w)) a a (Base6.n23 carry pullF pullB meet nest a a a a w))))
theorem s4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K w (tri a a (tri a a w)) :=
  (pullF a a w (tri a a (tri a a w)) (s3 a w carry pullF pullB meet nest h))
/-- the neutral in front: `a^4 w ~ w` -/
theorem front4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K (tri a a (tri a a w)) w :=
  (Base6.symm meet nest pullF (s4 a w carry pullF pullB meet nest h))
theorem s6 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K (tri w a a) (tri w a (tri a a (tri a a a))) :=
  (Base6.c3_of carry pullF pullB meet nest a (tri a a (tri a a a)) w a (s2 a w carry pullF pullB meet nest h))
theorem s7 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K w (tri w a (tri a a a)) :=
  (pullB a a w (tri w a (tri a a a)) (Base6.trans meet nest pullF (s6 a w carry pullF pullB meet nest h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest w a (tri a a a) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a a) a a) (tri a a (tri a a a)) w a (Base6.glue_of carry pullF pullB meet nest a a a a a))))))
/-- the neutral behind: `w a^4 ~ w` -/
theorem back4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a a)))) :
    K (tri w a (tri a a a)) w :=
  (Base6.symm meet nest pullF (s7 a w carry pullF pullB meet nest h))

end n3d4


namespace n5d6

theorem s1 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri a a a) (tri a a (tri a a (tri a a (tri a a a)))) :=
  (pullF a a (tri a a a) (tri a a (tri a a (tri a a (tri a a a)))) h)
theorem s2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K a (tri a a (tri a a (tri a a a))) :=
  (pullF a a a (tri a a (tri a a (tri a a a))) (s1 a w carry pullF pullB meet nest h))
/-- the premise pulled to `a ~ a^7` -/
theorem s3 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K a (tri a a (tri a a (tri a a a))) :=
  (s2 a w carry pullF pullB meet nest h)
theorem s4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri a a w) (tri a a (tri a a (tri a a (tri a a w)))) :=
  (Base6.trans meet nest pullF (carry a (tri a a (tri a a (tri a a a))) a w (s3 a w carry pullF pullB meet nest h)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a a)) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a a)) w) (tri a a (tri a a (tri a a w))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a a) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a a) w) (tri a a (tri a a w)) a a (Base6.n23 carry pullF pullB meet nest a a a a w))))))
theorem s5 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K w (tri a a (tri a a (tri a a w))) :=
  (pullF a a w (tri a a (tri a a (tri a a w))) (s4 a w carry pullF pullB meet nest h))
/-- the neutral in front: `a^6 w ~ w` -/
theorem front6 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri a a (tri a a (tri a a w))) w :=
  (Base6.symm meet nest pullF (s5 a w carry pullF pullB meet nest h))
theorem s7 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri w a a) (tri w a (tri a a (tri a a (tri a a a)))) :=
  (Base6.c3_of carry pullF pullB meet nest a (tri a a (tri a a (tri a a a))) w a (s3 a w carry pullF pullB meet nest h))
theorem s8 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K w (tri w a (tri a a (tri a a a))) :=
  (pullB a a w (tri w a (tri a a (tri a a a))) (Base6.trans meet nest pullF (s7 a w carry pullF pullB meet nest h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest w a (tri a a (tri a a a)) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a a)) a a) (tri a a (tri a a (tri a a a))) w a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a a) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a a) a a) (tri a a (tri a a a)) a a (Base6.glue_of carry pullF pullB meet nest a a a a a))))))))
/-- the neutral behind: `w a^6 ~ w` -/
theorem back6 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri w a (tri a a (tri a a a))) w :=
  (Base6.symm meet nest pullF (s8 a w carry pullF pullB meet nest h))

end n5d6


namespace n1d10

theorem s1 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri a a w) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a w)))))) :=
  (Base6.trans meet nest pullF (carry a (tri a a (tri a a (tri a a (tri a a (tri a a a))))) a w h) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a (tri a a (tri a a a)))) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a (tri a a (tri a a a)))) w) (tri a a (tri a a (tri a a (tri a a (tri a a w))))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a (tri a a a))) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a (tri a a a))) w) (tri a a (tri a a (tri a a (tri a a w)))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a a)) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a a)) w) (tri a a (tri a a (tri a a w))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a a) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a a) w) (tri a a (tri a a w)) a a (Base6.n23 carry pullF pullB meet nest a a a a w))))))))))
theorem s2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K w (tri a a (tri a a (tri a a (tri a a (tri a a w))))) :=
  (pullF a a w (tri a a (tri a a (tri a a (tri a a (tri a a w))))) (s1 a w carry pullF pullB meet nest h))
/-- the neutral in front: `a^10 w ~ w` -/
theorem front10 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri a a (tri a a (tri a a (tri a a (tri a a w))))) w :=
  (Base6.symm meet nest pullF (s2 a w carry pullF pullB meet nest h))
theorem s4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri w a a) (tri w a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :=
  (Base6.c3_of carry pullF pullB meet nest a (tri a a (tri a a (tri a a (tri a a (tri a a a))))) w a h)
theorem s5 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K w (tri w a (tri a a (tri a a (tri a a (tri a a a))))) :=
  (pullB a a w (tri w a (tri a a (tri a a (tri a a (tri a a a))))) (Base6.trans meet nest pullF (s4 a w carry pullF pullB meet nest h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest w a (tri a a (tri a a (tri a a (tri a a a)))) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a (tri a a (tri a a a)))) a a) (tri a a (tri a a (tri a a (tri a a (tri a a a))))) w a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a (tri a a (tri a a a))) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a (tri a a a))) a a) (tri a a (tri a a (tri a a (tri a a a)))) a a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a (tri a a a)) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a a)) a a) (tri a a (tri a a (tri a a a))) a a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a a) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a a) a a) (tri a a (tri a a a)) a a (Base6.glue_of carry pullF pullB meet nest a a a a a))))))))))))
/-- the neutral behind: `w a^10 ~ w` -/
theorem back10 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :
    K (tri w a (tri a a (tri a a (tri a a (tri a a a))))) w :=
  (Base6.symm meet nest pullF (s5 a w carry pullF pullB meet nest h))

end n1d10


namespace n3d12

theorem s1 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :=
  (pullF a a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) h)
/-- the premise pulled to `a ~ a^13` -/
theorem s2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :=
  (s1 a w carry pullF pullB meet nest h)
theorem s3 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K (tri a a w) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a w))))))) :=
  (Base6.trans meet nest pullF (carry a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) a w (s2 a w carry pullF pullB meet nest h)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a (tri a a (tri a a (tri a a a))))) w) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a w)))))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a (tri a a (tri a a a)))) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a (tri a a (tri a a a)))) w) (tri a a (tri a a (tri a a (tri a a (tri a a w))))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a (tri a a a))) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a (tri a a a))) w) (tri a a (tri a a (tri a a (tri a a w)))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a (tri a a a)) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a (tri a a a)) w) (tri a a (tri a a (tri a a w))) a a (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest a a a (tri a a a) w) (Base6.c3_of carry pullF pullB meet nest (tri a (tri a a a) w) (tri a a (tri a a w)) a a (Base6.n23 carry pullF pullB meet nest a a a a w))))))))))))
theorem s4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K w (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a w)))))) :=
  (pullF a a w (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a w)))))) (s3 a w carry pullF pullB meet nest h))
/-- the neutral in front: `a^12 w ~ w` -/
theorem front12 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a w)))))) w :=
  (Base6.symm meet nest pullF (s4 a w carry pullF pullB meet nest h))
theorem s6 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K (tri w a a) (tri w a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) :=
  (Base6.c3_of carry pullF pullB meet nest a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) w a (s2 a w carry pullF pullB meet nest h))
theorem s7 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K w (tri w a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) :=
  (pullB a a w (tri w a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) (Base6.trans meet nest pullF (s6 a w carry pullF pullB meet nest h) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest w a (tri a a (tri a a (tri a a (tri a a (tri a a a))))) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a (tri a a (tri a a (tri a a a))))) a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) w a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a (tri a a (tri a a (tri a a a)))) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a (tri a a (tri a a a)))) a a) (tri a a (tri a a (tri a a (tri a a (tri a a a))))) a a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a (tri a a (tri a a a))) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a (tri a a a))) a a) (tri a a (tri a a (tri a a (tri a a a)))) a a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a (tri a a a)) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a (tri a a a)) a a) (tri a a (tri a a (tri a a a))) a a (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest a a (tri a a a) a a) (Base6.c3_of carry pullF pullB meet nest (tri (tri a a a) a a) (tri a a (tri a a a)) a a (Base6.glue_of carry pullF pullB meet nest a a a a a))))))))))))))
/-- the neutral behind: `w a^12 ~ w` -/
theorem back12 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a w : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) :
    K (tri w a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))) w :=
  (Base6.symm meet nest pullF (s7 a w carry pullF pullB meet nest h))

end n3d12

end Split11
end Tristar3

#print axioms Tristar3.Split11.n1d2.front2
#print axioms Tristar3.Split11.n1d2.back2
#print axioms Tristar3.Split11.n1d2.lap
#print axioms Tristar3.Split11.n3d4.front4
#print axioms Tristar3.Split11.n3d4.back4
#print axioms Tristar3.Split11.n5d6.front6
#print axioms Tristar3.Split11.n5d6.back6
#print axioms Tristar3.Split11.n1d10.front10
#print axioms Tristar3.Split11.n1d10.back10
#print axioms Tristar3.Split11.n3d12.front12
#print axioms Tristar3.Split11.n3d12.back12
