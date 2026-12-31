module

prelude
public import Base6
public import SpineShift

/-! The converse of the count split's collapse form over the eleven lines: if `a^e` is a neutral in front of one word
`w0`, then `a^n ~ a^(n+d)` at each written `n` and each written `d` that `e` divides: the neutral in front of `w0` is a
neutral in front of every word by `Spine.Six.tail2_0` at `e = 2` and by `tail4_0`, `tail6_0`, `tail10_0` and `tail12_0`
of `Spine.Shift` at `e = 4, 6, 10, 12`. With `Split11`, at the counts it writes, this states the tie of two one-letter
words at its closing: `a^n ~ a^(n+d)` exactly when `a^e` is a neutral. Each theorem takes the lines it uses and the
neutral as hypotheses, and no axiom. -/

@[expose] public section

set_option linter.unusedVariables false

namespace Tristar3
namespace SplitConv

/-- the neutral `a^2` gives `a^1 ~ a^3` -/
theorem e2_n1_d2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a w0) w0) :
    K a (tri a a a) :=
  (Base6.symm meet nest pullF (Spine.Six.tail2_0 carry pullF pullB meet nest hn a))
/-- the neutral `a^4` gives `a^3 ~ a^7` -/
theorem e4_n3_d4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a (tri a a w0)) w0) :
    K (tri a a a) (tri a a (tri a a (tri a a a))) :=
  (Base6.symm meet nest pullF (Spine.Shift.tail4_0 carry pullF pullB meet nest hn (tri a a a)))
/-- the neutral `a^6` gives `a^5 ~ a^11` -/
theorem e6_n5_d6 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a (tri a a (tri a a w0))) w0) :
    K (tri a a (tri a a a)) (tri a a (tri a a (tri a a (tri a a (tri a a a))))) :=
  (Base6.symm meet nest pullF (Spine.Shift.tail6_0 carry pullF pullB meet nest hn (tri a a (tri a a a))))
/-- the neutral `a^10` gives `a^1 ~ a^11` -/
theorem e10_n1_d10 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a (tri a a (tri a a (tri a a (tri a a w0))))) w0) :
    K a (tri a a (tri a a (tri a a (tri a a (tri a a a))))) :=
  (Base6.symm meet nest pullF (Spine.Shift.tail10_0 carry pullF pullB meet nest hn a))
/-- the neutral `a^12` gives `a^3 ~ a^15` -/
theorem e12_n3_d12 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a w0)))))) w0) :
    K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) :=
  (Base6.symm meet nest pullF (Spine.Shift.tail12_0 carry pullF pullB meet nest hn (tri a a a)))
/-- the neutral `a^2` gives `a^1 ~ a^5` -/
theorem e2_n1_d4 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a w0) w0) :
    K a (tri a a (tri a a a)) :=
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a a)) (Spine.Six.tail2_0 carry pullF pullB meet nest hn a)))
/-- the neutral `a^2` gives `a^1 ~ a^7` -/
theorem e2_n1_d6 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a w0) w0) :
    K a (tri a a (tri a a (tri a a a))) :=
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a a))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a a))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn a)))
/-- the neutral `a^2` gives `a^3 ~ a^15` -/
theorem e2_n3_d12 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a w0) w0) :
    K (tri a a a) (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) :=
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a a)))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a a))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a a)))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a a))))
/-- the neutral `a^2` gives `a^1 ~ a^19` -/
theorem e2_n1_d18 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a w0) w0) :
    K a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))) :=
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a a)))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a a))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a a)))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a a))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn a)))
/-- the neutral `a^10` gives `a^1 ~ a^31` -/
theorem e10_n1_d30 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a (tri a a (tri a a (tri a a (tri a a w0))))) w0) :
    K a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))))))))) :=
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Shift.tail10_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))))) (Spine.Shift.tail10_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) (Spine.Shift.tail10_0 carry pullF pullB meet nest hn a)))
/-- the neutral `a^2` gives `a^1 ~ a^37` -/
theorem e2_n1_d36 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop} (a : Word)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (w0 : Word) (hn : K (tri a a w0) w0) :
    K a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))))))))))))) :=
  (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a
  (tri a a (tri a a (tri a a a))))))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a))))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a (tri a a a)))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a (tri a a a))))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a (tri a a a)))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a (tri a a a))))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a (tri a a a)))) (Spine.Six.tail2_0 carry pullF pullB meet nest hn (tri a a a))) (Spine.Six.tail2_0 carry
  pullF pullB meet nest hn a)))
end SplitConv
end Tristar3

#print axioms Tristar3.SplitConv.e2_n1_d2
#print axioms Tristar3.SplitConv.e4_n3_d4
#print axioms Tristar3.SplitConv.e6_n5_d6
#print axioms Tristar3.SplitConv.e10_n1_d10
#print axioms Tristar3.SplitConv.e12_n3_d12
#print axioms Tristar3.SplitConv.e2_n1_d4
#print axioms Tristar3.SplitConv.e2_n1_d6
#print axioms Tristar3.SplitConv.e2_n3_d12
#print axioms Tristar3.SplitConv.e2_n1_d18
#print axioms Tristar3.SplitConv.e10_n1_d30
#print axioms Tristar3.SplitConv.e2_n1_d36
