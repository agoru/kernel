module

prelude
public import Base6

/-! What the apartness can carry. Read `a # b` as the collapse conditional `K a b → K p q`, at two words `p`, `q` (the
collapse at `p, q := T, F`). Then every line of `Ap` that is the dual of a line of the prelude is a theorem of that
line alone (`i_pushF`, `i_pushB`, `i_pullM`, `i_turn`), the seed `T # F` is `K T F → K T F`, and the mixed line is the
application. So each written chain of `Ap` from the seed is read, line by line, as a chain of collapse conditionals
over the prelude's lines; the statement at every chain at once quantifies over relations and is not made here, nor is
a second tie beside `K`. Last, a collapse conditional that no chain of `Ap` atoms gives: `[T T T] ~ [F F F]` collapses
the letters over the eleven lines, its premise used twice (`cube_collapse`). Each a theorem over the lines it names
(no axiom). -/

@[expose] public section

namespace Tristar3
namespace Interp

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- the dual of the pull in front, read on collapse conditionals -/
theorem i_pushF (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) {p q : Word} (a b u v : Word)
    (h : K u v → K p q) : K (tri a b u) (tri a b v) → K p q :=
  fun k => h (pullF a b u v k)
/-- the dual of the pull behind -/
theorem i_pushB (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) {p q : Word} (a b u v : Word)
    (h : K u v → K p q) : K (tri u a b) (tri v a b) → K p q :=
  fun k => h (pullB a b u v k)
/-- the dual of the push inside -/
theorem i_pullM (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c)) {p q : Word} (u v a c : Word)
    (h : K (tri a u c) (tri a v c) → K p q) : K u v → K p q :=
  fun k => h (carry u v a c k)
/-- the dual of the meet: `a # b` and `a ~ c` give `b # c` -/
theorem i_turn (meet : ∀ a b c : Word, K a c → K b c → K a b) {p q : Word} (a b c : Word)
    (h : K a b → K p q) (k : K a c) : K b c → K p q :=
  fun k2 => h (meet a b c k k2)
/-- the pull of the middle, a theorem of the carrier, the meet and the nesting -/
theorem pullMid (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v a c : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c c (tri a a u) (tri a a v)
    (Base6.trans meet nest pullF (nest a a u c c)
      (Base6.trans meet nest pullF (carry _ _ a c h) (Base6.symm meet nest pullF (nest a a v c c)))))

section Cube
variable {F B T : Word}

/-- `[T T T] ~ [F F F]` collapses the letters over the eleven lines. The premise is used twice: carried inside
`[B _ T]` it gives `B T^3 T ~ B F^3 T`, which the two exchanges at `B` turn into `T^3 F T ~ F^3 T T`; carried in
front it gives `T^3 T T ~ F^3 T T`; so `T^3 F T ~ T^3 T T`, and the pulls give `F ~ T` -/
theorem cube_collapse (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (h : K (tri T T T) (tri F F F)) : K T F :=
  Base6.symm meet nest pullF (pullMid carry pullF pullB meet nest F T (tri T T T) T
    (Base6.trans meet nest pullF (Base6.glue_of carry pullF pullB meet nest T T T F T)
      (Base6.trans meet nest pullF
        (Base6.trans meet nest pullF (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest eBTF) T))
          (Base6.trans meet nest pullF
            (Base6.trans meet nest pullF
              (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T T T))
              (Base6.trans meet nest pullF (carry _ _ B T h) (Base6.n23 carry pullF pullB meet nest B F F F T)))
            ((Base6.exch_of carry pullF pullB meet nest eBFT) T)))
        (Base6.trans meet nest pullF
          (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest F F F T T))
          (Base6.symm meet nest pullF (Base6.c1_of carry pullF pullB meet nest _ _ T T h))))))

end Cube
end Interp
end Tristar3

#print axioms Tristar3.Interp.i_pushF
#print axioms Tristar3.Interp.i_pushB
#print axioms Tristar3.Interp.i_pullM
#print axioms Tristar3.Interp.i_turn
#print axioms Tristar3.Interp.pullMid
#print axioms Tristar3.Interp.cube_collapse
