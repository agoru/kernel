module

prelude
public import Base6

/-! The simplex shells. A shell on n vertices has a load at each pair of vertices and a TriStar at each three; a far
pair is two loads with no vertex in common. Its clauses (the cube clause of each TriStar, the far bond, the
sixth-power tie) are the shell's own, not lines: here they are premises at written words, so a statement with such a
premise is a rule. The lines each statement uses are its hypotheses (no axiom); no `Init`. -/

@[expose] public section

namespace Tristar3
namespace Simplex

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- a word passes its own cube: `[x [x x x] g] ~ [[x x x] x g]`, both the word `x x x x g` (lines alone) -/
theorem own_cube (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (x g : Word) :
    K (tri x (tri x x x) g) (tri (tri x x x) x g) :=
  Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest x x x x g)
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest x x x x g))

/-- tied words have tied cubes (lines alone) -/
theorem cube_tie (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v : Word) (h : K u v) :
    K (tri u u u) (tri v v v) :=
  Base6.trans meet nest pullF (Base6.c1_of carry pullF pullB meet nest u v u u h)
    (Base6.trans meet nest pullF (carry u v v u h) (Base6.c3_of carry pullF pullB meet nest u v v v h))

/-- tied cubes tie loads: if `t ~ s`, and a word `k` passes `t` as `p` and `s` as `q` (`k t = t p`, `k s = s q`),
while `p` passes `t` as `k` and `q` passes `t` as `r`, then `k ~ r`. In front of `w = [t g h]` the two passes give
`t p w ~ t q w`; the second passes, carried into `w`, give `t t [k g h] ~ t t [r g h]`; pull `t t` in front and
`g h` behind -/
theorem far_loads (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (t s k p q r g h : Word)
    (hts : K t s)
    (h1 : K (tri k t (tri t g h)) (tri t p (tri t g h)))
    (h2 : K (tri k s (tri t g h)) (tri s q (tri t g h)))
    (h3 : K (tri p t g) (tri t k g))
    (h4 : K (tri q t g) (tri t r g)) : K k r :=
  pullB g h k r (pullF t t (tri k g h) (tri r g h)
    (Base6.trans meet nest pullF
      (Base6.symm meet nest pullF
        (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest t p t g h))
          (Base6.trans meet nest pullF (carry (tri p t g) (tri t k g) t h h3)
            (Base6.n23 carry pullF pullB meet nest t t k g h))))
      (Base6.trans meet nest pullF
        (Base6.trans meet nest pullF (Base6.symm meet nest pullF h1)
          (Base6.trans meet nest pullF (carry t s k (tri t g h) hts)
            (Base6.trans meet nest pullF h2
              (Base6.c1_of carry pullF pullB meet nest s t q (tri t g h) (Base6.symm meet nest pullF hts)))))
        (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest t q t g h))
          (Base6.trans meet nest pullF (carry (tri q t g) (tri t r g) t h h4)
            (Base6.n23 carry pullF pullB meet nest t t r g h))))))

end Simplex
end Tristar3

#print axioms Tristar3.Simplex.own_cube
#print axioms Tristar3.Simplex.cube_tie
#print axioms Tristar3.Simplex.far_loads
