module

prelude
public import Base6

/-! The closings at a letter's cube, over the prelude, with its word's sort written. The lap is a letter's sixth
power, `lap u = [l l [l l [l l u]]]` (six letters, `RG.Six.tie_SF_*`). At `X = [l l l]` the closing
`X^{2k} u ~ lap^k u`, `k = 1, 2, 3`, in front of a word variable `u`, is a theorem of the lines (`cube_close1`,
`cube_close2`, `cube_close3`), written out at its words. At any other word `X` the closing is not proved here, and no
closing is defined here. Each theorem over the lines it names, with no axiom. -/

@[expose] public section

namespace Tristar3
namespace PreludeClosing

section Cubes
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- at a letter's cube the closing `k = 1`, `[X X u] ~ lap u` at `X = [l l l]`, is the glue: no content -/
theorem cube_close1 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (l : Word) :
    ∀ u : Word, K (tri (tri l l l) (tri l l l) u) (tri l l (tri l l (tri l l u))) :=
  fun u => Base6.front_cubes carry pullF pullB meet nest l u
/-- `k = 2` at a letter's cube: `[X X [X X u]] ~ lap (lap u)` at `X = [l l l]` -/
theorem cube_close2 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (l : Word) :
    ∀ u : Word, K (tri (tri l l l) (tri l l l) (tri (tri l l l) (tri l l l) u))
      (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l u)))))) :=
  fun u => Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ (tri l l l) (tri l l l)
      (Base6.front_cubes carry pullF pullB meet nest l u))
    (Base6.front_cubes carry pullF pullB meet nest l (tri l l (tri l l (tri l l u))))
/-- `k = 3` at a letter's cube: `[X X [X X [X X u]]] ~ lap (lap (lap u))` at `X = [l l l]` -/
theorem cube_close3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (l : Word) :
    ∀ u : Word, K (tri (tri l l l) (tri l l l) (tri (tri l l l) (tri l l l) (tri (tri l l l) (tri l l l) u)))
      (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l u))))))))) :=
  fun u => Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ (tri l l l) (tri l l l)
      (cube_close2 carry pullF pullB meet nest l u))
    (Base6.front_cubes carry pullF pullB meet nest l
      (tri l l (tri l l (tri l l (tri l l (tri l l (tri l l u)))))))
end Cubes

end PreludeClosing
end Tristar3

#print axioms Tristar3.PreludeClosing.cube_close1
#print axioms Tristar3.PreludeClosing.cube_close2
#print axioms Tristar3.PreludeClosing.cube_close3
