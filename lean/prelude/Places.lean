module

prelude
public import SixRead

/-! The place sets of the act over the prelude. A word `u` at a set of the act's three places, fixed words at the
others: `[u a b]`, `[a u b]`, `[a b u]` cancel (`cancel_1`, `cancel_2`, `cancel_3`: the pull behind, the middle from
the carry, the nest and the two pulls, the pull in front), over the lines each names. At two adjacent places the
act ties the letters' cubes: `[[T T T] [T T T] W] ~ [[F F F] [F F F] W]` and `[W [T T T] [T T T]] ~ [W [F F F] [F F F]]`
(`square_12`, `square_23`: the shared square in front and behind, moved by the glue), while `[T T T]` and `[F F F]`
are apart in every model where the letters' cubes are the transpositions fixing them (`S3`: a model, outside this
folder). Each a theorem over the lines it names, with no axiom. -/

@[expose] public section

namespace Tristar3
namespace PreludePlaces

section Places
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- place 1: the pull behind -/
theorem cancel_1 (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (u v a b : Word)
    (h : K (tri u a b) (tri v a b)) : K u v :=
  pullB a b u v h
/-- place 3: the pull in front -/
theorem cancel_3 (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (a b u v : Word)
    (h : K (tri a b u) (tri a b v)) : K u v :=
  pullF a b u v h
/-- place 2: `[a [a u c] a]` by the carry, nested to `[[a a u] c a]`, pulled behind along `c a` and in front along
`a a`; letter-free -/
theorem cancel_2 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a c u v : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c a _ _ (Base6.trans meet nest pullF (nest a a u c a)
    (Base6.trans meet nest pullF (carry _ _ a a h) (Base6.symm meet nest pullF (nest a a v c a)))))
end Places

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)

/-- places 1 and 2: the letters' cubes tie in front of every word (the shared square in front) -/
theorem square_12 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (W : Word) :
    K (tri (tri T T T) (tri T T T) W) (tri (tri F F F) (tri F F F) W) :=
  Base6.trans meet nest pullF (Base6.front_cubes carry pullF pullB meet nest T W)
    (Base6.trans meet nest pullF
      (RG.Six.tie_SF_x_y tri F B T K carry pullF pullB eBTF eBFT eTBF meet nest W)
      (Base6.symm meet nest pullF (Base6.front_cubes carry pullF pullB meet nest F W)))
/-- places 2 and 3: the letters' cubes tie behind every word (the shared square behind) -/
theorem square_23 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (W : Word) :
    K (tri W (tri T T T) (tri T T T)) (tri W (tri F F F) (tri F F F)) :=
  Base6.trans meet nest pullF (Base6.back_cubes carry pullF pullB meet nest T W)
    (Base6.trans meet nest pullF
      (RG.Six.tie_SB_x_y tri F B T K carry pullF pullB eFTB eTFB eFBT meet nest W)
      (Base6.symm meet nest pullF (Base6.back_cubes carry pullF pullB meet nest F W)))
end TriStar

end PreludePlaces
end Tristar3

#print axioms Tristar3.PreludePlaces.cancel_1
#print axioms Tristar3.PreludePlaces.cancel_2
#print axioms Tristar3.PreludePlaces.cancel_3
#print axioms Tristar3.PreludePlaces.square_12
#print axioms Tristar3.PreludePlaces.square_23
