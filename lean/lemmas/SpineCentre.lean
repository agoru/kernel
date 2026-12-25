module

prelude
public import SpineSix

/-! The centre and the loads over the prelude's lines: each lemma one theorem over the core lines it names (`carry`,
`pullF`, `pullB`, `meet`, `nest`) and the exchanges it takes as hypotheses, its parameters words. No letter is named:
a lemma holds at every load, and the relabellings of the letters are its instances. No axiom.

- The centre (`turn`): the exchange `p q³ ~ q³ r` gives the turn `p³ q³ ~ q³ r³` (the exchange at the places 2, 1
  and 0). At the three exchanges of one orientation the turns `p³ q³ ~ q³ r³ ~ r³ p³` are one word, shared by the
  three pairs of loads; written with cubes grouped (`turn_cube`), through the regrouping `cubes`.
- One load (`pass`): the cube of `q` takes `p` to `r` and `r` to `p` (two exchanges), so the lap `q⁶` passes the
  letter `p` (the exchange at the places 0 and 3, no pull).
- The lap (`lap`): `q⁶ ~ p⁶`, three turns behind the lap of `r`, pulled off. -/

@[expose] public section

namespace Tristar3
namespace Spine
namespace Centre

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- The centre: the exchange `p q³ ~ q³ r` gives the turn `p³ q³ ~ q³ r³`. -/
theorem turn (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q r : Word}
    (e : ∀ V : Word, K (tri p q (tri q q V)) (tri q q (tri q r V))) (W : Word) :
    K (tri p p (tri p q (tri q q W))) (tri q q (tri q r (tri r r W))) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ p p (e W))
    (Spine.trans (Base6.refl meet nest pullF) meet (Spine.Six.shift4 carry pullF pullB meet nest (e r) p r W) (e _))

/-- The cubes grouped: `[[p p p] [q q q] W] ~ p p p q q q W`. -/
theorem cubes (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (p q W : Word) :
    K (tri (tri p p p) (tri q q q) W) (tri p p (tri p q (tri q q W))) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Base6.glue_of carry pullF pullB meet nest p p p (tri q q q) W)
    (Base6.c3_of carry pullF pullB meet nest _ _ p p (Base6.n23 carry pullF pullB meet nest p q q q W))

/-- The centre with the cubes grouped: `[[p p p] [q q q] W] ~ [[q q q] [r r r] W]`. -/
theorem turn_cube (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q r : Word}
    (e : ∀ V : Word, K (tri p q (tri q q V)) (tri q q (tri q r V))) (W : Word) :
    K (tri (tri p p p) (tri q q q) W) (tri (tri q q q) (tri r r r) W) :=
  Spine.trans (Base6.refl meet nest pullF) meet (cubes carry pullF pullB meet nest p q W)
    (Spine.trans (Base6.refl meet nest pullF) meet (turn carry pullF pullB meet nest e W)
      (Spine.symm (Base6.refl meet nest pullF) meet (cubes carry pullF pullB meet nest q r W)))

/-- One load: the cube of `q` takes `p` to `r` and `r` to `p`, so the lap `q⁶` passes `p`. -/
theorem pass (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q r : Word}
    (e1 : ∀ V : Word, K (tri p q (tri q q V)) (tri q q (tri q r V)))
    (e2 : ∀ V : Word, K (tri r q (tri q q V)) (tri q q (tri q p V))) (P W : Word) :
    K (tri p q (tri q q (tri q q (tri q P W)))) (tri q q (tri q q (tri q q (tri p P W)))) :=
  Spine.trans (Base6.refl meet nest pullF) meet (e1 _)
    (Base6.c3_of carry pullF pullB meet nest _ _ q q (Spine.Six.shift4 carry pullF pullB meet nest (e2 P) q P W))

/-- The lap: `q⁶ ~ p⁶`, three turns behind the lap of `r` (`r³ q³ ~ q³ p³`, `p³ q³ ~ r³ p³`, `q³ r³ ~ r³ p³`),
pulled off. -/
theorem lap (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q r : Word}
    (e1 : ∀ V : Word, K (tri r q (tri q q V)) (tri q q (tri q p V)))
    (e2 : ∀ V : Word, K (tri r p (tri p p V)) (tri p p (tri p q V)))
    (e3 : ∀ V : Word, K (tri q r (tri r r V)) (tri r r (tri r p V))) (W : Word) :
    K (tri q q (tri q q (tri q q W))) (tri p p (tri p p (tri p p W))) :=
  pullF r r _ _ (pullF r r _ _ (pullF r r _ _
    (Spine.trans (Base6.refl meet nest pullF) meet
      (Base6.c3_of carry pullF pullB meet nest _ _ r r
        (Spine.Six.shift6 carry pullF pullB meet nest (turn carry pullF pullB meet nest e1 q) r q (tri q q W)))
    (Spine.trans (Base6.refl meet nest pullF) meet
      (Base6.c3_of carry pullF pullB meet nest _ _ r r (Base6.c3_of carry pullF pullB meet nest _ _ r q
        (Base6.c3_of carry pullF pullB meet nest _ _ q q
          (Spine.symm (Base6.refl meet nest pullF) meet (turn carry pullF pullB meet nest e2 W)))))
      (Base6.c3_of carry pullF pullB meet nest _ _ r r
        (Spine.Six.shift6 carry pullF pullB meet nest (turn carry pullF pullB meet nest e3 p) r p (tri p p W)))))))

end Centre
end Spine
end Tristar3
