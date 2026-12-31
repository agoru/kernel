module

prelude
public import SpineCentre
public import SixSpine
public import SpineTurns

/-! Reflections, bonds and the far hosts of the three TriStars at a host, over the eleven lines:
written instances of the article's bonds of reflections and of
the hosting of a TriStar at its three edge ends. `L` is `T⁶`.

At the host of `q`, with the frames `F k q` of `Hosts.lean` (loads `q^k a³ q^(6-k)`, `k = 0, 2, 4`): each load is a
reflection, its square tied to `T¹⁸` in front of every word (`refl_k_q_a`; the shared load `q⁹` once, `refl_q`, and no
`refl_T`, the square of `T⁹` being `T¹⁸` as written); two loads of one frame have `(A B)³` tied to `T⁵⁴` at each ordered
pair (`bond_k_q_a_b`); and, closed, the load of `a ≠ q` is the cube of `q^k a q^(6-k)` behind `T¹²` (`cube_k_q_a`). Read
through the tree of the amalgam, a metatheorem and not a tie, that cube is the reflection of the host of the
conjugate, and with `q⁹` these are the three hosts the TriStar `F k q` stands on. The steps are lemmas in front of every word:
`pass_d_x_y` (`d⁶ x y ~ x y d⁶`), `ce_y_x` (`y³ x³ ~ x³ z³`), `turn_x_y_d` (`(x³ y³)³ ~ d¹⁸`), `mv_*` (a block `q⁶`
carried to the end of a bond word) and `lap54_q`. That a bond is exactly three, and that the hosts named are different,
are separations in a model, not ties. Every theorem names the lines it uses and depends on no axiom. -/

@[expose] public section

namespace Tristar3
namespace HostBonds

section TriStar
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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

include tri F B T K carry pullF pullB eBTF eBFT eFBT meet nest in
/-- the load `F⁹`, shared by the three frames at the host `F`, is a reflection: 3 steps -/
theorem refl_F (W : Word) :
    K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F W))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T W))))))))) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFBT)) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F W))))))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFBT)) (tri F F (tri F F (tri F F W)))))))) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFBT)) W))))))))

include tri F B T K carry pullF pullB eFTB eTFB eTBF meet nest in
/-- the block `B⁶` passes `F F`: 2 steps -/
theorem pass_B_F_F (W : Word) :
    K (tri B B (tri B B (tri B B (tri F F W)))) (tri F F (tri B B (tri B B (tri B B W)))) :=
  (Base6.trans meet nest pullF (Base6.symm meet nest pullF ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB)) (tri F F W))) (Base6.c3_of carry pullF pullB meet nest _ _ F F ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB)) W)))

include tri F B T K carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest in
/-- the block `F⁶` passes `B T`: 3 steps -/
theorem pass_F_B_T (W : Word) :
    K (tri F F (tri F F (tri F F (tri B T W)))) (tri B T (tri F F (tri F F (tri F F W)))) :=
  (Base6.trans meet nest pullF (Base6.trans meet nest pullF ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFTB)) (tri B T W)) (Base6.trans meet nest pullF (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B (tri B B T)) W) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri B B T) W) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.n23 carry pullF pullB meet nest B B B T W)))))) (Base6.trans meet nest pullF (carry _ _ B W ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFBT) (Base6.exch_of carry pullF pullB meet nest eFTB) (Base6.exch_of carry pullF pullB meet nest eBFT)) T)) (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T (tri T T (tri T T T)) W) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T T T (tri T T T) W) (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.n23 carry pullF pullB meet nest T T T T W)))))))) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.symm meet nest pullF ((Spine.Centre.lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF
  pullB meet nest eFBT)) W))))

end TriStar

#print axioms refl_F
#print axioms pass_B_F_F
#print axioms pass_F_B_T

end HostBonds
end Tristar3
