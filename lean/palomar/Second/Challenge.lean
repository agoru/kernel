module

/-!
# The derivations of the ternary kernel, continued: the turns and the cubes

This is the second Palomar entry of the derivations of the article "A self-similar ternary kernel: the laws of three
letters under one ternary product" (doi:10.5281/zenodo.25063756); the numbers are those of the article.
The derivations have three entries, which Palomar's cap of 1,000 lines on a Challenge file keeps apart: the first, in
`palomar/`, has the prelude's parts, the general lemmas, the centre, the clauses in front of every word and behind it,
the clauses at the cubes and at the fifth powers, the merge and the odd powers up to the ninth; the second, in
`palomar/Second/`, the turns, the odd powers from the eleventh to the 21st, the cubes against the turn and the cube
clause at two depths; the third, in `palomar/Third/`, the short strings, the folds at a letter congruent to its cube and
the far clauses.

The kernel has one ternary operation `[u c w]`, here `tri u c w`, on a sort of words, three letters and one relation
`~`, here `K`; a pair `u ~ v` is a tie. Its prelude is twelve laws (Definition 2.4). Here, as in the article's
formalization, the sort of words, the operation, the letters and the relation are variables, and the laws are
hypotheses: no type of words is declared, so there is no recursor and no induction to use, and no statement names an
empty word. Every theorem below is a derivation: its hypotheses are laws, written as the prelude writes them and under
its names, word variables and, for a derived rule, ties of words; its conclusion is a tie. The file defines nothing. The
signature and the laws are variables, declared at the head of each section, and each theorem includes the laws it takes,
and no others.

The twelve laws, over the words `Word`, the operation `tri`, the letters `F`, `B`, `T` and the relation `K` (the article
prints the letters `T`, `F`, `B` as `x`, `y`, `z`, and the exchanges `eBTF`, `eFTB`, `eTFB`, `eBFT`, `eTBF`, `eFBT` as
`ezxy`, `eyxz`, `exyz`, `ezyx`, `exzy`, `eyzx`): compatibility and cancellation in the middle place (`pushM`, `pullM`),
symmetry (`sym`), the six exchanges, each a closed tie at its pivot, `[p q [q q q]] ~ [q q [q r q]]` with front `p`,
cube `q` and back `r`, one for each order of the letters, associativity and its second link (`nest`, `tsen`), and
transitivity (`trans`).

The theorems are grouped under the statements of the article that they formalize:

* The turns at the letters (Corollary 3.4).
* The odd powers from the eleventh to the 21st (Derived rule 3.7; Metatheorem C.2, item 4).
* The cubes against the turn (Proposition 5.5).
* The cube clause at two depths (Derived rule 5.12; Metatheorem 5.11, item 3).

The proofs in `Solution` use no axiom. Palomar's checkers read the core library of Lean that the exported environment
carries, so the configuration permits its three standard axioms; no theorem here depends on any.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace TernaryKernel

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v)
variable (sym : ∀ (a b : Word), K a b → K b a)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e)))
variable (trans : ∀ (a b c : Word), K a b → K b c → K a c)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
variable (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))

/-! ## The turns at the letters (Corollary 3.4)

Here `L` is `T^6`, that is `x^6`. The turns as strings, `T^3 F^3 ~ F^3 B^3 ~ B^3 T^3` (`Spine.Centre.turn1_a`,
`turn1_b`, `turn1_c`) and `T^3 B^3 ~ B^3 F^3 ~ F^3 T^3` (`turn2_a`, `turn2_b`, `turn2_c`); the turns with each cube as
one word (`Spine.Centre.turn_TF` and its kin), two of one cycle meeting (`turn_cycle`, `turn_cycle_mirror`); the sixth
powers (`Spine.Centre.lapF`, `lapB`); the products of turns (`Spine.Centre.prod12`, `square1`, `cube1`). The loops: a
turn `a^3 b^3` conjugated by `b^k`, `k = 0, 1, 2`, is the string `b^k a^3 b^(3-k)`. With `V_1`, `V_2`, `V_3` such
strings, a word `U` of three letters other than a cube has `U U V_2 V_1 w ~ V_1 V_2 L w` at the 18 words with a repeated
letter (`Loops.square_*`) and `U U V_3 V_2 V_1 w ~ V_1 V_2 V_3 L w` at the 6 words of three different letters
(`Loops.hexagon_*`); the article reads the `V_i` as turns at one host. A turn, conjugated so, followed by its reverse,
conjugated alike, is `L^2` (`Loops.back_*`, not in the corollary). `Loops.lap_*` and `Loops.turn_*` are
`Spine.Centre.lapF`, `lapB`, `turn_FB` and `turn_TF` again, with all six exchanges as hypotheses. Each is
`Tristar3.Restated.<name>`. -/

section
include tri F B T K pushM pullM sym nest tsen trans eFTB
theorem Spine.Centre.turn2_c (w : Word) : K (tri F F (tri F T (tri T T w))) (tri T T (tri T B (tri B B w))) := sorry
theorem Spine.Centre.turn_TB (Y : Word) : K (tri (tri F F F) (tri T T T) Y) (tri (tri T T T) (tri B B B) Y) := sorry
end

include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB in
theorem Spine.Centre.turn_cycle_mirror (Y : Word) : K (tri (tri B B B) (tri T T T) Y) (tri (tri F F F) (tri B B B) Y)
    := sorry

section
include tri F B T K pushM pullM sym nest tsen trans eBTF
theorem Spine.Centre.turn1_c (w : Word) : K (tri B B (tri B T (tri T T w))) (tri T T (tri T F (tri F F w))) := sorry
theorem Spine.Centre.turn_TF (w : Word) : K (tri (tri B B B) (tri T T T) w) (tri (tri T T T) (tri F F F) w) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB
theorem Spine.Centre.turn1_a (w : Word) : K (tri T T (tri T F (tri F F w))) (tri F F (tri F B (tri B B w))) := sorry
theorem Spine.Centre.turn_FB (w : Word) : K (tri (tri T T T) (tri F F F) w) (tri (tri F F F) (tri B B B) w) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFBT
theorem Spine.Centre.turn1_b (w : Word) : K (tri F F (tri F B (tri B B w))) (tri B B (tri B T (tri T T w))) := sorry
theorem Spine.Centre.turn_BT (Y : Word) : K (tri (tri F F F) (tri B B B) Y) (tri (tri B B B) (tri T T T) Y) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT
theorem Spine.Centre.turn2_b (w : Word) : K (tri B B (tri B F (tri F F w))) (tri F F (tri F T (tri T T w))) := sorry
theorem Spine.Centre.turn_FT (Y : Word) : K (tri (tri B B B) (tri F F F) Y) (tri (tri F F F) (tri T T T) Y) := sorry
end

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eFBT in
theorem Spine.Centre.cube1 (w : Word) : K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F (tri T T (tri T F (tri
    F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sorry

section
include tri F B T K pushM pullM sym nest tsen trans eTBF
theorem Spine.Centre.turn_BF (Y : Word) : K (tri (tri T T T) (tri B B B) Y) (tri (tri B B B) (tri F F F) Y) := sorry
theorem Spine.Centre.turn2_a (w : Word) : K (tri T T (tri T B (tri B B w))) (tri B B (tri B F (tri F F w))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT
theorem Spine.Centre.prod12 (w : Word) : K (tri T T (tri T F (tri F F (tri T T (tri T B (tri B B w)))))) (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Spine.Centre.lapB (w : Word) : K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) := sorry
end

include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT in
theorem Spine.Centre.square1 (w : Word) : K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F w)))))) (tri T T
    (tri T T (tri T T (tri T T (tri T B (tri B B w)))))) := sorry

include tri F B T K pushM pullM sym nest tsen trans eFTB eTBF in
theorem Spine.Centre.turn_cycle (Y : Word) : K (tri (tri F F F) (tri T T T) Y) (tri (tri B B B) (tri F F F) Y) :=
    sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eFBT in
theorem Spine.Centre.lapF (w : Word) : K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) := sorry

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem Loops.back_F2 (w : Word) : K (tri F F (tri (tri T T T) F (tri F F (tri (tri B B B) F w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.back_B1 (w : Word) : K (tri B (tri F F F) (tri B B (tri B (tri T T T) (tri B B w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.lap_F (w : Word) : K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) := sorry
theorem Loops.square_BBT (w : Word) : K (tri (tri B B T) (tri B B T) (tri (tri F F F) (tri B B B) (tri B B (tri (tri F
    F F) B w)))) (tri B B (tri (tri F F F) B (tri (tri F F F) (tri B B B) (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.back_B2 (w : Word) : K (tri B B (tri (tri F F F) B (tri B B (tri (tri T T T) B w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_TTB (w : Word) : K (tri (tri T T B) (tri T T B) (tri (tri F F F) (tri T T T) (tri T T (tri (tri F
    F F) T w)))) (tri T T (tri (tri F F F) T (tri (tri F F F) (tri T T T) (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.back_F0 (w : Word) : K (tri (tri T T T) (tri F F F) (tri (tri B B B) (tri F F F) w)) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_FTF (w : Word) : K (tri (tri F T F) (tri F T F) (tri F F (tri (tri T T T) F (tri F (tri B B B)
    (tri F F w))))) (tri F (tri B B B) (tri F F (tri F F (tri (tri T T T) F (tri T T (tri T T (tri T T w))))))) :=
    sorry
theorem Loops.hexagon_BTF (w : Word) : K (tri (tri B T F) (tri B T F) (tri F F (tri (tri T T T) F (tri F (tri T T T)
    (tri F F (tri (tri T T T) (tri F F F) w)))))) (tri (tri T T T) (tri F F F) (tri F (tri T T T) (tri F F (tri F F
    (tri (tri T T T) F (tri T T (tri T T (tri T T w)))))))) := sorry
theorem Loops.back_T2 (w : Word) : K (tri T T (tri (tri B B B) T (tri T T (tri (tri F F F) T w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_FBB (w : Word) : K (tri (tri F B B) (tri F B B) (tri B (tri F F F) (tri B B (tri (tri T T T) (tri
    B B B) w)))) (tri (tri T T T) (tri B B B) (tri B (tri F F F) (tri B B (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_BTB (w : Word) : K (tri (tri B T B) (tri B T B) (tri B B (tri (tri T T T) B (tri B (tri F F F)
    (tri B B w))))) (tri B (tri F F F) (tri B B (tri B B (tri (tri T T T) B (tri T T (tri T T (tri T T w))))))) :=
    sorry
theorem Loops.back_B0 (w : Word) : K (tri (tri F F F) (tri B B B) (tri (tri T T T) (tri B B B) w)) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.hexagon_BFT (w : Word) : K (tri (tri B F T) (tri B F T) (tri T T (tri (tri F F F) T (tri T (tri F F F)
    (tri T T (tri (tri F F F) (tri T T T) w)))))) (tri (tri F F F) (tri T T T) (tri T (tri F F F) (tri T T (tri T T
    (tri (tri F F F) T (tri T T (tri T T (tri T T w)))))))) := sorry
theorem Loops.square_BFB (w : Word) : K (tri (tri B F B) (tri B F B) (tri B B (tri (tri F F F) B (tri B (tri T T T)
    (tri B B w))))) (tri B (tri T T T) (tri B B (tri B B (tri (tri F F F) B (tri T T (tri T T (tri T T w))))))) :=
    sorry
theorem Loops.square_TFT (w : Word) : K (tri (tri T F T) (tri T F T) (tri T T (tri (tri F F F) T (tri T (tri B B B)
    (tri T T w))))) (tri T (tri B B B) (tri T T (tri T T (tri (tri F F F) T (tri T T (tri T T (tri T T w))))))) :=
    sorry
theorem Loops.square_FFT (w : Word) : K (tri (tri F F T) (tri F F T) (tri (tri B B B) (tri F F F) (tri F F (tri (tri B
    B B) F w)))) (tri F F (tri (tri B B B) F (tri (tri B B B) (tri F F F) (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_TBB (w : Word) : K (tri (tri T B B) (tri T B B) (tri B (tri T T T) (tri B B (tri (tri F F F) (tri
    B B B) w)))) (tri (tri F F F) (tri B B B) (tri B (tri T T T) (tri B B (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_BTT (w : Word) : K (tri (tri B T T) (tri B T T) (tri T (tri B B B) (tri T T (tri (tri F F F) (tri
    T T T) w)))) (tri (tri F F F) (tri T T T) (tri T (tri B B B) (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_BBF (w : Word) : K (tri (tri B B F) (tri B B F) (tri (tri T T T) (tri B B B) (tri B B (tri (tri T
    T T) B w)))) (tri B B (tri (tri T T T) B (tri (tri T T T) (tri B B B) (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.lap_B (w : Word) : K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) := sorry
theorem Loops.back_F1 (w : Word) : K (tri F (tri T T T) (tri F F (tri F (tri B B B) (tri F F w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.hexagon_FTB (w : Word) : K (tri (tri F T B) (tri F T B) (tri (tri T T T) (tri F F F) (tri F F (tri (tri
    B B B) F (tri F (tri B B B) (tri F F w)))))) (tri F (tri B B B) (tri F F (tri F F (tri (tri B B B) F (tri (tri T T
    T) (tri F F F) (tri T T (tri T T (tri T T w)))))))) := sorry
theorem Loops.square_FBF (w : Word) : K (tri (tri F B F) (tri F B F) (tri F F (tri (tri B B B) F (tri F (tri T T T)
    (tri F F w))))) (tri F (tri T T T) (tri F F (tri F F (tri (tri B B B) F (tri T T (tri T T (tri T T w))))))) :=
    sorry
theorem Loops.hexagon_FBT (w : Word) : K (tri (tri F B T) (tri F B T) (tri T T (tri (tri B B B) T (tri T (tri B B B)
    (tri T T (tri (tri B B B) (tri T T T) w)))))) (tri (tri B B B) (tri T T T) (tri T (tri B B B) (tri T T (tri T T
    (tri (tri B B B) T (tri T T (tri T T (tri T T w)))))))) := sorry
theorem Loops.square_FTT (w : Word) : K (tri (tri F T T) (tri F T T) (tri T (tri F F F) (tri T T (tri (tri B B B) (tri
    T T T) w)))) (tri (tri B B B) (tri T T T) (tri T (tri F F F) (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_TTF (w : Word) : K (tri (tri T T F) (tri T T F) (tri (tri B B B) (tri T T T) (tri T T (tri (tri B
    B B) T w)))) (tri T T (tri (tri B B B) T (tri (tri B B B) (tri T T T) (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.back_T1 (w : Word) : K (tri T (tri B B B) (tri T T (tri T (tri F F F) (tri T T w)))) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.hexagon_TFB (w : Word) : K (tri (tri T F B) (tri T F B) (tri (tri F F F) (tri T T T) (tri T T (tri (tri
    B B B) T (tri T (tri B B B) (tri T T w)))))) (tri T (tri B B B) (tri T T (tri T T (tri (tri B B B) T (tri (tri F F
    F) (tri T T T) (tri T T (tri T T (tri T T w)))))))) := sorry
theorem Loops.square_FFB (w : Word) : K (tri (tri F F B) (tri F F B) (tri (tri T T T) (tri F F F) (tri F F (tri (tri T
    T T) F w)))) (tri F F (tri (tri T T T) F (tri (tri T T T) (tri F F F) (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_BFF (w : Word) : K (tri (tri B F F) (tri B F F) (tri F (tri B B B) (tri F F (tri (tri T T T) (tri
    F F F) w)))) (tri (tri T T T) (tri F F F) (tri F (tri B B B) (tri F F (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.back_T0 (w : Word) : K (tri (tri B B B) (tri T T T) (tri (tri F F F) (tri T T T) w)) (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_TFF (w : Word) : K (tri (tri T F F) (tri T F F) (tri F (tri T T T) (tri F F (tri (tri B B B) (tri
    F F F) w)))) (tri (tri B B B) (tri F F F) (tri F (tri T T T) (tri F F (tri T T (tri T T (tri T T w)))))) := sorry
theorem Loops.square_TBT (w : Word) : K (tri (tri T B T) (tri T B T) (tri T T (tri (tri B B B) T (tri T (tri F F F)
    (tri T T w))))) (tri T (tri F F F) (tri T T (tri T T (tri (tri B B B) T (tri T T (tri T T (tri T T w))))))) :=
    sorry
theorem Loops.turn_FB (w : Word) : K (tri (tri T T T) (tri F F F) w) (tri (tri F F F) (tri B B B) w) := sorry
theorem Loops.hexagon_TBF (w : Word) : K (tri (tri T B F) (tri T B F) (tri (tri B B B) (tri T T T) (tri T T (tri (tri
    F F F) T (tri T (tri F F F) (tri T T w)))))) (tri T (tri F F F) (tri T T (tri T T (tri (tri F F F) T (tri (tri B B
    B) (tri T T T) (tri T T (tri T T (tri T T w)))))))) := sorry
theorem Loops.turn_TF (w : Word) : K (tri (tri B B B) (tri T T T) w) (tri (tri T T T) (tri F F F) w) := sorry
end

/-! ## The odd powers from the eleventh to the 21st (Derived rule 3.7; Metatheorem C.2, item 4)

The clauses at the `m`-th powers of the letters, `m = 11, 13, ..., 21`, in front of every word (`lvl<m>_*`); those up to
the ninth, with the step of two powers, are in the first entry, `palomar/`. Each is
`Tristar3.Restated.LinearLevels.<name>`. -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem LinearLevels.lvl11_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F
    F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))) w)) := sorry
theorem LinearLevels.lvl11_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T
    T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))) w)) := sorry
theorem LinearLevels.lvl11_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B
    B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))) w)) := sorry
theorem LinearLevels.lvl11_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T
    T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T
    (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))) w)) := sorry
theorem LinearLevels.lvl11_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B
    B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B
    (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))) w)) := sorry
theorem LinearLevels.lvl11_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F
    F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F
    (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))) w)) := sorry
theorem LinearLevels.lvl13_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
    sorry
theorem LinearLevels.lvl13_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
    sorry
theorem LinearLevels.lvl13_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
    sorry
theorem LinearLevels.lvl13_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
    sorry
theorem LinearLevels.lvl13_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
    sorry
theorem LinearLevels.lvl13_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
    sorry
theorem LinearLevels.lvl15_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F
    F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) := sorry
theorem LinearLevels.lvl15_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T
    T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) := sorry
theorem LinearLevels.lvl15_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B
    B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) := sorry
theorem LinearLevels.lvl15_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T
    T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) := sorry
theorem LinearLevels.lvl15_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B
    B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) := sorry
theorem LinearLevels.lvl15_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F
    F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) := sorry
theorem LinearLevels.lvl17_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) := sorry
theorem LinearLevels.lvl17_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) := sorry
theorem LinearLevels.lvl17_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) := sorry
theorem LinearLevels.lvl17_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) := sorry
theorem LinearLevels.lvl17_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) := sorry
theorem LinearLevels.lvl17_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B B)))))))) w)) := sorry
theorem LinearLevels.lvl19_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) w)) := sorry
theorem LinearLevels.lvl19_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) w)) := sorry
theorem LinearLevels.lvl19_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) w)) := sorry
theorem LinearLevels.lvl19_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) w)) := sorry
theorem LinearLevels.lvl19_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) w)) := sorry
theorem LinearLevels.lvl19_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B))))))))) w)) := sorry
theorem LinearLevels.lvl21_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F
    F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))))
    (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) := sorry
theorem LinearLevels.lvl21_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B (tri B B B)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T
    T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))))
    (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) := sorry
theorem LinearLevels.lvl21_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B
    B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))
    (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) := sorry
theorem LinearLevels.lvl21_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F (tri F F F)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T
    T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))))
    (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) := sorry
theorem LinearLevels.lvl21_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B
    B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))))
    (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri F
    F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) := sorry
theorem LinearLevels.lvl21_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri
    T T (tri T T (tri T T T)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F
    F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))))
    (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri B
    B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) := sorry
end

/-! ## The cubes against the turn (Proposition 5.5)

At word variables: the cube of a letter reverses the turn of the two others (`rev_*`), and so does its ninth power, the
half twist (`revd_*`). The level `s_3`, each letter replaced by its cube, keeps the turn up to `L^2`, `p^9 q^9 w ~ p^3
q^3 p^12 w` (`keep_*`), and the images under `s_3` of a turn and of the step `r^2` of the cycle of a letter commute,
`p^9 q^9 r^6 w ~ r^6 p^9 q^9 w` (`comm_*`). Last, `q^15 a w ~ q^3 r^12 a w` (`sc35_*`) and `q^25 a w ~ q r^24 a w`
(`sc55_*`). Each is stated at every member of its permutation family, and is `Tristar3.Restated.CubeTurns.<name>`. -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem CubeTurns.sc55_TB (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) := sorry
theorem CubeTurns.revd_BFT (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri T T (tri T a
    w)))))))) (tri T T (tri T F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) := sorry
theorem CubeTurns.sc35_TB (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a
    w)))))))) (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) := sorry
theorem CubeTurns.revd_TBF (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri F F (tri F a
    w)))))))) (tri F F (tri F B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) := sorry
theorem CubeTurns.revd_FBT (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri T T (tri T a
    w)))))))) (tri T T (tri T B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) := sorry
theorem CubeTurns.comm_FT_F (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T
    (tri T T (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F T (tri T T (tri T T (tri T T (tri T T w)))))))))))) := sorry
theorem CubeTurns.comm_FB_F (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B
    (tri B B (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))) := sorry
theorem CubeTurns.sc55_FT (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) := sorry
theorem CubeTurns.revd_FTB (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri B B (tri B a
    w)))))))) (tri B B (tri B T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) := sorry
theorem CubeTurns.keep_BT (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri
    T T w))))))))) (tri B B (tri B T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
    sorry
theorem CubeTurns.comm_BT_B (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T
    (tri T T (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B T (tri T T (tri T T (tri T T (tri T T w)))))))))))) := sorry
theorem CubeTurns.comm_BF_F (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B
    (tri B F (tri F F (tri F F (tri F F (tri F F w)))))))))))) := sorry
theorem CubeTurns.rev_BFT (a w : Word) : K (tri B B (tri B F (tri F F (tri T T (tri T a w))))) (tri T T (tri T F (tri
    F F (tri B B (tri B a w))))) := sorry
theorem CubeTurns.revd_TFB (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri B B (tri B a
    w)))))))) (tri B B (tri B F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) := sorry
theorem CubeTurns.comm_FB_B (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F
    (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))) := sorry
theorem CubeTurns.revd_BTF (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri F F (tri F a
    w)))))))) (tri F F (tri F T (tri T T (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) := sorry
theorem CubeTurns.sc55_BT (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) := sorry
theorem CubeTurns.comm_TF_B (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F
    (tri F F (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T
    (tri T F (tri F F (tri F F (tri F F (tri F F w)))))))))))) := sorry
theorem CubeTurns.comm_TB_B (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri T T
    (tri T B (tri B B (tri B B (tri B B (tri B B w)))))))))))) := sorry
theorem CubeTurns.keep_BF (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri
    F F w))))))))) (tri B B (tri B F (tri F F (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w))))))))) :=
    sorry
theorem CubeTurns.comm_BT_F (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T
    (tri T T (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri B B
    (tri B T (tri T T (tri T T (tri T T (tri T T w)))))))))))) := sorry
theorem CubeTurns.comm_BT_T (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B
    (tri B T (tri T T (tri T T (tri T T (tri T T w)))))))))))) := sorry
theorem CubeTurns.rev_TFB (a w : Word) : K (tri T T (tri T F (tri F F (tri B B (tri B a w))))) (tri B B (tri B F (tri
    F F (tri T T (tri T a w))))) := sorry
theorem CubeTurns.keep_FB (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri
    B B w))))))))) (tri F F (tri F B (tri B B (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
    sorry
theorem CubeTurns.comm_FT_T (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F
    (tri F T (tri T T (tri T T (tri T T (tri T T w)))))))))))) := sorry
theorem CubeTurns.comm_TB_T (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B
    (tri B B (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T B (tri B B (tri B B (tri B B (tri B B w)))))))))))) := sorry
theorem CubeTurns.sc55_TF (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T T (tri T T (tri T T (tri T a w))))))))))))) (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) := sorry
theorem CubeTurns.sc35_FB (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a
    w)))))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w)))))))) := sorry
theorem CubeTurns.rev_BTF (a w : Word) : K (tri B B (tri B T (tri T T (tri F F (tri F a w))))) (tri F F (tri F T (tri
    T T (tri B B (tri B a w))))) := sorry
theorem CubeTurns.rev_FBT (a w : Word) : K (tri F F (tri F B (tri B B (tri T T (tri T a w))))) (tri T T (tri T B (tri
    B B (tri F F (tri F a w))))) := sorry
theorem CubeTurns.sc35_BF (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a
    w)))))))) (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) := sorry
theorem CubeTurns.sc55_BF (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) := sorry
theorem CubeTurns.comm_FB_T (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B
    (tri B B (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri F F
    (tri F B (tri B B (tri B B (tri B B (tri B B w)))))))))))) := sorry
theorem CubeTurns.comm_FT_B (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T
    (tri T T (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri F F
    (tri F T (tri T T (tri T T (tri T T (tri T T w)))))))))))) := sorry
theorem CubeTurns.rev_TBF (a w : Word) : K (tri T T (tri T B (tri B B (tri F F (tri F a w))))) (tri F F (tri F B (tri
    B B (tri T T (tri T a w))))) := sorry
theorem CubeTurns.keep_TF (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri
    F F w))))))))) (tri T T (tri T F (tri F F (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sorry
theorem CubeTurns.comm_TB_F (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B
    (tri B B (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T
    (tri T B (tri B B (tri B B (tri B B (tri B B w)))))))))))) := sorry
theorem CubeTurns.keep_FT (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri
    T T w))))))))) (tri F F (tri F T (tri T T (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w))))))))) :=
    sorry
theorem CubeTurns.keep_TB (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri
    B B w))))))))) (tri T T (tri T B (tri B B (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
    sorry
theorem CubeTurns.comm_BF_B (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F
    (tri F F (tri B B (tri B B (tri B B w)))))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B F (tri F F (tri F F (tri F F (tri F F w)))))))))))) := sorry
theorem CubeTurns.comm_TF_T (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F
    (tri F F (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    (tri T F (tri F F (tri F F (tri F F (tri F F w)))))))))))) := sorry
theorem CubeTurns.sc55_FB (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F (tri F a w))))))))))))) (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a w))))))))))))) := sorry
theorem CubeTurns.rev_FTB (a w : Word) : K (tri F F (tri F T (tri T T (tri B B (tri B a w))))) (tri B B (tri B T (tri
    T T (tri F F (tri F a w))))) := sorry
theorem CubeTurns.comm_TF_F (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F
    (tri F F (tri F F (tri F F (tri F F w)))))))))))) (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri T T
    (tri T F (tri F F (tri F F (tri F F (tri F F w)))))))))))) := sorry
theorem CubeTurns.sc35_BT (a w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B a
    w)))))))) (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) := sorry
theorem CubeTurns.comm_BF_T (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F
    (tri F F (tri T T (tri T T (tri T T w)))))))))))) (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri B B
    (tri B F (tri F F (tri F F (tri F F (tri F F w)))))))))))) := sorry
theorem CubeTurns.sc35_FT (a w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a
    w)))))))) (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a w)))))))) := sorry
theorem CubeTurns.sc35_TF (a w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T a
    w)))))))) (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F a w)))))))) := sorry
end

/-! ## The cube clause at two depths (Derived rule 5.12; Metatheorem 5.11, item 3)

At a frame `X`, `Y`, `Z`, from the clause at `X` as a closed tie at its pivot, `[Y [X X X] w] ~ [[X X X] Z w]`
(`star_frame`), and at the letters from the exchanges (`star_BTF` and its kin): Derived rule 5.12. At the letters, with
`J_1 = [a a a]` and `c` the twist of `b` at `a`, the cube clause at `J_2 = [J_1 J_1 J_1]`, `[[b b b] J_2 w] ~ [J_2 [c c
c] w]` (`star2_BTF` and its kin): the congruence of Metatheorem 5.11, item 3. Each is `Tristar3.Restated.Star.<name>`.
-/

include tri K pushM pullM sym nest tsen trans in
theorem Star.star_frame {X Y Z : Word} (h : K (tri Y X (tri X X X)) (tri X X (tri X Z X))) (w : Word) : K (tri Y (tri
    X X X) w) (tri (tri X X X) Z w) := sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Star.star_BTF (w : Word) : K (tri B (tri T T T) w) (tri (tri T T T) F w) := sorry

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem Star.star2_FTB (w : Word) : K (tri (tri F F F) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T
    T) (tri T T T) (tri T T T)) (tri B B B) w) := sorry
theorem Star.star2_FBT (w : Word) : K (tri (tri F F F) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B
    B) (tri B B B) (tri B B B)) (tri T T T) w) := sorry
theorem Star.star2_BFT (w : Word) : K (tri (tri B B B) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F
    F) (tri F F F) (tri F F F)) (tri T T T) w) := sorry
theorem Star.star2_BTF (w : Word) : K (tri (tri B B B) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T
    T) (tri T T T) (tri T T T)) (tri F F F) w) := sorry
theorem Star.star2_TFB (w : Word) : K (tri (tri T T T) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F
    F) (tri F F F) (tri F F F)) (tri B B B) w) := sorry
theorem Star.star2_TBF (w : Word) : K (tri (tri T T T) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B
    B) (tri B B B) (tri B B B)) (tri F F F) w) := sorry
end

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Star.star_FTB (w : Word) : K (tri F (tri T T T) w) (tri (tri T T T) B w) := sorry

include tri F B T K pushM pullM sym nest tsen trans eBFT in
theorem Star.star_BFT (w : Word) : K (tri B (tri F F F) w) (tri (tri F F F) T w) := sorry

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Star.star_TFB (w : Word) : K (tri T (tri F F F) w) (tri (tri F F F) B w) := sorry

include tri F B T K pushM pullM sym nest tsen trans eTBF in
theorem Star.star_TBF (w : Word) : K (tri T (tri B B B) w) (tri (tri B B B) F w) := sorry

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Star.star_FBT (w : Word) : K (tri F (tri B B B) w) (tri (tri B B B) T w) := sorry

end

end TernaryKernel
