module

prelude
public import SpineCentre

/-! The centre lemmas read at the six exchanges of the letters. Each theorem is one application of a lemma of
`SpineCentre` (`turn`, `turn_cube`, `lap`) at the exchanges it names, or a chain of a few of them at places; the
letters `F`, `B`, `T` are words, and the six exchanges are hypotheses, each the prelude's tie at its pivot, passed to
a lemma at every word by `Base6.exch_of`.

- **The turns, as strings**: the two cycles, each one word at the three pairs of loads: `T^3 F^3 ~ F^3 B^3 ~ B^3 T^3`
  (`turn1_a`, `turn1_b`, `turn1_c`) and `T^3 B^3 ~ B^3 F^3 ~ F^3 T^3` (`turn2_a`, `turn2_b`, `turn2_c`).
- **The turns, with the cubes as words** (`turn_cube`), named by the loads `q`, `r` of the exchange
  `p q^3 ~ q^3 r`: `turn_TF` (line `BTF`), `turn_FB` (`TFB`), `turn_BT` (`FBT`), `turn_TB` (`FTB`), `turn_BF` (`TBF`),
  `turn_FT` (`BFT`). Two turns of one cycle meet (`turn_cycle`: `F^3 T^3 ~ B^3 F^3`; `turn_cycle_mirror`:
  `B^3 T^3 ~ F^3 B^3`).
- **The laps** (`lap`): `lapF` (`F^6 ~ T^6`) and `lapB` (`B^6 ~ T^6`).
- **Ties built from turns and laps at places**, each a chain of the two: `prod12` (`R1 R2` is two laps), `square1`
  (`R1^2 ~ T^6 R2`), `cube1` (`R1^3` is three laps).

Every statement is over the core lines (`carry`, `pullF`, `pullB`, `meet`, `nest`) and the exchanges it names, with no
other hypothesis. No axiom.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

namespace Tristar3
namespace Spine
namespace Centre

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

section Head

variable {F B T : Word}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))

/-! ## The six readings of the centre lemma, as strings -/

include carry pullF pullB meet nest eTFB in
/-- `R1`: `T^3 F^3 ~ F^3 B^3` -/
theorem turn1_a (w : Word) : K (tri T T (tri T F (tri F F w))) (tri F F (tri F B (tri B B w))) :=
  turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eTFB) w

include carry pullF pullB meet nest eFBT in
/-- `R1`: `F^3 B^3 ~ B^3 T^3` (`turn1_a` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem turn1_b (w : Word) : K (tri F F (tri F B (tri B B w))) (tri B B (tri B T (tri T T w))) :=
  (turn1_a carry pullF pullB meet nest eFBT w)

include carry pullF pullB meet nest eBTF in
/-- `R1`: `B^3 T^3 ~ T^3 F^3`, the cycle closed (`turn1_a` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem turn1_c (w : Word) : K (tri B B (tri B T (tri T T w))) (tri T T (tri T F (tri F F w))) :=
  (turn1_a carry pullF pullB meet nest eBTF w)

include carry pullF pullB meet nest eTBF in
/-- `R2`: `T^3 B^3 ~ B^3 F^3` (`turn1_a` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem turn2_a (w : Word) : K (tri T T (tri T B (tri B B w))) (tri B B (tri B F (tri F F w))) :=
  (turn1_a carry pullF pullB meet nest eTBF w)

include carry pullF pullB meet nest eBFT in
/-- `R2`: `B^3 F^3 ~ F^3 T^3` (`turn1_a` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem turn2_b (w : Word) : K (tri B B (tri B F (tri F F w))) (tri F F (tri F T (tri T T w))) :=
  (turn1_a carry pullF pullB meet nest eBFT w)

include carry pullF pullB meet nest eFTB in
/-- `R2`: `F^3 T^3 ~ T^3 B^3`, the cycle closed (`turn1_a` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem turn2_c (w : Word) : K (tri F F (tri F T (tri T T w))) (tri T T (tri T B (tri B B w))) :=
  (turn1_a carry pullF pullB meet nest eFTB w)

/-! ## The six turns, with the cubes as words, and the two cycles -/

include carry pullF pullB meet nest eBTF in
/-- the kernel's `turn_TF`, at the cubes as words -/
theorem turn_TF (w : Word) : K (tri (tri B B B) (tri T T T) w) (tri (tri T T T) (tri F F F) w) :=
  turn_cube carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBTF) w

include carry pullF pullB meet nest eTFB in
/-- the kernel's `turn_FB`, at the cubes as words (`turn_TF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem turn_FB (w : Word) : K (tri (tri T T T) (tri F F F) w) (tri (tri F F F) (tri B B B) w) :=
  (turn_TF carry pullF pullB meet nest eTFB w)

include carry pullF pullB meet nest eFBT in
/-- the turn at the loads `B` and `T` (line `FBT`): the cube of `F` past the cube of `B` is the cube of `T` (`turn_TF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem turn_BT (Y : Word) : K (tri (tri F F F) (tri B B B) Y) (tri (tri B B B) (tri T T T) Y) :=
  (turn_TF carry pullF pullB meet nest eFBT Y)

include carry pullF pullB meet nest eFTB in
/-- the turn at the loads `T` and `B` (line `FTB`): the cube of `F` past the cube of `T` is the cube of `B` (`turn_TF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem turn_TB (Y : Word) : K (tri (tri F F F) (tri T T T) Y) (tri (tri T T T) (tri B B B) Y) :=
  (turn_TF carry pullF pullB meet nest eFTB Y)

include carry pullF pullB meet nest eTBF in
/-- the turn at the loads `B` and `F` (line `TBF`): the cube of `T` past the cube of `B` is the cube of `F` (`turn_TF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem turn_BF (Y : Word) : K (tri (tri T T T) (tri B B B) Y) (tri (tri B B B) (tri F F F) Y) :=
  (turn_TF carry pullF pullB meet nest eTBF Y)

include carry pullF pullB meet nest eBFT in
/-- the turn at the loads `F` and `T` (line `BFT`): the cube of `B` past the cube of `F` is the cube of `T` (`turn_TF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem turn_FT (Y : Word) : K (tri (tri B B B) (tri F F F) Y) (tri (tri F F F) (tri T T T) Y) :=
  (turn_TF carry pullF pullB meet nest eBFT Y)

include carry pullF pullB meet nest eFTB eTBF in
/-- two turns of one cycle meet: `F^3 T^3 ~ T^3 B^3 ~ B^3 F^3` -/
theorem turn_cycle (Y : Word) : K (tri (tri F F F) (tri T T T) Y) (tri (tri B B B) (tri F F F) Y) :=
  Base6.trans meet nest pullF (turn_TB carry pullF pullB meet nest eFTB Y) (turn_BF carry pullF pullB meet nest eTBF Y)

include carry pullF pullB meet nest eBTF eTFB in
/-- the mirror cycle: `B^3 T^3 ~ T^3 F^3 ~ F^3 B^3` (`turn_cycle` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem turn_cycle_mirror (Y : Word) : K (tri (tri B B B) (tri T T T) Y) (tri (tri F F F) (tri B B B) Y) :=
  (turn_cycle carry pullF pullB meet nest eBTF eTFB Y)

/-! ## The laps: three turns behind `F B^3`, and the frame -/

include carry pullF pullB meet nest eBTF eBFT eFBT in
/-- `F^6 ~ T^6`: `lap` at `(p, q, r) = (T, F, B)`, three turns behind the lap of `B`, pulled off -/
theorem lapF (w : Word) : K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  lap carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFBT) w

include carry pullF pullB meet nest eFTB eBFT eFBT in
/-- `B^6 ~ T^6`: `lap` at `(p, q, r) = (T, B, F)`, `lapF` at the frame that exchanges `F` and `B` (`lapF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lapB (w : Word) : K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  (lapF carry pullF pullB meet nest eFTB eFBT eBFT w)

/-! ## Ties built from turns and laps at places -/

include carry pullF pullB meet nest eFTB eBFT eFBT in
/-- `R1 R2 ~ T^12`: `F^3 T^3 ~ T^3 B^3` at place 3, then `B^6 ~ T^6` at place 6 -/
theorem prod12 (w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T B (tri B B w))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T
      (Six.shift6 carry pullF pullB meet nest (turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) B) T B (tri B B w)))
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
      (Base6.c3_of carry pullF pullB meet nest _ _ T T (lapB carry pullF pullB meet nest eFTB eBFT eFBT w))))

include carry pullF pullB meet nest eFTB eBFT in
/-- `R1^2 ~ T^6 R2`: `F^3 T^3 ~ T^3 B^3` at place 3, then `B^3 F^3 ~ F^3 T^3 ~ T^3 B^3` at place 6 -/
theorem square1 (w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F w))))))
      (tri T T (tri T T (tri T T (tri T T (tri T B (tri B B w)))))) :=
  Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T
      (Six.shift6 carry pullF pullB meet nest (turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) F) T F (tri F F w)))
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
      (Base6.c3_of carry pullF pullB meet nest _ _ T T
        (Base6.trans meet nest pullF (turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBFT) w)
          (turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eFTB) w)))))

include carry pullF pullB meet nest eBTF eFTB eBFT eFBT in
/-- `R1^3 ~ T^18`: `square1`, then `B^3 T^3 ~ T^3 F^3` at place 9, then `F^6 ~ T^6` at place 12 -/
theorem cube1 (w : Word) :
    K (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F (tri T T (tri T F (tri F F w)))))))))
      (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T w))))))))) :=
  Base6.trans meet nest pullF (square1 carry pullF pullB meet nest eFTB eBFT (tri T T (tri T F (tri F F w))))
  (Base6.trans meet nest pullF
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
      (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
        (Six.shift6 carry pullF pullB meet nest (turn carry pullF pullB meet nest (Base6.exch_of carry pullF pullB meet nest eBTF) F) T F (tri F F w))))))
    (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
      (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
        (Base6.c3_of carry pullF pullB meet nest _ _ T T (Base6.c3_of carry pullF pullB meet nest _ _ T T
          (lapF carry pullF pullB meet nest eBTF eBFT eFBT w))))))))

end Head

end Centre
end Spine
end Tristar3
