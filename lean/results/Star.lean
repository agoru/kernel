module

prelude
public import Base6
public import ENative

/-! The cube clause at two levels: `[Y [X X X] w] ~ [[X X X] Z w]` in front of every word `w`, the cube clause at `X`
read at the word `[X X X]` and regrouped.

- `star_frame`: at a frame, from the clause at `X`, a closed tie at its pivot as the prelude writes its exchanges, over the
  five lines that name no letter. The whitelist reads it as a chain: its premise is the prelude's exchange at the pivot
  `X` with `Y`, `X`, `Z` as the letters, so it is `star_BTF` with the letters named `Y`, `X`, `Z`; at a frame of other
  words it is a derived rule, the clause a binder;
- `star_BTF` and its five kin: at the letters, each from the prelude's exchange at that pivot (chains over the lines);
- `fold_BTF` and its five kin: the six folds `[b a w] ~ [a c w]`, `c` the twist of `b` at `a`, from the premise
  `[a a a] ~ a` (a derived rule: the premise is a binder);
- `star2_BTF`: at `J_2`, the cube of the cube of a letter, from the cube clause at the cubes (`ThmEN.cube_eBTF` at the
  pivot), and its five kin read from it: chains over the lines;
- `star_law`: the same over a relation that holds reflexivity, the meet, the nesting at `X` both ways and the clause in
  front of every word, and no cancellation: the regrouping takes none;
- `fold_law`: the fold at `X` over those rules and compatibility, from the premise `[X X X] ~ X`, the cube law's form
  of `fold_BTF`, with no cancellation.
The rules of `star_law` and `fold_law` are quantified premises beyond the eleven lines, so both are statements external to
the kernel: the premises of a derived rule are congruences. Read over the prelude at the letters they are `star_BTF` and `fold_BTF`.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

namespace Tristar3
namespace Star

section Frame
variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest

/-- at a frame: the clause at `X`, read in front of `w` (`Base6.exch_of`), regrouped on each side -/
theorem star_frame {X Y Z : Word} (h : K (tri Y X (tri X X X)) (tri X X (tri X Z X))) (w : Word) :
    K (tri Y (tri X X X) w) (tri (tri X X X) Z w) :=
  Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest Y X X X w)
    (Base6.trans meet nest pullF (Base6.exch_of carry pullF pullB meet nest h w)
      (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest X X X Z w)))

end Frame

section Letters
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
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
include carry pullF pullB meet nest

include eBTF in
/-- at the cube of `T`, the other letter `B`: `[B [T T T] w] ~ [[T T T] F w]` -/
theorem star_BTF (w : Word) : K (tri B (tri T T T) w) (tri (tri T T T) F w) :=
  star_frame carry pullF pullB meet nest eBTF w

include eFTB in
/-- at the cube of `T`, the other letter `F`: `[F [T T T] w] ~ [[T T T] B w]` -/
theorem star_FTB (w : Word) : K (tri F (tri T T T) w) (tri (tri T T T) B w) :=
  star_frame carry pullF pullB meet nest eFTB w

include eTFB in
/-- at the cube of `F`, the other letter `T`: `[T [F F F] w] ~ [[F F F] B w]` -/
theorem star_TFB (w : Word) : K (tri T (tri F F F) w) (tri (tri F F F) B w) :=
  star_frame carry pullF pullB meet nest eTFB w

include eBFT in
/-- at the cube of `F`, the other letter `B`: `[B [F F F] w] ~ [[F F F] T w]` -/
theorem star_BFT (w : Word) : K (tri B (tri F F F) w) (tri (tri F F F) T w) :=
  star_frame carry pullF pullB meet nest eBFT w

include eTBF in
/-- at the cube of `B`, the other letter `T`: `[T [B B B] w] ~ [[B B B] F w]` -/
theorem star_TBF (w : Word) : K (tri T (tri B B B) w) (tri (tri B B B) F w) :=
  star_frame carry pullF pullB meet nest eTBF w

include eFBT in
/-- at the cube of `B`, the other letter `F`: `[F [B B B] w] ~ [[B B B] T w]` -/
theorem star_FBT (w : Word) : K (tri F (tri B B B) w) (tri (tri B B B) T w) :=
  star_frame carry pullF pullB meet nest eFBT w

include eBTF in
/-- the fold at `T`: with `[T T T] ~ T`, `[B T w] ~ [T F w]`, the cube clause at the letters read through the premise -/
theorem fold_BTF (hT : K (tri T T T) T) (w : Word) : K (tri B T w) (tri T F w) :=
  Base6.trans meet nest pullF (carry _ _ B w (Base6.symm meet nest pullF hT))
    (Base6.trans meet nest pullF (star_BTF carry pullF pullB eBTF meet nest w)
      (Base6.c1_of carry pullF pullB meet nest _ _ F w hT))

include eFTB in
/-- the fold at `T`: with `[T T T] ~ T`, `[F T w] ~ [T B w]`, the cube clause at the letters read through the premise -/
theorem fold_FTB (hT : K (tri T T T) T) (w : Word) : K (tri F T w) (tri T B w) :=
  Base6.trans meet nest pullF (carry _ _ F w (Base6.symm meet nest pullF hT))
    (Base6.trans meet nest pullF (star_FTB carry pullF pullB eFTB meet nest w)
      (Base6.c1_of carry pullF pullB meet nest _ _ B w hT))

include eTFB in
/-- the fold at `F`: with `[F F F] ~ F`, `[T F w] ~ [F B w]`, the cube clause at the letters read through the premise -/
theorem fold_TFB (hF : K (tri F F F) F) (w : Word) : K (tri T F w) (tri F B w) :=
  Base6.trans meet nest pullF (carry _ _ T w (Base6.symm meet nest pullF hF))
    (Base6.trans meet nest pullF (star_TFB carry pullF pullB eTFB meet nest w)
      (Base6.c1_of carry pullF pullB meet nest _ _ B w hF))

include eBFT in
/-- the fold at `F`: with `[F F F] ~ F`, `[B F w] ~ [F T w]`, the cube clause at the letters read through the premise -/
theorem fold_BFT (hF : K (tri F F F) F) (w : Word) : K (tri B F w) (tri F T w) :=
  Base6.trans meet nest pullF (carry _ _ B w (Base6.symm meet nest pullF hF))
    (Base6.trans meet nest pullF (star_BFT carry pullF pullB eBFT meet nest w)
      (Base6.c1_of carry pullF pullB meet nest _ _ T w hF))

include eTBF in
/-- the fold at `B`: with `[B B B] ~ B`, `[T B w] ~ [B F w]`, the cube clause at the letters read through the premise -/
theorem fold_TBF (hB : K (tri B B B) B) (w : Word) : K (tri T B w) (tri B F w) :=
  Base6.trans meet nest pullF (carry _ _ T w (Base6.symm meet nest pullF hB))
    (Base6.trans meet nest pullF (star_TBF carry pullF pullB eTBF meet nest w)
      (Base6.c1_of carry pullF pullB meet nest _ _ F w hB))

include eFBT in
/-- the fold at `B`: with `[B B B] ~ B`, `[F B w] ~ [B T w]`, the cube clause at the letters read through the premise -/
theorem fold_FBT (hB : K (tri B B B) B) (w : Word) : K (tri F B w) (tri B T w) :=
  Base6.trans meet nest pullF (carry _ _ F w (Base6.symm meet nest pullF hB))
    (Base6.trans meet nest pullF (star_FBT carry pullF pullB eFBT meet nest w)
      (Base6.c1_of carry pullF pullB meet nest _ _ T w hB))

include eBTF eFTB eTFB eBFT eTBF eFBT in
/-- at `J_2 = [[T T T] [T T T] [T T T]]`: `[[B B B] J_2 w] ~ [J_2 [F F F] w]`, from the cube clause at the cubes -/
theorem star2_BTF (w : Word) :
    K (tri (tri B B B) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T T) (tri T T T) (tri T T T)) (tri F F F) w) :=
  star_frame carry pullF pullB meet nest (ThmEN.cube_eBTF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest (tri T T T)) w

include eBTF eFTB eTFB eBFT eTBF eFBT in
/-- at `J_2 = [[T T T] [T T T] [T T T]]`: `[[F F F] J_2 w] ~ [J_2 [B B B] w]` (`star2_BTF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem star2_FTB (w : Word) :
    K (tri (tri F F F) (tri (tri T T T) (tri T T T) (tri T T T)) w) (tri (tri (tri T T T) (tri T T T) (tri T T T)) (tri B B B) w) :=
  (star2_BTF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

include eBTF eFTB eTFB eBFT eTBF eFBT in
/-- at `J_2 = [[F F F] [F F F] [F F F]]`: `[[T T T] J_2 w] ~ [J_2 [B B B] w]` (`star2_BTF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem star2_TFB (w : Word) :
    K (tri (tri T T T) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F F) (tri F F F) (tri F F F)) (tri B B B) w) :=
  (star2_BTF carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

include eBTF eFTB eTFB eBFT eTBF eFBT in
/-- at `J_2 = [[F F F] [F F F] [F F F]]`: `[[B B B] J_2 w] ~ [J_2 [T T T] w]` (`star2_BTF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem star2_BFT (w : Word) :
    K (tri (tri B B B) (tri (tri F F F) (tri F F F) (tri F F F)) w) (tri (tri (tri F F F) (tri F F F) (tri F F F)) (tri T T T) w) :=
  (star2_BTF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

include eBTF eFTB eTFB eBFT eTBF eFBT in
/-- at `J_2 = [[B B B] [B B B] [B B B]]`: `[[T T T] J_2 w] ~ [J_2 [F F F] w]` (`star2_BTF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem star2_TBF (w : Word) :
    K (tri (tri T T T) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B B) (tri B B B) (tri B B B)) (tri F F F) w) :=
  (star2_BTF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

include eBTF eFTB eTFB eBFT eTBF eFBT in
/-- at `J_2 = [[B B B] [B B B] [B B B]]`: `[[F F F] J_2 w] ~ [J_2 [T T T] w]` (`star2_BTF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem star2_FBT (w : Word) :
    K (tri (tri F F F) (tri (tri B B B) (tri B B B) (tri B B B)) w) (tri (tri (tri B B B) (tri B B B) (tri B B B)) (tri T T T) w) :=
  (star2_BTF carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

end Letters

section Law
variable {Word : Type} {tri : Word → Word → Word → Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s p q : Word}, R s p → R s q → R p q)
include tie_refl tie_meet

/-- the meet at reflexivity -/
theorem back {p q : Word} (h : R p q) : R q p := tie_meet h (tie_refl p)

/-- the meet at the symmetry -/
theorem trans {p q s : Word} (h : R p q) (k : R q s) : R p s := tie_meet (back tie_refl tie_meet h) k

/-- over the nesting at `X`, both ways, and the clause at `X` in front of every word: no cancellation -/
theorem star_law {X Y Z : Word}
    (tie_N12_X : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 X) k3 k4) (tri k1 (tri k2 X k3) k4))
    (tie_N23_X : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 X k3) k4) (tri k1 k2 (tri X k3 k4)))
    (clause : ∀ (w : Word), R (tri Y X (tri X X w)) (tri X X (tri X Z w))) (w : Word) :
    R (tri Y (tri X X X) w) (tri (tri X X X) Z w) :=
  trans tie_refl tie_meet (tie_N23_X Y X X w)
    (trans tie_refl tie_meet (clause w)
      (back tie_refl tie_meet (trans tie_refl tie_meet (tie_N12_X X X Z w) (tie_N23_X X X Z w))))

/-- the fold at `X` over the cube law's rules it names, compatibility at the three places, the nesting at `X` both
ways and the clause at `X` in front of every word, with the premise `[X X X] ~ X`: `[Y X w] ~ [X Z w]`; `X` put as
`[X X X]`, `star_law`, `[X X X]` put back as `X`, no cancellation -/
theorem fold_law {X Y Z : Word}
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_X : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 X) k3 k4) (tri k1 (tri k2 X k3) k4))
    (tie_N23_X : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 X k3) k4) (tri k1 k2 (tri X k3 k4)))
    (clause : ∀ (w : Word), R (tri Y X (tri X X w)) (tri X X (tri X Z w)))
    (hX : R (tri X X X) X) (w : Word) :
    R (tri Y X w) (tri X Z w) :=
  trans tie_refl tie_meet (tie_cong (tie_refl Y) (back tie_refl tie_meet hX) (tie_refl w))
    (trans tie_refl tie_meet (star_law tie_refl tie_meet tie_N12_X tie_N23_X clause w)
      (tie_cong hX (tie_refl Z) (tie_refl w)))

end Law

end Star
end Tristar3

#print axioms Tristar3.Star.star_frame
#print axioms Tristar3.Star.star_BTF
#print axioms Tristar3.Star.star_FTB
#print axioms Tristar3.Star.star_TFB
#print axioms Tristar3.Star.star_BFT
#print axioms Tristar3.Star.star_TBF
#print axioms Tristar3.Star.star_FBT
#print axioms Tristar3.Star.star2_BTF
#print axioms Tristar3.Star.star2_FTB
#print axioms Tristar3.Star.star2_TFB
#print axioms Tristar3.Star.star2_BFT
#print axioms Tristar3.Star.star2_TBF
#print axioms Tristar3.Star.star2_FBT
#print axioms Tristar3.Star.fold_BTF
#print axioms Tristar3.Star.fold_FTB
#print axioms Tristar3.Star.fold_TFB
#print axioms Tristar3.Star.fold_BFT
#print axioms Tristar3.Star.fold_TBF
#print axioms Tristar3.Star.fold_FBT
#print axioms Tristar3.Star.back
#print axioms Tristar3.Star.trans
#print axioms Tristar3.Star.star_law
#print axioms Tristar3.Star.fold_law
