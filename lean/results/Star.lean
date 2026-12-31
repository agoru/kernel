module

prelude
public import Base6

/-! The cube clause at two levels: `[Y [X X X] w] ~ [[X X X] Z w]` in front of every word `w`, the cube clause at `X`
read at the word `[X X X]` and regrouped.

- `star_frame`: at a frame, from the clause at `X`, a closed tie at its pivot as the prelude writes its exchanges, over the
  five lines that name no letter. With `Y`, `X`, `Z` as the letters its premise is the prelude's exchange at the pivot
  `X`, and it is a chain; at a frame of other words it is a derived rule, the clause a binder;
- `star_BTF` and its five kin: at the letters, each from the prelude's exchange at that pivot (chains over the lines);
- `fold_BTF` and its five kin: the six folds `[b a w] ~ [a c w]`, `c` the twist of `b` at `a`, from the premise
  `[a a a] ~ a` (a derived rule: the premise is a binder);
- `star2_BTF`: at `J_2`, the cube of the cube of a letter, from the cube clause at the cubes (`ThmEN.cube_eBTF` at the
  pivot), and its five kin read from it: chains over the lines;
- `star_law`: the same over a relation that holds reflexivity, the meet, the nesting at `X` both ways and the clause in
  front of every word, and no cancellation: the regrouping takes none;
- `fold_law`: the fold at `X` over those rules and compatibility, from the premise `[X X X] ~ X`, the cube law's form
  of `fold_BTF`, with no cancellation.
- `star2_front`, `star2_law`: over the nesting both ways, compatibility at the middle and third places and the clauses at
  `X` both ways in front of every word, the clause at `[X X X]`, and the cube clause at `J_2 = [X X X]`,
  `[[Y Y Y] J_2 w] ~ [J_2 [Z Z Z] w]`, with no cancellation.
The rules of `star_law`, `fold_law`, `star2_front` and `star2_law` are quantified premises beyond the eleven lines, so all
four are no derived rules, whose premises are congruences. Read over the prelude at the
letters they are `star_BTF`, `fold_BTF` and `star2_BTF`.

The chains with no theorem below are in `restated/RestatedStar.lean`. -/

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

/-- the clause at `X` read at `[X X X]` from the clauses at `X` both ways, in front of every word: `[Y [X X X] V] ~
[[X X X] Z V]`, over the nesting both ways, compatibility at the middle and third places, and no cancellation -/
theorem star2_front {X Y Z : Word}
    (tie_c2 : ∀ {u v : Word} (a c : Word), R u v → R (tri a u c) (tri a v c))
    (tie_c3 : ∀ {u v : Word} (a b : Word), R u v → R (tri a b u) (tri a b v))
    (tie_N12 : ∀ (a b l d e : Word), R (tri (tri a b l) d e) (tri a (tri b l d) e))
    (tie_N23 : ∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e)))
    (cl1 : ∀ (w : Word), R (tri Y X w) (tri X Z w))
    (cl2 : ∀ (w : Word), R (tri Z X w) (tri X Y w)) (V : Word) :
    R (tri Y (tri X X X) V) (tri (tri X X X) Z V) :=
  trans tie_refl tie_meet (tie_N23 Y X X X V)
    (trans tie_refl tie_meet (cl1 (tri X X V))
      (trans tie_refl tie_meet (back tie_refl tie_meet (tie_N23 X Z X X V))
        (trans tie_refl tie_meet (tie_c2 X V (cl2 X))
          (trans tie_refl tie_meet (tie_N23 X X Y X V)
            (trans tie_refl tie_meet (tie_c3 X X (cl1 V))
              (back tie_refl tie_meet (trans tie_refl tie_meet (tie_N12 X X X Z V) (tie_N23 X X X Z V))))))))

/-- the cube clause at `J_2 = [X X X]`, `X` the cube of a letter: `[[Y Y Y] J_2 w] ~ [J_2 [Z Z Z] w]`, from the clauses
at `X` both ways, over the same rules as `star2_front`, with no cancellation: `star2_front`, then the cube of `Y` passed
over `J_2` one letter at a time -/
theorem star2_law {X Y Z : Word}
    (tie_c2 : ∀ {u v : Word} (a c : Word), R u v → R (tri a u c) (tri a v c))
    (tie_c3 : ∀ {u v : Word} (a b : Word), R u v → R (tri a b u) (tri a b v))
    (tie_N12 : ∀ (a b l d e : Word), R (tri (tri a b l) d e) (tri a (tri b l d) e))
    (tie_N23 : ∀ (a b c d e : Word), R (tri a (tri b c d) e) (tri a b (tri c d e)))
    (cl1 : ∀ (w : Word), R (tri Y X w) (tri X Z w))
    (cl2 : ∀ (w : Word), R (tri Z X w) (tri X Y w)) (w : Word) :
    R (tri (tri Y Y Y) (tri X X X) w) (tri (tri X X X) (tri Z Z Z) w) :=
  trans tie_refl tie_meet (trans tie_refl tie_meet (tie_N12 Y Y Y (tri X X X) w) (tie_N23 Y Y Y (tri X X X) w))
    (trans tie_refl tie_meet (tie_c3 Y Y (star2_front tie_refl tie_meet tie_c2 tie_c3 tie_N12 tie_N23 cl1 cl2 w))
      (trans tie_refl tie_meet (back tie_refl tie_meet (tie_N23 Y Y (tri X X X) Z w))
        (trans tie_refl tie_meet (tie_c2 Y w (star2_front tie_refl tie_meet tie_c2 tie_c3 tie_N12 tie_N23 cl1 cl2 Z))
          (trans tie_refl tie_meet (tie_N23 Y (tri X X X) Z Z w)
            (trans tie_refl tie_meet (star2_front tie_refl tie_meet tie_c2 tie_c3 tie_N12 tie_N23 cl1 cl2 (tri Z Z w))
              (back tie_refl tie_meet (tie_N23 (tri X X X) Z Z Z w)))))))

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
#print axioms Tristar3.Star.star2_front
#print axioms Tristar3.Star.star2_law
