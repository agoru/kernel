module

prelude
public import ApartCollapse

/-! The three letters apart, read by rules alone. The three points are the three letters, and what moves them is a cube:
the row `[p q [q q w]] ~ [q q [q r w]]` says that the cube of `q` takes the letter `r` to the letter `p`. The rows are
chains at a word variable `w`: six are the exchanges at every word, and `row_self` writes the row of a letter with
itself, the same string on both sides. A tie of two letters, read through the rows, gives the next tie of two letters
around the turn, and the third gives the first: three derived rules. No statement here says that two letters are not
tied, and none can: every premise and every conclusion is a tie. The chains with no theorem below are in
`restated/RestatedLettersApart.lean`. -/

@[expose] public section

namespace Tristar3
namespace LettersApart

variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest

variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))

include eTFB in
/-- `F ~ B` gives `B ~ T`: the cube of `F` keeps `F` and takes `B` to `T`, so `F ~ T`, and `F ~ B` -/
theorem turn_FB_BT (h : K F B) : K B T :=
  have k : K F T := ApartCollapse.conj meet nest pullF pullB carry F T F B F F (Base6.refl meet nest pullF _) eTFB h
  Base6.trans meet nest pullF (Base6.symm meet nest pullF h) k
include eFBT in
/-- `B ~ T` gives `T ~ F`, at the cube of `B` -/
theorem turn_BT_TF (h : K B T) : K T F :=
  have k : K B F := ApartCollapse.conj meet nest pullF pullB carry B F B T B B (Base6.refl meet nest pullF _) eFBT h
  Base6.trans meet nest pullF (Base6.symm meet nest pullF h) k
include eBTF in
/-- `T ~ F` gives `F ~ B`, at the cube of `T` -/
theorem turn_TF_FB (h : K T F) : K F B :=
  have k : K T B := ApartCollapse.conj meet nest pullF pullB carry T B T F T T (Base6.refl meet nest pullF _) eBTF h
  Base6.trans meet nest pullF (Base6.symm meet nest pullF h) k

end LettersApart
end Tristar3
