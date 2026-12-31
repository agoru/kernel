module

prelude

/-! The cancellation of Q6, read at the ties, as derived rules of the cube law at the frame of the letters.

The cube law's twenty-one rules (the kernel's `Q6.lean`) are hypotheses over a relation `R` on a variable word type
with a variable act `tri` and a frame `x`, `y`, `z` of three words. Its pull-back is along a doubled letter only.
Each statement of this file is a closed chain of those rules, every word in it a variable but the letters of the frame:

* `pull2F_p_q`, `pull2B_p_q` (p, q two different letters): the pull-back along any row of two letters, in front and
  behind. With the pull-back along a doubled letter, the pull-back along every written row of letters is a chain of
  these, one pull per pair.
* `swapF_a_c`, `swapB_a_c`: the front (last) letter cancels: a tie of two words that begin (end) with `a` holds with
  `c` in its place. This is the left (right) cancellation of one letter of Q6 written in a language whose terms have
  odd counts only.
* `clauseB_b_a`: the six cube clauses behind every word, which the behind chains read.
* `mergeF_a_b`, `mergeB_a_b`: the common merged pair of the dual braid monoid's merge cancels.

The behind theorems are the front chains read at the reversed act `fun a b c => tri c b a` (the nesting at a letter
read backwards is the nesting at that letter, the clause in front is the clause behind, the pull-back in front is the
pull-back behind), each written out. No axiom, no inductive type, no recursor, no
definition; no statement quantifies over a proposition or a relation but `R`. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace CubeCancel

variable {Word : Type} {tri : Word → Word → Word → Word} {x y z : Word} {R : Word → Word → Prop}

/-- the cube clause behind every word, `w y xxx ~ w xxx z`: the doubled `x` put behind, the nesting at letters, the clause in front, the pull-back behind (the kernel's `tie_B_yxxx`) -/
theorem clauseB_yx (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    (w : Word) :
    R (tri (tri w y x) x x) (tri (tri w x x) x z) :=
  (tie_pbB_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_x w y x x) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri w y x) x x) x x))) (tie_meet (tie_meet (tie_N12_x w (tri y x x) x x) (tie_refl (tri (tri w (tri y x x) x) x x))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_x y x x x) (tie_refl (tri (tri y x x) x x))) (tie_N23_x y x x x)) (tie_refl x)) (tie_refl (tri w (tri (tri y x x) x x) x))) (tie_cong (tie_refl w) (tie_F_yxxx x) (tie_refl x))))) (tie_refl (tri (tri (tri w y x) x x) x x))) (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_x w x x z) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri w x x) x z) x x))) (tie_meet (tie_meet (tie_N12_z w (tri x x x) x x) (tie_refl (tri (tri w (tri x x x) z) x x))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_x x x z x) (tie_refl (tri (tri x x x) z x))) (tie_N23_x x x z x)) (tie_refl x)))) (tie_refl (tri (tri (tri w x x) x z) x x)))))

/-- the cube clause behind every word, `w z xxx ~ w xxx y`: the doubled `x` put behind, the nesting at letters, the clause in front, the pull-back behind (the kernel's `tie_B_zxxx`) -/
theorem clauseB_zx (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    (w : Word) :
    R (tri (tri w z x) x x) (tri (tri w x x) x y) :=
  (tie_pbB_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_x w z x x) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri w z x) x x) x x))) (tie_meet (tie_meet (tie_N12_x w (tri z x x) x x) (tie_refl (tri (tri w (tri z x x) x) x x))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_x z x x x) (tie_refl (tri (tri z x x) x x))) (tie_N23_x z x x x)) (tie_refl x)) (tie_refl (tri w (tri (tri z x x) x x) x))) (tie_cong (tie_refl w) (tie_F_zxxx x) (tie_refl x))))) (tie_refl (tri (tri (tri w z x) x x) x x))) (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_x w x x y) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri w x x) x y) x x))) (tie_meet (tie_meet (tie_N12_y w (tri x x x) x x) (tie_refl (tri (tri w (tri x x x) y) x x))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_x x x y x) (tie_refl (tri (tri x x x) y x))) (tie_N23_x x x y x)) (tie_refl x)))) (tie_refl (tri (tri (tri w x x) x y) x x)))))

/-- the cube clause behind every word, `w x yyy ~ w yyy z`: the doubled `y` put behind, the nesting at letters, the clause in front, the pull-back behind (the kernel's `tie_B_xyyy`) -/
theorem clauseB_xy (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    (w : Word) :
    R (tri (tri w x y) y y) (tri (tri w y y) y z) :=
  (tie_pbB_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_y w x y y) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri w x y) y y) y y))) (tie_meet (tie_meet (tie_N12_y w (tri x y y) y y) (tie_refl (tri (tri w (tri x y y) y) y y))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_y x y y y) (tie_refl (tri (tri x y y) y y))) (tie_N23_y x y y y)) (tie_refl y)) (tie_refl (tri w (tri (tri x y y) y y) y))) (tie_cong (tie_refl w) (tie_F_xyyy y) (tie_refl y))))) (tie_refl (tri (tri (tri w x y) y y) y y))) (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_y w y y z) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri w y y) y z) y y))) (tie_meet (tie_meet (tie_N12_z w (tri y y y) y y) (tie_refl (tri (tri w (tri y y y) z) y y))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_y y y z y) (tie_refl (tri (tri y y y) z y))) (tie_N23_y y y z y)) (tie_refl y)))) (tie_refl (tri (tri (tri w y y) y z) y y)))))

/-- the cube clause behind every word, `w z yyy ~ w yyy x`: the doubled `y` put behind, the nesting at letters, the clause in front, the pull-back behind (the kernel's `tie_B_zyyy`) -/
theorem clauseB_zy (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    (w : Word) :
    R (tri (tri w z y) y y) (tri (tri w y y) y x) :=
  (tie_pbB_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_y w z y y) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri w z y) y y) y y))) (tie_meet (tie_meet (tie_N12_y w (tri z y y) y y) (tie_refl (tri (tri w (tri z y y) y) y y))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_y z y y y) (tie_refl (tri (tri z y y) y y))) (tie_N23_y z y y y)) (tie_refl y)) (tie_refl (tri w (tri (tri z y y) y y) y))) (tie_cong (tie_refl w) (tie_F_zyyy y) (tie_refl y))))) (tie_refl (tri (tri (tri w z y) y y) y y))) (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_y w y y x) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri w y y) y x) y y))) (tie_meet (tie_meet (tie_N12_x w (tri y y y) y y) (tie_refl (tri (tri w (tri y y y) x) y y))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_y y y x y) (tie_refl (tri (tri y y y) x y))) (tie_N23_y y y x y)) (tie_refl y)))) (tie_refl (tri (tri (tri w y y) y x) y y)))))

/-- the cube clause behind every word, `w x zzz ~ w zzz y`: the doubled `z` put behind, the nesting at letters, the clause in front, the pull-back behind (the kernel's `tie_B_xzzz`) -/
theorem clauseB_xz (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    (w : Word) :
    R (tri (tri w x z) z z) (tri (tri w z z) z y) :=
  (tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_z w x z z) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri w x z) z z) z z))) (tie_meet (tie_meet (tie_N12_z w (tri x z z) z z) (tie_refl (tri (tri w (tri x z z) z) z z))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_z x z z z) (tie_refl (tri (tri x z z) z z))) (tie_N23_z x z z z)) (tie_refl z)) (tie_refl (tri w (tri (tri x z z) z z) z))) (tie_cong (tie_refl w) (tie_F_xzzz z) (tie_refl z))))) (tie_refl (tri (tri (tri w x z) z z) z z))) (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_z w z z y) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri w z z) z y) z z))) (tie_meet (tie_meet (tie_N12_y w (tri z z z) z z) (tie_refl (tri (tri w (tri z z z) y) z z))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_z z z y z) (tie_refl (tri (tri z z z) y z))) (tie_N23_z z z y z)) (tie_refl z)))) (tie_refl (tri (tri (tri w z z) z y) z z)))))

/-- the cube clause behind every word, `w y zzz ~ w zzz x`: the doubled `z` put behind, the nesting at letters, the clause in front, the pull-back behind (the kernel's `tie_B_yzzz`) -/
theorem clauseB_yz (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    (w : Word) :
    R (tri (tri w y z) z z) (tri (tri w z z) z x) :=
  (tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_z w y z z) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri w y z) z z) z z))) (tie_meet (tie_meet (tie_N12_z w (tri y z z) z z) (tie_refl (tri (tri w (tri y z z) z) z z))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_z y z z z) (tie_refl (tri (tri y z z) z z))) (tie_N23_z y z z z)) (tie_refl z)) (tie_refl (tri w (tri (tri y z z) z z) z))) (tie_cong (tie_refl w) (tie_F_yzzz z) (tie_refl z))))) (tie_refl (tri (tri (tri w y z) z z) z z))) (tie_meet (tie_meet (tie_meet (tie_cong (tie_N12_z w z z x) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri w z z) z x) z z))) (tie_meet (tie_meet (tie_N12_x w (tri z z z) z z) (tie_refl (tri (tri w (tri z z z) x) z z))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_N12_z z z x z) (tie_refl (tri (tri z z z) x z))) (tie_N23_z z z x z)) (tie_refl z)))) (tie_refl (tri (tri (tri w z z) z x) z z)))))

/-- the pull-back along `x y` in front, a derived rule of the cube law -/
theorem pull2F_x_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri x y u) (tri x y v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_pbF_y (tie_pbF_y (tie_pbF_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_zxxx u) (tie_refl (tri z x (tri x x u)))))))) (tie_refl (tri y y (tri y y (tri y x (tri x x (tri x x (tri x y u)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x y x x (tri z x (tri x x u))) (tie_refl (tri y (tri x x x) (tri z x (tri x x u))))) (tie_refl (tri y x (tri x x (tri z x (tri x x u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z y (tri x x x) x (tri x x u)) (tie_refl (tri y (tri (tri x x x) z x) (tri x x u)))) (tie_refl (tri y (tri x x x) (tri z x (tri x x u))))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_x x x z x) (tie_refl (tri (tri x x x) z x))) (tie_N23_x x x z x)) (tie_refl (tri x x u))))) (tie_refl (tri y x (tri x x (tri z x (tri x x u)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_meet (tie_F_yxxx x) (tie_refl (tri y x (tri x x x)))) (tie_refl (tri x x u))) (tie_refl (tri y (tri x x (tri x z x)) (tri x x u)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x y y x (tri x x (tri x x u))) (tie_refl (tri y (tri y x x) (tri x x (tri x x u))))) (tie_refl (tri y y (tri x x (tri x x (tri x x u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x y (tri y x x) x (tri x x u)) (tie_refl (tri y
  (tri (tri y x x) x x) (tri x x u)))) (tie_refl (tri y (tri y x x) (tri x x (tri x x u))))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_x y x x x) (tie_refl (tri (tri y x x) x x))) (tie_N23_x y x x x)) (tie_refl (tri x x u))))) (tie_refl (tri y y (tri x x (tri x x (tri x x u))))))))))) (tie_refl (tri y y (tri y y (tri y x (tri x x (tri x x (tri x y u)))))))) (tie_refl (tri y y (tri y y (tri y y (tri x x (tri x x (tri x x u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) h))))) (tie_refl (tri y y (tri y y (tri y x (tri x x (tri x x (tri x y u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_zxxx v) (tie_refl (tri z x (tri x x v)))))))) (tie_refl (tri y y (tri y y (tri y x (tri x x (tri x x (tri x y v)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x y x x (tri z x (tri x x v))) (tie_refl (tri y (tri x x x) (tri z x (tri x x v))))) (tie_refl (tri y x (tri x x (tri z x (tri x x v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z y (tri x x x) x (tri x x v)) (tie_refl (tri y (tri (tri x x x) z x) (tri x x v)))) (tie_refl (tri y (tri x x x) (tri z x (tri x x v))))) (tie_cong (tie_refl y)
  (tie_meet (tie_meet (tie_N12_x x x z x) (tie_refl (tri (tri x x x) z x))) (tie_N23_x x x z x)) (tie_refl (tri x x v))))) (tie_refl (tri y x (tri x x (tri z x (tri x x v)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_meet (tie_F_yxxx x) (tie_refl (tri y x (tri x x x)))) (tie_refl (tri x x v))) (tie_refl (tri y (tri x x (tri x z x)) (tri x x v)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x y y x (tri x x (tri x x v))) (tie_refl (tri y (tri y x x) (tri x x (tri x x v))))) (tie_refl (tri y y (tri x x (tri x x (tri x x v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x y (tri y x x) x (tri x x v)) (tie_refl (tri y (tri (tri y x x) x x) (tri x x v)))) (tie_refl (tri y (tri y x x) (tri x x (tri x x v))))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_x y x x x) (tie_refl (tri (tri y x x) x x))) (tie_N23_x y x x x)) (tie_refl (tri x x v))))) (tie_refl (tri y y (tri x x (tri x x (tri x x v)))))))))))))))))))

/-- the pull-back along `x z` in front, a derived rule of the cube law -/
theorem pull2F_x_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri x z u) (tri x z v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_pbF_z (tie_pbF_z (tie_pbF_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_yxxx u) (tie_refl (tri y x (tri x x u)))))))) (tie_refl (tri z z (tri z z (tri z x (tri x x (tri x x (tri x z u)))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x z x x (tri y x (tri x x u))) (tie_refl (tri z (tri x x x) (tri y x (tri x x u))))) (tie_refl (tri z x (tri x x (tri y x (tri x x u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y z (tri x x x) x (tri x x u)) (tie_refl (tri z (tri (tri x x x) y x) (tri x x u)))) (tie_refl (tri z (tri x x x) (tri y x (tri x x u))))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_x x x y x) (tie_refl (tri (tri x x x) y x))) (tie_N23_x x x y x)) (tie_refl (tri x x u))))) (tie_refl (tri z x (tri x x (tri y x (tri x x u)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_meet (tie_F_zxxx x) (tie_refl (tri z x (tri x x x)))) (tie_refl (tri x x u))) (tie_refl (tri z (tri x x (tri x y x)) (tri x x u)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x z z x (tri x x (tri x x u))) (tie_refl (tri z (tri z x x) (tri x x (tri x x u))))) (tie_refl (tri z z (tri x x (tri x x (tri x x u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x z (tri z x x) x (tri x x u)) (tie_refl (tri z
  (tri (tri z x x) x x) (tri x x u)))) (tie_refl (tri z (tri z x x) (tri x x (tri x x u))))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_x z x x x) (tie_refl (tri (tri z x x) x x))) (tie_N23_x z x x x)) (tie_refl (tri x x u))))) (tie_refl (tri z z (tri x x (tri x x (tri x x u))))))))))) (tie_refl (tri z z (tri z z (tri z x (tri x x (tri x x (tri x z u)))))))) (tie_refl (tri z z (tri z z (tri z z (tri x x (tri x x (tri x x u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) h))))) (tie_refl (tri z z (tri z z (tri z x (tri x x (tri x x (tri x z u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_yxxx v) (tie_refl (tri y x (tri x x v)))))))) (tie_refl (tri z z (tri z z (tri z x (tri x x (tri x x (tri x z v)))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x z x x (tri y x (tri x x v))) (tie_refl (tri z (tri x x x) (tri y x (tri x x v))))) (tie_refl (tri z x (tri x x (tri y x (tri x x v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y z (tri x x x) x (tri x x v)) (tie_refl (tri z (tri (tri x x x) y x) (tri x x v)))) (tie_refl (tri z (tri x x x) (tri y x (tri x x v))))) (tie_cong (tie_refl z)
  (tie_meet (tie_meet (tie_N12_x x x y x) (tie_refl (tri (tri x x x) y x))) (tie_N23_x x x y x)) (tie_refl (tri x x v))))) (tie_refl (tri z x (tri x x (tri y x (tri x x v)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_meet (tie_F_zxxx x) (tie_refl (tri z x (tri x x x)))) (tie_refl (tri x x v))) (tie_refl (tri z (tri x x (tri x y x)) (tri x x v)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x z z x (tri x x (tri x x v))) (tie_refl (tri z (tri z x x) (tri x x (tri x x v))))) (tie_refl (tri z z (tri x x (tri x x (tri x x v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x z (tri z x x) x (tri x x v)) (tie_refl (tri z (tri (tri z x x) x x) (tri x x v)))) (tie_refl (tri z (tri z x x) (tri x x (tri x x v))))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_x z x x x) (tie_refl (tri (tri z x x) x x))) (tie_N23_x z x x x)) (tie_refl (tri x x v))))) (tie_refl (tri z z (tri x x (tri x x (tri x x v)))))))))))))))))))

/-- the pull-back along `y x` in front, a derived rule of the cube law -/
theorem pull2F_y_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri y x u) (tri y x v)) :
    R u v :=
  (tie_pbF_y (tie_pbF_y (tie_pbF_y (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_zyyy u) (tie_refl (tri z y (tri y y u)))))))) (tie_refl (tri x x (tri x x (tri x y (tri y y (tri y y (tri y x u)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y x y y (tri z y (tri y y u))) (tie_refl (tri x (tri y y y) (tri z y (tri y y u))))) (tie_refl (tri x y (tri y y (tri z y (tri y y u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z x (tri y y y) y (tri y y u)) (tie_refl (tri x (tri (tri y y y) z y) (tri y y u)))) (tie_refl (tri x (tri y y y) (tri z y (tri y y u))))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_y y y z y) (tie_refl (tri (tri y y y) z y))) (tie_N23_y y y z y)) (tie_refl (tri y y u))))) (tie_refl (tri x y (tri y y (tri z y (tri y y u)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_meet (tie_F_xyyy y) (tie_refl (tri x y (tri y y y)))) (tie_refl (tri y y u))) (tie_refl (tri x (tri y y (tri y z y)) (tri y y u)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y x x y (tri y y (tri y y u))) (tie_refl (tri x (tri x y y) (tri y y (tri y y u))))) (tie_refl (tri x x (tri y y (tri y y (tri y y u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y x (tri x y y) y (tri y y u)) (tie_refl (tri x
  (tri (tri x y y) y y) (tri y y u)))) (tie_refl (tri x (tri x y y) (tri y y (tri y y u))))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_y x y y y) (tie_refl (tri (tri x y y) y y))) (tie_N23_y x y y y)) (tie_refl (tri y y u))))) (tie_refl (tri x x (tri y y (tri y y (tri y y u))))))))))) (tie_refl (tri x x (tri x x (tri x y (tri y y (tri y y (tri y x u)))))))) (tie_refl (tri x x (tri x x (tri x x (tri y y (tri y y (tri y y u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) h))))) (tie_refl (tri x x (tri x x (tri x y (tri y y (tri y y (tri y x u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_zyyy v) (tie_refl (tri z y (tri y y v)))))))) (tie_refl (tri x x (tri x x (tri x y (tri y y (tri y y (tri y x v)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y x y y (tri z y (tri y y v))) (tie_refl (tri x (tri y y y) (tri z y (tri y y v))))) (tie_refl (tri x y (tri y y (tri z y (tri y y v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z x (tri y y y) y (tri y y v)) (tie_refl (tri x (tri (tri y y y) z y) (tri y y v)))) (tie_refl (tri x (tri y y y) (tri z y (tri y y v))))) (tie_cong (tie_refl x)
  (tie_meet (tie_meet (tie_N12_y y y z y) (tie_refl (tri (tri y y y) z y))) (tie_N23_y y y z y)) (tie_refl (tri y y v))))) (tie_refl (tri x y (tri y y (tri z y (tri y y v)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_meet (tie_F_xyyy y) (tie_refl (tri x y (tri y y y)))) (tie_refl (tri y y v))) (tie_refl (tri x (tri y y (tri y z y)) (tri y y v)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y x x y (tri y y (tri y y v))) (tie_refl (tri x (tri x y y) (tri y y (tri y y v))))) (tie_refl (tri x x (tri y y (tri y y (tri y y v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y x (tri x y y) y (tri y y v)) (tie_refl (tri x (tri (tri x y y) y y) (tri y y v)))) (tie_refl (tri x (tri x y y) (tri y y (tri y y v))))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_y x y y y) (tie_refl (tri (tri x y y) y y))) (tie_N23_y x y y y)) (tie_refl (tri y y v))))) (tie_refl (tri x x (tri y y (tri y y (tri y y v)))))))))))))))))))

/-- the pull-back along `y z` in front, a derived rule of the cube law -/
theorem pull2F_y_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri y z u) (tri y z v)) :
    R u v :=
  (tie_pbF_y (tie_pbF_y (tie_pbF_y (tie_pbF_z (tie_pbF_z (tie_pbF_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_xyyy u) (tie_refl (tri x y (tri y y u)))))))) (tie_refl (tri z z (tri z z (tri z y (tri y y (tri y y (tri y z u)))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y z y y (tri x y (tri y y u))) (tie_refl (tri z (tri y y y) (tri x y (tri y y u))))) (tie_refl (tri z y (tri y y (tri x y (tri y y u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x z (tri y y y) y (tri y y u)) (tie_refl (tri z (tri (tri y y y) x y) (tri y y u)))) (tie_refl (tri z (tri y y y) (tri x y (tri y y u))))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_y y y x y) (tie_refl (tri (tri y y y) x y))) (tie_N23_y y y x y)) (tie_refl (tri y y u))))) (tie_refl (tri z y (tri y y (tri x y (tri y y u)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_meet (tie_F_zyyy y) (tie_refl (tri z y (tri y y y)))) (tie_refl (tri y y u))) (tie_refl (tri z (tri y y (tri y x y)) (tri y y u)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y z z y (tri y y (tri y y u))) (tie_refl (tri z (tri z y y) (tri y y (tri y y u))))) (tie_refl (tri z z (tri y y (tri y y (tri y y u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y z (tri z y y) y (tri y y u)) (tie_refl (tri z
  (tri (tri z y y) y y) (tri y y u)))) (tie_refl (tri z (tri z y y) (tri y y (tri y y u))))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_y z y y y) (tie_refl (tri (tri z y y) y y))) (tie_N23_y z y y y)) (tie_refl (tri y y u))))) (tie_refl (tri z z (tri y y (tri y y (tri y y u))))))))))) (tie_refl (tri z z (tri z z (tri z y (tri y y (tri y y (tri y z u)))))))) (tie_refl (tri z z (tri z z (tri z z (tri y y (tri y y (tri y y u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) h))))) (tie_refl (tri z z (tri z z (tri z y (tri y y (tri y y (tri y z u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_xyyy v) (tie_refl (tri x y (tri y y v)))))))) (tie_refl (tri z z (tri z z (tri z y (tri y y (tri y y (tri y z v)))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y z y y (tri x y (tri y y v))) (tie_refl (tri z (tri y y y) (tri x y (tri y y v))))) (tie_refl (tri z y (tri y y (tri x y (tri y y v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x z (tri y y y) y (tri y y v)) (tie_refl (tri z (tri (tri y y y) x y) (tri y y v)))) (tie_refl (tri z (tri y y y) (tri x y (tri y y v))))) (tie_cong (tie_refl z)
  (tie_meet (tie_meet (tie_N12_y y y x y) (tie_refl (tri (tri y y y) x y))) (tie_N23_y y y x y)) (tie_refl (tri y y v))))) (tie_refl (tri z y (tri y y (tri x y (tri y y v)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_meet (tie_F_zyyy y) (tie_refl (tri z y (tri y y y)))) (tie_refl (tri y y v))) (tie_refl (tri z (tri y y (tri y x y)) (tri y y v)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y z z y (tri y y (tri y y v))) (tie_refl (tri z (tri z y y) (tri y y (tri y y v))))) (tie_refl (tri z z (tri y y (tri y y (tri y y v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y z (tri z y y) y (tri y y v)) (tie_refl (tri z (tri (tri z y y) y y) (tri y y v)))) (tie_refl (tri z (tri z y y) (tri y y (tri y y v))))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_y z y y y) (tie_refl (tri (tri z y y) y y))) (tie_N23_y z y y y)) (tie_refl (tri y y v))))) (tie_refl (tri z z (tri y y (tri y y (tri y y v)))))))))))))))))))

/-- the pull-back along `z x` in front, a derived rule of the cube law -/
theorem pull2F_z_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri z x u) (tri z x v)) :
    R u v :=
  (tie_pbF_z (tie_pbF_z (tie_pbF_z (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_yzzz u) (tie_refl (tri y z (tri z z u)))))))) (tie_refl (tri x x (tri x x (tri x z (tri z z (tri z z (tri z x u)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z x z z (tri y z (tri z z u))) (tie_refl (tri x (tri z z z) (tri y z (tri z z u))))) (tie_refl (tri x z (tri z z (tri y z (tri z z u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y x (tri z z z) z (tri z z u)) (tie_refl (tri x (tri (tri z z z) y z) (tri z z u)))) (tie_refl (tri x (tri z z z) (tri y z (tri z z u))))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_z z z y z) (tie_refl (tri (tri z z z) y z))) (tie_N23_z z z y z)) (tie_refl (tri z z u))))) (tie_refl (tri x z (tri z z (tri y z (tri z z u)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_meet (tie_F_xzzz z) (tie_refl (tri x z (tri z z z)))) (tie_refl (tri z z u))) (tie_refl (tri x (tri z z (tri z y z)) (tri z z u)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z u))) (tie_refl (tri x (tri x z z) (tri z z (tri z z u))))) (tie_refl (tri x x (tri z z (tri z z (tri z z u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z x (tri x z z) z (tri z z u)) (tie_refl (tri x
  (tri (tri x z z) z z) (tri z z u)))) (tie_refl (tri x (tri x z z) (tri z z (tri z z u))))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_z x z z z) (tie_refl (tri (tri x z z) z z))) (tie_N23_z x z z z)) (tie_refl (tri z z u))))) (tie_refl (tri x x (tri z z (tri z z (tri z z u))))))))))) (tie_refl (tri x x (tri x x (tri x z (tri z z (tri z z (tri z x u)))))))) (tie_refl (tri x x (tri x x (tri x x (tri z z (tri z z (tri z z u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) h))))) (tie_refl (tri x x (tri x x (tri x z (tri z z (tri z z (tri z x u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_yzzz v) (tie_refl (tri y z (tri z z v)))))))) (tie_refl (tri x x (tri x x (tri x z (tri z z (tri z z (tri z x v)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z x z z (tri y z (tri z z v))) (tie_refl (tri x (tri z z z) (tri y z (tri z z v))))) (tie_refl (tri x z (tri z z (tri y z (tri z z v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_y x (tri z z z) z (tri z z v)) (tie_refl (tri x (tri (tri z z z) y z) (tri z z v)))) (tie_refl (tri x (tri z z z) (tri y z (tri z z v))))) (tie_cong (tie_refl x)
  (tie_meet (tie_meet (tie_N12_z z z y z) (tie_refl (tri (tri z z z) y z))) (tie_N23_z z z y z)) (tie_refl (tri z z v))))) (tie_refl (tri x z (tri z z (tri y z (tri z z v)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_meet (tie_F_xzzz z) (tie_refl (tri x z (tri z z z)))) (tie_refl (tri z z v))) (tie_refl (tri x (tri z z (tri z y z)) (tri z z v)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z v))) (tie_refl (tri x (tri x z z) (tri z z (tri z z v))))) (tie_refl (tri x x (tri z z (tri z z (tri z z v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z x (tri x z z) z (tri z z v)) (tie_refl (tri x (tri (tri x z z) z z) (tri z z v)))) (tie_refl (tri x (tri x z z) (tri z z (tri z z v))))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_z x z z z) (tie_refl (tri (tri x z z) z z))) (tie_N23_z x z z z)) (tie_refl (tri z z v))))) (tie_refl (tri x x (tri z z (tri z z (tri z z v)))))))))))))))))))

/-- the pull-back along `z y` in front, a derived rule of the cube law -/
theorem pull2F_z_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri z y u) (tri z y v)) :
    R u v :=
  (tie_pbF_z (tie_pbF_z (tie_pbF_z (tie_pbF_y (tie_pbF_y (tie_pbF_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_xzzz u) (tie_refl (tri x z (tri z z u)))))))) (tie_refl (tri y y (tri y y (tri y z (tri z z (tri z z (tri z y u)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z y z z (tri x z (tri z z u))) (tie_refl (tri y (tri z z z) (tri x z (tri z z u))))) (tie_refl (tri y z (tri z z (tri x z (tri z z u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x y (tri z z z) z (tri z z u)) (tie_refl (tri y (tri (tri z z z) x z) (tri z z u)))) (tie_refl (tri y (tri z z z) (tri x z (tri z z u))))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_z z z x z) (tie_refl (tri (tri z z z) x z))) (tie_N23_z z z x z)) (tie_refl (tri z z u))))) (tie_refl (tri y z (tri z z (tri x z (tri z z u)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_meet (tie_F_yzzz z) (tie_refl (tri y z (tri z z z)))) (tie_refl (tri z z u))) (tie_refl (tri y (tri z z (tri z x z)) (tri z z u)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z y y z (tri z z (tri z z u))) (tie_refl (tri y (tri y z z) (tri z z (tri z z u))))) (tie_refl (tri y y (tri z z (tri z z (tri z z u)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z y (tri y z z) z (tri z z u)) (tie_refl (tri y
  (tri (tri y z z) z z) (tri z z u)))) (tie_refl (tri y (tri y z z) (tri z z (tri z z u))))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_z y z z z) (tie_refl (tri (tri y z z) z z))) (tie_N23_z y z z z)) (tie_refl (tri z z u))))) (tie_refl (tri y y (tri z z (tri z z (tri z z u))))))))))) (tie_refl (tri y y (tri y y (tri y z (tri z z (tri z z (tri z y u)))))))) (tie_refl (tri y y (tri y y (tri y y (tri z z (tri z z (tri z z u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) h))))) (tie_refl (tri y y (tri y y (tri y z (tri z z (tri z z (tri z y u)))))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_xzzz v) (tie_refl (tri x z (tri z z v)))))))) (tie_refl (tri y y (tri y y (tri y z (tri z z (tri z z (tri z y v)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z y z z (tri x z (tri z z v))) (tie_refl (tri y (tri z z z) (tri x z (tri z z v))))) (tie_refl (tri y z (tri z z (tri x z (tri z z v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_x y (tri z z z) z (tri z z v)) (tie_refl (tri y (tri (tri z z z) x z) (tri z z v)))) (tie_refl (tri y (tri z z z) (tri x z (tri z z v))))) (tie_cong (tie_refl y)
  (tie_meet (tie_meet (tie_N12_z z z x z) (tie_refl (tri (tri z z z) x z))) (tie_N23_z z z x z)) (tie_refl (tri z z v))))) (tie_refl (tri y z (tri z z (tri x z (tri z z v)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_meet (tie_F_yzzz z) (tie_refl (tri y z (tri z z z)))) (tie_refl (tri z z v))) (tie_refl (tri y (tri z z (tri z x z)) (tri z z v)))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z y y z (tri z z (tri z z v))) (tie_refl (tri y (tri y z z) (tri z z (tri z z v))))) (tie_refl (tri y y (tri z z (tri z z (tri z z v)))))) (tie_meet (tie_meet (tie_meet (tie_N23_z y (tri y z z) z (tri z z v)) (tie_refl (tri y (tri (tri y z z) z z) (tri z z v)))) (tie_refl (tri y (tri y z z) (tri z z (tri z z v))))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_z y z z z) (tie_refl (tri (tri y z z) z z))) (tie_N23_z y z z z)) (tie_refl (tri z z v))))) (tie_refl (tri y y (tri z z (tri z z (tri z z v)))))))))))))))))))

/-- the front letter cancels: a tie of two words that begin with `x` holds with `y` in its place -/
theorem swapF_x_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri x u w) (tri x v w')) :
    R (tri y u w) (tri y v w') :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_F_yxxx (tri x x (tri x u w))) (tie_refl (tri y x (tri x x (tri x x (tri x u w)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x z x (tri x u w)) (tie_refl (tri x (tri z x x) (tri x u w)))) (tie_refl (tri x z (tri x x (tri x u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_x x (tri z x x) u w) (tie_refl (tri x (tri (tri z x x) x u) w))) (tie_refl (tri x (tri z x x) (tri x u w)))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x z x x u) (tie_refl (tri (tri z x x) x u))) (tie_N23_x z x x u)) (tie_refl w)))) (tie_refl (tri x z (tri x x (tri x u w))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx u) (tie_refl w)) (tie_refl (tri x (tri z x (tri x x u)) w))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x x x (tri y u w)) (tie_refl (tri x (tri x x x) (tri y u w)))) (tie_refl (tri x x (tri x x (tri y u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_y x (tri x x x) u w) (tie_refl (tri x (tri (tri x x x) y u) w))) (tie_refl (tri x (tri x x x) (tri y u w)))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x x x y u) (tie_refl (tri (tri x x x) y u))) (tie_N23_x x x y u)) (tie_refl w)))) (tie_refl (tri x x (tri x x (tri y u w))))))))) (tie_refl (tri y x (tri x x (tri x x (tri x u w)))))) (tie_refl (tri x x (tri x x (tri x x (tri y u w)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_cong (tie_refl x)
  (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) h))) (tie_refl (tri y x (tri x x (tri x x (tri x u w)))))) (tie_meet (tie_meet (tie_F_yxxx (tri x x (tri x v w'))) (tie_refl (tri y x (tri x x (tri x x (tri x v w')))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x z x (tri x v w')) (tie_refl (tri x (tri z x x) (tri x v w')))) (tie_refl (tri x z (tri x x (tri x v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_x x (tri z x x) v w') (tie_refl (tri x (tri (tri z x x) x v) w'))) (tie_refl (tri x (tri z x x) (tri x v w')))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x z x x v) (tie_refl (tri (tri z x x) x v))) (tie_N23_x z x x v)) (tie_refl w')))) (tie_refl (tri x z (tri x x (tri x v w'))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx v) (tie_refl w')) (tie_refl (tri x (tri z x (tri x x v)) w'))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x x x (tri y v w')) (tie_refl (tri x (tri x x x) (tri y v w')))) (tie_refl (tri x x (tri x x (tri y v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_y x (tri x x x) v w') (tie_refl (tri x (tri (tri x x x) y v) w'))) (tie_refl (tri x (tri x x x) (tri y v w')))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x x x y v) (tie_refl (tri (tri x x x) y v))) (tie_N23_x x x y v)) (tie_refl w')))) (tie_refl (tri x x (tri x x (tri y v w'))))))))))))))

/-- the front letter cancels: a tie of two words that begin with `x` holds with `z` in its place -/
theorem swapF_x_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri x u w) (tri x v w')) :
    R (tri z u w) (tri z v w') :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_F_zxxx (tri x x (tri x u w))) (tie_refl (tri z x (tri x x (tri x x (tri x u w)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x y x (tri x u w)) (tie_refl (tri x (tri y x x) (tri x u w)))) (tie_refl (tri x y (tri x x (tri x u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_x x (tri y x x) u w) (tie_refl (tri x (tri (tri y x x) x u) w))) (tie_refl (tri x (tri y x x) (tri x u w)))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x y x x u) (tie_refl (tri (tri y x x) x u))) (tie_N23_x y x x u)) (tie_refl w)))) (tie_refl (tri x y (tri x x (tri x u w))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx u) (tie_refl w)) (tie_refl (tri x (tri y x (tri x x u)) w))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x x x (tri z u w)) (tie_refl (tri x (tri x x x) (tri z u w)))) (tie_refl (tri x x (tri x x (tri z u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_z x (tri x x x) u w) (tie_refl (tri x (tri (tri x x x) z u) w))) (tie_refl (tri x (tri x x x) (tri z u w)))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x x x z u) (tie_refl (tri (tri x x x) z u))) (tie_N23_x x x z u)) (tie_refl w)))) (tie_refl (tri x x (tri x x (tri z u w))))))))) (tie_refl (tri z x (tri x x (tri x x (tri x u w)))))) (tie_refl (tri x x (tri x x (tri x x (tri z u w)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_cong (tie_refl x)
  (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) h))) (tie_refl (tri z x (tri x x (tri x x (tri x u w)))))) (tie_meet (tie_meet (tie_F_zxxx (tri x x (tri x v w'))) (tie_refl (tri z x (tri x x (tri x x (tri x v w')))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x y x (tri x v w')) (tie_refl (tri x (tri y x x) (tri x v w')))) (tie_refl (tri x y (tri x x (tri x v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_x x (tri y x x) v w') (tie_refl (tri x (tri (tri y x x) x v) w'))) (tie_refl (tri x (tri y x x) (tri x v w')))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x y x x v) (tie_refl (tri (tri y x x) x v))) (tie_N23_x y x x v)) (tie_refl w')))) (tie_refl (tri x y (tri x x (tri x v w'))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx v) (tie_refl w')) (tie_refl (tri x (tri y x (tri x x v)) w'))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_x x x x (tri z v w')) (tie_refl (tri x (tri x x x) (tri z v w')))) (tie_refl (tri x x (tri x x (tri z v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_z x (tri x x x) v w') (tie_refl (tri x (tri (tri x x x) z v) w'))) (tie_refl (tri x (tri x x x) (tri z v w')))) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_N12_x x x z v) (tie_refl (tri (tri x x x) z v))) (tie_N23_x x x z v)) (tie_refl w')))) (tie_refl (tri x x (tri x x (tri z v w'))))))))))))))

/-- the front letter cancels: a tie of two words that begin with `y` holds with `x` in its place -/
theorem swapF_y_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri y u w) (tri y v w')) :
    R (tri x u w) (tri x v w') :=
  (tie_pbF_y (tie_pbF_y (tie_pbF_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_F_xyyy (tri y y (tri y u w))) (tie_refl (tri x y (tri y y (tri y y (tri y u w)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y z y (tri y u w)) (tie_refl (tri y (tri z y y) (tri y u w)))) (tie_refl (tri y z (tri y y (tri y u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_y y (tri z y y) u w) (tie_refl (tri y (tri (tri z y y) y u) w))) (tie_refl (tri y (tri z y y) (tri y u w)))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y z y y u) (tie_refl (tri (tri z y y) y u))) (tie_N23_y z y y u)) (tie_refl w)))) (tie_refl (tri y z (tri y y (tri y u w))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_F_zyyy u) (tie_refl w)) (tie_refl (tri y (tri z y (tri y y u)) w))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y y y (tri x u w)) (tie_refl (tri y (tri y y y) (tri x u w)))) (tie_refl (tri y y (tri y y (tri x u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_x y (tri y y y) u w) (tie_refl (tri y (tri (tri y y y) x u) w))) (tie_refl (tri y (tri y y y) (tri x u w)))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y y y x u) (tie_refl (tri (tri y y y) x u))) (tie_N23_y y y x u)) (tie_refl w)))) (tie_refl (tri y y (tri y y (tri x u w))))))))) (tie_refl (tri x y (tri y y (tri y y (tri y u w)))))) (tie_refl (tri y y (tri y y (tri y y (tri x u w)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y)
  (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) h))) (tie_refl (tri x y (tri y y (tri y y (tri y u w)))))) (tie_meet (tie_meet (tie_F_xyyy (tri y y (tri y v w'))) (tie_refl (tri x y (tri y y (tri y y (tri y v w')))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y z y (tri y v w')) (tie_refl (tri y (tri z y y) (tri y v w')))) (tie_refl (tri y z (tri y y (tri y v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_y y (tri z y y) v w') (tie_refl (tri y (tri (tri z y y) y v) w'))) (tie_refl (tri y (tri z y y) (tri y v w')))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y z y y v) (tie_refl (tri (tri z y y) y v))) (tie_N23_y z y y v)) (tie_refl w')))) (tie_refl (tri y z (tri y y (tri y v w'))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_F_zyyy v) (tie_refl w')) (tie_refl (tri y (tri z y (tri y y v)) w'))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y y y (tri x v w')) (tie_refl (tri y (tri y y y) (tri x v w')))) (tie_refl (tri y y (tri y y (tri x v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_x y (tri y y y) v w') (tie_refl (tri y (tri (tri y y y) x v) w'))) (tie_refl (tri y (tri y y y) (tri x v w')))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y y y x v) (tie_refl (tri (tri y y y) x v))) (tie_N23_y y y x v)) (tie_refl w')))) (tie_refl (tri y y (tri y y (tri x v w'))))))))))))))

/-- the front letter cancels: a tie of two words that begin with `y` holds with `z` in its place -/
theorem swapF_y_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri y u w) (tri y v w')) :
    R (tri z u w) (tri z v w') :=
  (tie_pbF_y (tie_pbF_y (tie_pbF_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_F_zyyy (tri y y (tri y u w))) (tie_refl (tri z y (tri y y (tri y y (tri y u w)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y x y (tri y u w)) (tie_refl (tri y (tri x y y) (tri y u w)))) (tie_refl (tri y x (tri y y (tri y u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_y y (tri x y y) u w) (tie_refl (tri y (tri (tri x y y) y u) w))) (tie_refl (tri y (tri x y y) (tri y u w)))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y x y y u) (tie_refl (tri (tri x y y) y u))) (tie_N23_y x y y u)) (tie_refl w)))) (tie_refl (tri y x (tri y y (tri y u w))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy u) (tie_refl w)) (tie_refl (tri y (tri x y (tri y y u)) w))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y y y (tri z u w)) (tie_refl (tri y (tri y y y) (tri z u w)))) (tie_refl (tri y y (tri y y (tri z u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_z y (tri y y y) u w) (tie_refl (tri y (tri (tri y y y) z u) w))) (tie_refl (tri y (tri y y y) (tri z u w)))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y y y z u) (tie_refl (tri (tri y y y) z u))) (tie_N23_y y y z u)) (tie_refl w)))) (tie_refl (tri y y (tri y y (tri z u w))))))))) (tie_refl (tri z y (tri y y (tri y y (tri y u w)))))) (tie_refl (tri y y (tri y y (tri y y (tri z u w)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_cong (tie_refl y)
  (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) h))) (tie_refl (tri z y (tri y y (tri y y (tri y u w)))))) (tie_meet (tie_meet (tie_F_zyyy (tri y y (tri y v w'))) (tie_refl (tri z y (tri y y (tri y y (tri y v w')))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y x y (tri y v w')) (tie_refl (tri y (tri x y y) (tri y v w')))) (tie_refl (tri y x (tri y y (tri y v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_y y (tri x y y) v w') (tie_refl (tri y (tri (tri x y y) y v) w'))) (tie_refl (tri y (tri x y y) (tri y v w')))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y x y y v) (tie_refl (tri (tri x y y) y v))) (tie_N23_y x y y v)) (tie_refl w')))) (tie_refl (tri y x (tri y y (tri y v w'))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy v) (tie_refl w')) (tie_refl (tri y (tri x y (tri y y v)) w'))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_y y y y (tri z v w')) (tie_refl (tri y (tri y y y) (tri z v w')))) (tie_refl (tri y y (tri y y (tri z v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_z y (tri y y y) v w') (tie_refl (tri y (tri (tri y y y) z v) w'))) (tie_refl (tri y (tri y y y) (tri z v w')))) (tie_cong (tie_refl y) (tie_meet (tie_meet (tie_N12_y y y z v) (tie_refl (tri (tri y y y) z v))) (tie_N23_y y y z v)) (tie_refl w')))) (tie_refl (tri y y (tri y y (tri z v w'))))))))))))))

/-- the front letter cancels: a tie of two words that begin with `z` holds with `x` in its place -/
theorem swapF_z_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri z u w) (tri z v w')) :
    R (tri x u w) (tri x v w') :=
  (tie_pbF_z (tie_pbF_z (tie_pbF_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_F_xzzz (tri z z (tri z u w))) (tie_refl (tri x z (tri z z (tri z z (tri z u w)))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z y z (tri z u w)) (tie_refl (tri z (tri y z z) (tri z u w)))) (tie_refl (tri z y (tri z z (tri z u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_z z (tri y z z) u w) (tie_refl (tri z (tri (tri y z z) z u) w))) (tie_refl (tri z (tri y z z) (tri z u w)))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z y z z u) (tie_refl (tri (tri y z z) z u))) (tie_N23_z y z z u)) (tie_refl w)))) (tie_refl (tri z y (tri z z (tri z u w))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_F_yzzz u) (tie_refl w)) (tie_refl (tri z (tri y z (tri z z u)) w))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z z z (tri x u w)) (tie_refl (tri z (tri z z z) (tri x u w)))) (tie_refl (tri z z (tri z z (tri x u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_x z (tri z z z) u w) (tie_refl (tri z (tri (tri z z z) x u) w))) (tie_refl (tri z (tri z z z) (tri x u w)))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z z z x u) (tie_refl (tri (tri z z z) x u))) (tie_N23_z z z x u)) (tie_refl w)))) (tie_refl (tri z z (tri z z (tri x u w))))))))) (tie_refl (tri x z (tri z z (tri z z (tri z u w)))))) (tie_refl (tri z z (tri z z (tri z z (tri x u w)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z)
  (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) h))) (tie_refl (tri x z (tri z z (tri z z (tri z u w)))))) (tie_meet (tie_meet (tie_F_xzzz (tri z z (tri z v w'))) (tie_refl (tri x z (tri z z (tri z z (tri z v w')))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z y z (tri z v w')) (tie_refl (tri z (tri y z z) (tri z v w')))) (tie_refl (tri z y (tri z z (tri z v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_z z (tri y z z) v w') (tie_refl (tri z (tri (tri y z z) z v) w'))) (tie_refl (tri z (tri y z z) (tri z v w')))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z y z z v) (tie_refl (tri (tri y z z) z v))) (tie_N23_z y z z v)) (tie_refl w')))) (tie_refl (tri z y (tri z z (tri z v w'))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_F_yzzz v) (tie_refl w')) (tie_refl (tri z (tri y z (tri z z v)) w'))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z z z (tri x v w')) (tie_refl (tri z (tri z z z) (tri x v w')))) (tie_refl (tri z z (tri z z (tri x v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_x z (tri z z z) v w') (tie_refl (tri z (tri (tri z z z) x v) w'))) (tie_refl (tri z (tri z z z) (tri x v w')))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z z z x v) (tie_refl (tri (tri z z z) x v))) (tie_N23_z z z x v)) (tie_refl w')))) (tie_refl (tri z z (tri z z (tri x v w'))))))))))))))

/-- the front letter cancels: a tie of two words that begin with `z` holds with `y` in its place -/
theorem swapF_z_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri z u w) (tri z v w')) :
    R (tri y u w) (tri y v w') :=
  (tie_pbF_z (tie_pbF_z (tie_pbF_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri z z (tri z u w))) (tie_refl (tri y z (tri z z (tri z z (tri z u w)))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z x z (tri z u w)) (tie_refl (tri z (tri x z z) (tri z u w)))) (tie_refl (tri z x (tri z z (tri z u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_z z (tri x z z) u w) (tie_refl (tri z (tri (tri x z z) z u) w))) (tie_refl (tri z (tri x z z) (tri z u w)))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z x z z u) (tie_refl (tri (tri x z z) z u))) (tie_N23_z x z z u)) (tie_refl w)))) (tie_refl (tri z x (tri z z (tri z u w))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_F_xzzz u) (tie_refl w)) (tie_refl (tri z (tri x z (tri z z u)) w))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z z z (tri y u w)) (tie_refl (tri z (tri z z z) (tri y u w)))) (tie_refl (tri z z (tri z z (tri y u w))))) (tie_meet (tie_meet (tie_meet (tie_N23_y z (tri z z z) u w) (tie_refl (tri z (tri (tri z z z) y u) w))) (tie_refl (tri z (tri z z z) (tri y u w)))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z z z y u) (tie_refl (tri (tri z z z) y u))) (tie_N23_z z z y u)) (tie_refl w)))) (tie_refl (tri z z (tri z z (tri y u w))))))))) (tie_refl (tri y z (tri z z (tri z z (tri z u w)))))) (tie_refl (tri z z (tri z z (tri z z (tri y u w)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_cong (tie_refl z)
  (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) h))) (tie_refl (tri y z (tri z z (tri z z (tri z u w)))))) (tie_meet (tie_meet (tie_F_yzzz (tri z z (tri z v w'))) (tie_refl (tri y z (tri z z (tri z z (tri z v w')))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z x z (tri z v w')) (tie_refl (tri z (tri x z z) (tri z v w')))) (tie_refl (tri z x (tri z z (tri z v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_z z (tri x z z) v w') (tie_refl (tri z (tri (tri x z z) z v) w'))) (tie_refl (tri z (tri x z z) (tri z v w')))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z x z z v) (tie_refl (tri (tri x z z) z v))) (tie_N23_z x z z v)) (tie_refl w')))) (tie_refl (tri z x (tri z z (tri z v w'))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_F_xzzz v) (tie_refl w')) (tie_refl (tri z (tri x z (tri z z v)) w'))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N23_z z z z (tri y v w')) (tie_refl (tri z (tri z z z) (tri y v w')))) (tie_refl (tri z z (tri z z (tri y v w'))))) (tie_meet (tie_meet (tie_meet (tie_N23_y z (tri z z z) v w') (tie_refl (tri z (tri (tri z z z) y v) w'))) (tie_refl (tri z (tri z z z) (tri y v w')))) (tie_cong (tie_refl z) (tie_meet (tie_meet (tie_N12_z z z y v) (tie_refl (tri (tri z z z) y v))) (tie_N23_z z z y v)) (tie_refl w')))) (tie_refl (tri z z (tri z z (tri y v w'))))))))))))))

/-- the pull-back along `y x` behind, a derived rule of the cube law: `pull2F_x_y` read at the reversed act -/
theorem pull2B_y_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u y x) (tri v y x)) :
    R u v :=
  (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u y x) x x))) (tie_refl (tri (tri u x x) x z))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri (tri (tri (tri u y x) x x) x x) x y) y y) y y))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri u x x) x z) x x y) (tie_refl (tri (tri (tri (tri u x x) x z) x x) x y))) (tie_refl (tri (tri (tri u x x) x z) (tri x x x) y))) (tie_refl (tri (tri (tri (tri u x x) x z) x x) x y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri u x x) x (tri x x x) y) (tie_refl (tri (tri (tri u x x) x z) (tri x x x) y))) (tie_refl (tri (tri u x x) (tri x z (tri x x x)) y))) (tie_refl (tri (tri (tri u x x) x z) (tri x x x) y))) (tie_cong (tie_refl (tri u x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x z x x) (tie_refl (tri x (tri z x x) x))) (tie_refl (tri x z (tri x x x)))) (tie_meet (tie_N12_x x z x x) (tie_refl (tri (tri x z x) x x)))) (tie_refl y)))) (tie_refl (tri (tri (tri (tri u x x) x z) x x) x y))) (tie_meet (tie_meet (tie_cong
  (tie_refl (tri u x x)) (tie_meet (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z x) (tie_refl (tri (tri x z x) x x))) (tie_refl (tri (tri x x x) x y))) (tie_refl y)) (tie_refl (tri (tri u x x) (tri (tri x z x) x x) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri u x x) x x) x y y) (tie_refl (tri (tri (tri (tri u x x) x x) x x) y y))) (tie_refl (tri (tri (tri u x x) x x) (tri x x y) y))) (tie_refl (tri (tri (tri (tri u x x) x x) x x) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri u x x) x (tri x x y) y) (tie_refl (tri (tri (tri u x x) x x) (tri x x y) y))) (tie_refl (tri (tri u x x) (tri x x (tri x x y)) y))) (tie_refl (tri (tri (tri u x x) x x) (tri x x y) y))) (tie_cong (tie_refl (tri u x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x x x y) (tie_refl (tri x (tri x x x) y))) (tie_refl (tri x x (tri x x y)))) (tie_meet (tie_N12_x x x x y) (tie_refl (tri (tri x x x) x y)))) (tie_refl y)))) (tie_refl (tri (tri (tri (tri u x x) x x) x x) y y))))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y))) (tie_refl (tri (tri (tri (tri (tri (tri u y x) x x) x x) x y) y y) y y))) (tie_refl (tri (tri (tri (tri (tri (tri u x x) x x) x x) y y) y y) y y))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_cong h (tie_refl x) (tie_refl x))
  (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri (tri (tri (tri u y x) x x) x x) x y) y y) y y))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v y x) x x))) (tie_refl (tri (tri v x x) x z))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri (tri (tri (tri v y x) x x) x x) x y) y y) y y))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri v x x) x z) x x y) (tie_refl (tri (tri (tri (tri v x x) x z) x x) x y))) (tie_refl (tri (tri (tri v x x) x z) (tri x x x) y))) (tie_refl (tri (tri (tri (tri v x x) x z) x x) x y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri v x x) x (tri x x x) y) (tie_refl (tri (tri (tri v x x) x z) (tri x x x) y))) (tie_refl (tri (tri v x x) (tri x z (tri x x x)) y))) (tie_refl (tri (tri (tri v x x) x z) (tri x x x) y))) (tie_cong (tie_refl (tri v x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x z x x) (tie_refl (tri x (tri z x x) x))) (tie_refl (tri x z (tri x x x)))) (tie_meet (tie_N12_x x z x x) (tie_refl (tri (tri x z x) x x)))) (tie_refl y))))
  (tie_refl (tri (tri (tri (tri v x x) x z) x x) x y))) (tie_meet (tie_meet (tie_cong (tie_refl (tri v x x)) (tie_meet (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z x) (tie_refl (tri (tri x z x) x x))) (tie_refl (tri (tri x x x) x y))) (tie_refl y)) (tie_refl (tri (tri v x x) (tri (tri x z x) x x) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri v x x) x x) x y y) (tie_refl (tri (tri (tri (tri v x x) x x) x x) y y))) (tie_refl (tri (tri (tri v x x) x x) (tri x x y) y))) (tie_refl (tri (tri (tri (tri v x x) x x) x x) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri v x x) x (tri x x y) y) (tie_refl (tri (tri (tri v x x) x x) (tri x x y) y))) (tie_refl (tri (tri v x x) (tri x x (tri x x y)) y))) (tie_refl (tri (tri (tri v x x) x x) (tri x x y) y))) (tie_cong (tie_refl (tri v x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x x x y) (tie_refl (tri x (tri x x x) y))) (tie_refl (tri x x (tri x x y)))) (tie_meet (tie_N12_x x x x y) (tie_refl (tri (tri x x x) x y)))) (tie_refl y)))) (tie_refl (tri (tri (tri (tri v x x) x x) x x) y y))))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)))))))))))

/-- the pull-back along `z x` behind, a derived rule of the cube law: `pull2F_x_z` read at the reversed act -/
theorem pull2B_z_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u z x) (tri v z x)) :
    R u v :=
  (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbB_z (tie_pbB_z (tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u z x) x x))) (tie_refl (tri (tri u x x) x y))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri (tri (tri (tri u z x) x x) x x) x z) z z) z z))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri u x x) x y) x x z) (tie_refl (tri (tri (tri (tri u x x) x y) x x) x z))) (tie_refl (tri (tri (tri u x x) x y) (tri x x x) z))) (tie_refl (tri (tri (tri (tri u x x) x y) x x) x z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri u x x) x (tri x x x) z) (tie_refl (tri (tri (tri u x x) x y) (tri x x x) z))) (tie_refl (tri (tri u x x) (tri x y (tri x x x)) z))) (tie_refl (tri (tri (tri u x x) x y) (tri x x x) z))) (tie_cong (tie_refl (tri u x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x y x x) (tie_refl (tri x (tri y x x) x))) (tie_refl (tri x y (tri x x x)))) (tie_meet (tie_N12_x x y x x) (tie_refl (tri (tri x y x) x x)))) (tie_refl z)))) (tie_refl (tri (tri (tri (tri u x x) x y) x x) x z))) (tie_meet (tie_meet (tie_cong
  (tie_refl (tri u x x)) (tie_meet (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z x) (tie_refl (tri (tri x y x) x x))) (tie_refl (tri (tri x x x) x z))) (tie_refl z)) (tie_refl (tri (tri u x x) (tri (tri x y x) x x) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri u x x) x x) x z z) (tie_refl (tri (tri (tri (tri u x x) x x) x x) z z))) (tie_refl (tri (tri (tri u x x) x x) (tri x x z) z))) (tie_refl (tri (tri (tri (tri u x x) x x) x x) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri u x x) x (tri x x z) z) (tie_refl (tri (tri (tri u x x) x x) (tri x x z) z))) (tie_refl (tri (tri u x x) (tri x x (tri x x z)) z))) (tie_refl (tri (tri (tri u x x) x x) (tri x x z) z))) (tie_cong (tie_refl (tri u x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x x x z) (tie_refl (tri x (tri x x x) z))) (tie_refl (tri x x (tri x x z)))) (tie_meet (tie_N12_x x x x z) (tie_refl (tri (tri x x x) x z)))) (tie_refl z)))) (tie_refl (tri (tri (tri (tri u x x) x x) x x) z z))))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z))) (tie_refl (tri (tri (tri (tri (tri (tri u z x) x x) x x) x z) z z) z z))) (tie_refl (tri (tri (tri (tri (tri (tri u x x) x x) x x) z z) z z) z z))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_cong h (tie_refl x) (tie_refl x))
  (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri (tri (tri (tri u z x) x x) x x) x z) z z) z z))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v z x) x x))) (tie_refl (tri (tri v x x) x y))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri (tri (tri (tri v z x) x x) x x) x z) z z) z z))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri v x x) x y) x x z) (tie_refl (tri (tri (tri (tri v x x) x y) x x) x z))) (tie_refl (tri (tri (tri v x x) x y) (tri x x x) z))) (tie_refl (tri (tri (tri (tri v x x) x y) x x) x z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri v x x) x (tri x x x) z) (tie_refl (tri (tri (tri v x x) x y) (tri x x x) z))) (tie_refl (tri (tri v x x) (tri x y (tri x x x)) z))) (tie_refl (tri (tri (tri v x x) x y) (tri x x x) z))) (tie_cong (tie_refl (tri v x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x y x x) (tie_refl (tri x (tri y x x) x))) (tie_refl (tri x y (tri x x x)))) (tie_meet (tie_N12_x x y x x) (tie_refl (tri (tri x y x) x x)))) (tie_refl z))))
  (tie_refl (tri (tri (tri (tri v x x) x y) x x) x z))) (tie_meet (tie_meet (tie_cong (tie_refl (tri v x x)) (tie_meet (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z x) (tie_refl (tri (tri x y x) x x))) (tie_refl (tri (tri x x x) x z))) (tie_refl z)) (tie_refl (tri (tri v x x) (tri (tri x y x) x x) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri (tri v x x) x x) x z z) (tie_refl (tri (tri (tri (tri v x x) x x) x x) z z))) (tie_refl (tri (tri (tri v x x) x x) (tri x x z) z))) (tie_refl (tri (tri (tri (tri v x x) x x) x x) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri v x x) x (tri x x z) z) (tie_refl (tri (tri (tri v x x) x x) (tri x x z) z))) (tie_refl (tri (tri v x x) (tri x x (tri x x z)) z))) (tie_refl (tri (tri (tri v x x) x x) (tri x x z) z))) (tie_cong (tie_refl (tri v x x)) (tie_meet (tie_meet (tie_meet (tie_N23_x x x x z) (tie_refl (tri x (tri x x x) z))) (tie_refl (tri x x (tri x x z)))) (tie_meet (tie_N12_x x x x z) (tie_refl (tri (tri x x x) x z)))) (tie_refl z)))) (tie_refl (tri (tri (tri (tri v x x) x x) x x) z z))))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)))))))))))

/-- the pull-back along `x y` behind, a derived rule of the cube law: `pull2F_y_x` read at the reversed act -/
theorem pull2B_x_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u x y) (tri v x y)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u x y) y y))) (tie_refl (tri (tri u y y) y z))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri (tri (tri (tri u x y) y y) y y) y x) x x) x x))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri u y y) y z) y y x) (tie_refl (tri (tri (tri (tri u y y) y z) y y) y x))) (tie_refl (tri (tri (tri u y y) y z) (tri y y y) x))) (tie_refl (tri (tri (tri (tri u y y) y z) y y) y x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri u y y) y (tri y y y) x) (tie_refl (tri (tri (tri u y y) y z) (tri y y y) x))) (tie_refl (tri (tri u y y) (tri y z (tri y y y)) x))) (tie_refl (tri (tri (tri u y y) y z) (tri y y y) x))) (tie_cong (tie_refl (tri u y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y z y y) (tie_refl (tri y (tri z y y) y))) (tie_refl (tri y z (tri y y y)))) (tie_meet (tie_N12_y y z y y) (tie_refl (tri (tri y z y) y y)))) (tie_refl x)))) (tie_refl (tri (tri (tri (tri u y y) y z) y y) y x))) (tie_meet (tie_meet (tie_cong
  (tie_refl (tri u y y)) (tie_meet (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z y) (tie_refl (tri (tri y z y) y y))) (tie_refl (tri (tri y y y) y x))) (tie_refl x)) (tie_refl (tri (tri u y y) (tri (tri y z y) y y) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri u y y) y y) y x x) (tie_refl (tri (tri (tri (tri u y y) y y) y y) x x))) (tie_refl (tri (tri (tri u y y) y y) (tri y y x) x))) (tie_refl (tri (tri (tri (tri u y y) y y) y y) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri u y y) y (tri y y x) x) (tie_refl (tri (tri (tri u y y) y y) (tri y y x) x))) (tie_refl (tri (tri u y y) (tri y y (tri y y x)) x))) (tie_refl (tri (tri (tri u y y) y y) (tri y y x) x))) (tie_cong (tie_refl (tri u y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y y y x) (tie_refl (tri y (tri y y y) x))) (tie_refl (tri y y (tri y y x)))) (tie_meet (tie_N12_y y y y x) (tie_refl (tri (tri y y y) y x)))) (tie_refl x)))) (tie_refl (tri (tri (tri (tri u y y) y y) y y) x x))))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x))) (tie_refl (tri (tri (tri (tri (tri (tri u x y) y y) y y) y x) x x) x x))) (tie_refl (tri (tri (tri (tri (tri (tri u y y) y y) y y) x x) x x) x x))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_cong h (tie_refl y) (tie_refl y))
  (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri (tri (tri (tri u x y) y y) y y) y x) x x) x x))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v x y) y y))) (tie_refl (tri (tri v y y) y z))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri (tri (tri (tri v x y) y y) y y) y x) x x) x x))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri v y y) y z) y y x) (tie_refl (tri (tri (tri (tri v y y) y z) y y) y x))) (tie_refl (tri (tri (tri v y y) y z) (tri y y y) x))) (tie_refl (tri (tri (tri (tri v y y) y z) y y) y x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri v y y) y (tri y y y) x) (tie_refl (tri (tri (tri v y y) y z) (tri y y y) x))) (tie_refl (tri (tri v y y) (tri y z (tri y y y)) x))) (tie_refl (tri (tri (tri v y y) y z) (tri y y y) x))) (tie_cong (tie_refl (tri v y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y z y y) (tie_refl (tri y (tri z y y) y))) (tie_refl (tri y z (tri y y y)))) (tie_meet (tie_N12_y y z y y) (tie_refl (tri (tri y z y) y y)))) (tie_refl x))))
  (tie_refl (tri (tri (tri (tri v y y) y z) y y) y x))) (tie_meet (tie_meet (tie_cong (tie_refl (tri v y y)) (tie_meet (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z y) (tie_refl (tri (tri y z y) y y))) (tie_refl (tri (tri y y y) y x))) (tie_refl x)) (tie_refl (tri (tri v y y) (tri (tri y z y) y y) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri v y y) y y) y x x) (tie_refl (tri (tri (tri (tri v y y) y y) y y) x x))) (tie_refl (tri (tri (tri v y y) y y) (tri y y x) x))) (tie_refl (tri (tri (tri (tri v y y) y y) y y) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri v y y) y (tri y y x) x) (tie_refl (tri (tri (tri v y y) y y) (tri y y x) x))) (tie_refl (tri (tri v y y) (tri y y (tri y y x)) x))) (tie_refl (tri (tri (tri v y y) y y) (tri y y x) x))) (tie_cong (tie_refl (tri v y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y y y x) (tie_refl (tri y (tri y y y) x))) (tie_refl (tri y y (tri y y x)))) (tie_meet (tie_N12_y y y y x) (tie_refl (tri (tri y y y) y x)))) (tie_refl x)))) (tie_refl (tri (tri (tri (tri v y y) y y) y y) x x))))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)))))))))))

/-- the pull-back along `z y` behind, a derived rule of the cube law: `pull2F_y_z` read at the reversed act -/
theorem pull2B_z_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u z y) (tri v z y)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_pbB_z (tie_pbB_z (tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u z y) y y))) (tie_refl (tri (tri u y y) y x))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri (tri (tri (tri u z y) y y) y y) y z) z z) z z))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri u y y) y x) y y z) (tie_refl (tri (tri (tri (tri u y y) y x) y y) y z))) (tie_refl (tri (tri (tri u y y) y x) (tri y y y) z))) (tie_refl (tri (tri (tri (tri u y y) y x) y y) y z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri u y y) y (tri y y y) z) (tie_refl (tri (tri (tri u y y) y x) (tri y y y) z))) (tie_refl (tri (tri u y y) (tri y x (tri y y y)) z))) (tie_refl (tri (tri (tri u y y) y x) (tri y y y) z))) (tie_cong (tie_refl (tri u y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y x y y) (tie_refl (tri y (tri x y y) y))) (tie_refl (tri y x (tri y y y)))) (tie_meet (tie_N12_y y x y y) (tie_refl (tri (tri y x y) y y)))) (tie_refl z)))) (tie_refl (tri (tri (tri (tri u y y) y x) y y) y z))) (tie_meet (tie_meet (tie_cong
  (tie_refl (tri u y y)) (tie_meet (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z y) (tie_refl (tri (tri y x y) y y))) (tie_refl (tri (tri y y y) y z))) (tie_refl z)) (tie_refl (tri (tri u y y) (tri (tri y x y) y y) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri u y y) y y) y z z) (tie_refl (tri (tri (tri (tri u y y) y y) y y) z z))) (tie_refl (tri (tri (tri u y y) y y) (tri y y z) z))) (tie_refl (tri (tri (tri (tri u y y) y y) y y) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri u y y) y (tri y y z) z) (tie_refl (tri (tri (tri u y y) y y) (tri y y z) z))) (tie_refl (tri (tri u y y) (tri y y (tri y y z)) z))) (tie_refl (tri (tri (tri u y y) y y) (tri y y z) z))) (tie_cong (tie_refl (tri u y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y y y z) (tie_refl (tri y (tri y y y) z))) (tie_refl (tri y y (tri y y z)))) (tie_meet (tie_N12_y y y y z) (tie_refl (tri (tri y y y) y z)))) (tie_refl z)))) (tie_refl (tri (tri (tri (tri u y y) y y) y y) z z))))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z))) (tie_refl (tri (tri (tri (tri (tri (tri u z y) y y) y y) y z) z z) z z))) (tie_refl (tri (tri (tri (tri (tri (tri u y y) y y) y y) z z) z z) z z))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_cong h (tie_refl y) (tie_refl y))
  (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri (tri (tri (tri u z y) y y) y y) y z) z z) z z))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v z y) y y))) (tie_refl (tri (tri v y y) y x))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl (tri (tri (tri (tri (tri (tri v z y) y y) y y) y z) z z) z z))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri v y y) y x) y y z) (tie_refl (tri (tri (tri (tri v y y) y x) y y) y z))) (tie_refl (tri (tri (tri v y y) y x) (tri y y y) z))) (tie_refl (tri (tri (tri (tri v y y) y x) y y) y z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri v y y) y (tri y y y) z) (tie_refl (tri (tri (tri v y y) y x) (tri y y y) z))) (tie_refl (tri (tri v y y) (tri y x (tri y y y)) z))) (tie_refl (tri (tri (tri v y y) y x) (tri y y y) z))) (tie_cong (tie_refl (tri v y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y x y y) (tie_refl (tri y (tri x y y) y))) (tie_refl (tri y x (tri y y y)))) (tie_meet (tie_N12_y y x y y) (tie_refl (tri (tri y x y) y y)))) (tie_refl z))))
  (tie_refl (tri (tri (tri (tri v y y) y x) y y) y z))) (tie_meet (tie_meet (tie_cong (tie_refl (tri v y y)) (tie_meet (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z y) (tie_refl (tri (tri y x y) y y))) (tie_refl (tri (tri y y y) y z))) (tie_refl z)) (tie_refl (tri (tri v y y) (tri (tri y x y) y y) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri (tri v y y) y y) y z z) (tie_refl (tri (tri (tri (tri v y y) y y) y y) z z))) (tie_refl (tri (tri (tri v y y) y y) (tri y y z) z))) (tie_refl (tri (tri (tri (tri v y y) y y) y y) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri v y y) y (tri y y z) z) (tie_refl (tri (tri (tri v y y) y y) (tri y y z) z))) (tie_refl (tri (tri v y y) (tri y y (tri y y z)) z))) (tie_refl (tri (tri (tri v y y) y y) (tri y y z) z))) (tie_cong (tie_refl (tri v y y)) (tie_meet (tie_meet (tie_meet (tie_N23_y y y y z) (tie_refl (tri y (tri y y y) z))) (tie_refl (tri y y (tri y y z)))) (tie_meet (tie_N12_y y y y z) (tie_refl (tri (tri y y y) y z)))) (tie_refl z)))) (tie_refl (tri (tri (tri (tri v y y) y y) y y) z z))))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)))))))))))

/-- the pull-back along `x z` behind, a derived rule of the cube law: `pull2F_z_x` read at the reversed act -/
theorem pull2B_x_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u x z) (tri v x z)) :
    R u v :=
  (tie_pbB_z (tie_pbB_z (tie_pbB_z (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u x z) z z))) (tie_refl (tri (tri u z z) z y))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri (tri (tri (tri u x z) z z) z z) z x) x x) x x))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri u z z) z y) z z x) (tie_refl (tri (tri (tri (tri u z z) z y) z z) z x))) (tie_refl (tri (tri (tri u z z) z y) (tri z z z) x))) (tie_refl (tri (tri (tri (tri u z z) z y) z z) z x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri u z z) z (tri z z z) x) (tie_refl (tri (tri (tri u z z) z y) (tri z z z) x))) (tie_refl (tri (tri u z z) (tri z y (tri z z z)) x))) (tie_refl (tri (tri (tri u z z) z y) (tri z z z) x))) (tie_cong (tie_refl (tri u z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z y z z) (tie_refl (tri z (tri y z z) z))) (tie_refl (tri z y (tri z z z)))) (tie_meet (tie_N12_z z y z z) (tie_refl (tri (tri z y z) z z)))) (tie_refl x)))) (tie_refl (tri (tri (tri (tri u z z) z y) z z) z x))) (tie_meet (tie_meet (tie_cong
  (tie_refl (tri u z z)) (tie_meet (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z z) (tie_refl (tri (tri z y z) z z))) (tie_refl (tri (tri z z z) z x))) (tie_refl x)) (tie_refl (tri (tri u z z) (tri (tri z y z) z z) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri u z z) z z) z x x) (tie_refl (tri (tri (tri (tri u z z) z z) z z) x x))) (tie_refl (tri (tri (tri u z z) z z) (tri z z x) x))) (tie_refl (tri (tri (tri (tri u z z) z z) z z) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri u z z) z (tri z z x) x) (tie_refl (tri (tri (tri u z z) z z) (tri z z x) x))) (tie_refl (tri (tri u z z) (tri z z (tri z z x)) x))) (tie_refl (tri (tri (tri u z z) z z) (tri z z x) x))) (tie_cong (tie_refl (tri u z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z z z x) (tie_refl (tri z (tri z z z) x))) (tie_refl (tri z z (tri z z x)))) (tie_meet (tie_N12_z z z z x) (tie_refl (tri (tri z z z) z x)))) (tie_refl x)))) (tie_refl (tri (tri (tri (tri u z z) z z) z z) x x))))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x))) (tie_refl (tri (tri (tri (tri (tri (tri u x z) z z) z z) z x) x x) x x))) (tie_refl (tri (tri (tri (tri (tri (tri u z z) z z) z z) x x) x x) x x))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_cong h (tie_refl z) (tie_refl z))
  (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri (tri (tri (tri u x z) z z) z z) z x) x x) x x))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v x z) z z))) (tie_refl (tri (tri v z z) z y))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl (tri (tri (tri (tri (tri (tri v x z) z z) z z) z x) x x) x x))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri v z z) z y) z z x) (tie_refl (tri (tri (tri (tri v z z) z y) z z) z x))) (tie_refl (tri (tri (tri v z z) z y) (tri z z z) x))) (tie_refl (tri (tri (tri (tri v z z) z y) z z) z x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri v z z) z (tri z z z) x) (tie_refl (tri (tri (tri v z z) z y) (tri z z z) x))) (tie_refl (tri (tri v z z) (tri z y (tri z z z)) x))) (tie_refl (tri (tri (tri v z z) z y) (tri z z z) x))) (tie_cong (tie_refl (tri v z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z y z z) (tie_refl (tri z (tri y z z) z))) (tie_refl (tri z y (tri z z z)))) (tie_meet (tie_N12_z z y z z) (tie_refl (tri (tri z y z) z z)))) (tie_refl x))))
  (tie_refl (tri (tri (tri (tri v z z) z y) z z) z x))) (tie_meet (tie_meet (tie_cong (tie_refl (tri v z z)) (tie_meet (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z z) (tie_refl (tri (tri z y z) z z))) (tie_refl (tri (tri z z z) z x))) (tie_refl x)) (tie_refl (tri (tri v z z) (tri (tri z y z) z z) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri v z z) z z) z x x) (tie_refl (tri (tri (tri (tri v z z) z z) z z) x x))) (tie_refl (tri (tri (tri v z z) z z) (tri z z x) x))) (tie_refl (tri (tri (tri (tri v z z) z z) z z) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri v z z) z (tri z z x) x) (tie_refl (tri (tri (tri v z z) z z) (tri z z x) x))) (tie_refl (tri (tri v z z) (tri z z (tri z z x)) x))) (tie_refl (tri (tri (tri v z z) z z) (tri z z x) x))) (tie_cong (tie_refl (tri v z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z z z x) (tie_refl (tri z (tri z z z) x))) (tie_refl (tri z z (tri z z x)))) (tie_meet (tie_N12_z z z z x) (tie_refl (tri (tri z z z) z x)))) (tie_refl x)))) (tie_refl (tri (tri (tri (tri v z z) z z) z z) x x))))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)))))))))))

/-- the pull-back along `y z` behind, a derived rule of the cube law: `pull2F_z_y` read at the reversed act -/
theorem pull2B_y_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u y z) (tri v y z)) :
    R u v :=
  (tie_pbB_z (tie_pbB_z (tie_pbB_z (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u y z) z z))) (tie_refl (tri (tri u z z) z x))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri (tri (tri (tri u y z) z z) z z) z y) y y) y y))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri u z z) z x) z z y) (tie_refl (tri (tri (tri (tri u z z) z x) z z) z y))) (tie_refl (tri (tri (tri u z z) z x) (tri z z z) y))) (tie_refl (tri (tri (tri (tri u z z) z x) z z) z y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri u z z) z (tri z z z) y) (tie_refl (tri (tri (tri u z z) z x) (tri z z z) y))) (tie_refl (tri (tri u z z) (tri z x (tri z z z)) y))) (tie_refl (tri (tri (tri u z z) z x) (tri z z z) y))) (tie_cong (tie_refl (tri u z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z x z z) (tie_refl (tri z (tri x z z) z))) (tie_refl (tri z x (tri z z z)))) (tie_meet (tie_N12_z z x z z) (tie_refl (tri (tri z x z) z z)))) (tie_refl y)))) (tie_refl (tri (tri (tri (tri u z z) z x) z z) z y))) (tie_meet (tie_meet (tie_cong
  (tie_refl (tri u z z)) (tie_meet (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z z) (tie_refl (tri (tri z x z) z z))) (tie_refl (tri (tri z z z) z y))) (tie_refl y)) (tie_refl (tri (tri u z z) (tri (tri z x z) z z) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri u z z) z z) z y y) (tie_refl (tri (tri (tri (tri u z z) z z) z z) y y))) (tie_refl (tri (tri (tri u z z) z z) (tri z z y) y))) (tie_refl (tri (tri (tri (tri u z z) z z) z z) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri u z z) z (tri z z y) y) (tie_refl (tri (tri (tri u z z) z z) (tri z z y) y))) (tie_refl (tri (tri u z z) (tri z z (tri z z y)) y))) (tie_refl (tri (tri (tri u z z) z z) (tri z z y) y))) (tie_cong (tie_refl (tri u z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z z z y) (tie_refl (tri z (tri z z z) y))) (tie_refl (tri z z (tri z z y)))) (tie_meet (tie_N12_z z z z y) (tie_refl (tri (tri z z z) z y)))) (tie_refl y)))) (tie_refl (tri (tri (tri (tri u z z) z z) z z) y y))))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y))) (tie_refl (tri (tri (tri (tri (tri (tri u y z) z z) z z) z y) y y) y y))) (tie_refl (tri (tri (tri (tri (tri (tri u z z) z z) z z) y y) y y) y y))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_cong h (tie_refl z) (tie_refl z))
  (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri (tri (tri (tri u y z) z z) z z) z y) y y) y y))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong (tie_cong (tie_meet (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v y z) z z))) (tie_refl (tri (tri v z z) z x))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl (tri (tri (tri (tri (tri (tri v y z) z z) z z) z y) y y) y y))) (tie_cong (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri v z z) z x) z z y) (tie_refl (tri (tri (tri (tri v z z) z x) z z) z y))) (tie_refl (tri (tri (tri v z z) z x) (tri z z z) y))) (tie_refl (tri (tri (tri (tri v z z) z x) z z) z y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri v z z) z (tri z z z) y) (tie_refl (tri (tri (tri v z z) z x) (tri z z z) y))) (tie_refl (tri (tri v z z) (tri z x (tri z z z)) y))) (tie_refl (tri (tri (tri v z z) z x) (tri z z z) y))) (tie_cong (tie_refl (tri v z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z x z z) (tie_refl (tri z (tri x z z) z))) (tie_refl (tri z x (tri z z z)))) (tie_meet (tie_N12_z z x z z) (tie_refl (tri (tri z x z) z z)))) (tie_refl y))))
  (tie_refl (tri (tri (tri (tri v z z) z x) z z) z y))) (tie_meet (tie_meet (tie_cong (tie_refl (tri v z z)) (tie_meet (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z z) (tie_refl (tri (tri z x z) z z))) (tie_refl (tri (tri z z z) z y))) (tie_refl y)) (tie_refl (tri (tri v z z) (tri (tri z x z) z z) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri (tri v z z) z z) z y y) (tie_refl (tri (tri (tri (tri v z z) z z) z z) y y))) (tie_refl (tri (tri (tri v z z) z z) (tri z z y) y))) (tie_refl (tri (tri (tri (tri v z z) z z) z z) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri v z z) z (tri z z y) y) (tie_refl (tri (tri (tri v z z) z z) (tri z z y) y))) (tie_refl (tri (tri v z z) (tri z z (tri z z y)) y))) (tie_refl (tri (tri (tri v z z) z z) (tri z z y) y))) (tie_cong (tie_refl (tri v z z)) (tie_meet (tie_meet (tie_meet (tie_N23_z z z z y) (tie_refl (tri z (tri z z z) y))) (tie_refl (tri z z (tri z z y)))) (tie_meet (tie_N12_z z z z y) (tie_refl (tri (tri z z z) z y)))) (tie_refl y)))) (tie_refl (tri (tri (tri (tri v z z) z z) z z) y y))))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)))))))))))

/-- the last letter cancels: a tie of two words that end with `x` holds with `y` in its place (`swapF_x_y` read at the reversed act) -/
theorem swapB_x_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri w u x) (tri w' v x)) :
    R (tri w u y) (tri w' v y) :=
  (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w u x) x x)) (tie_refl (tri (tri (tri (tri w u x) x x) z x) x x))) (tie_refl (tri (tri (tri (tri w u x) x x) x x) x y))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri w u x) x z x) (tie_refl (tri (tri (tri w u x) x x) z x))) (tie_refl (tri (tri w u x) (tri x x z) x))) (tie_refl (tri (tri (tri w u x) x x) z x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w u (tri x x z) x) (tie_refl (tri (tri w u x) (tri x x z) x))) (tie_refl (tri w (tri u x (tri x x z)) x))) (tie_refl (tri (tri w u x) (tri x x z) x))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_x u x x z) (tie_refl (tri u (tri x x x) z))) (tie_refl (tri u x (tri x x z)))) (tie_meet (tie_N12_x u x x z) (tie_refl (tri (tri u x x) x z)))) (tie_refl x)))) (tie_refl (tri (tri (tri w u x) x x) z x))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u y x) x x))) (tie_refl x)) (tie_refl (tri w
  (tri (tri u x x) x z) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri w u y) x x x) (tie_refl (tri (tri (tri w u y) x x) x x))) (tie_refl (tri (tri w u y) (tri x x x) x))) (tie_refl (tri (tri (tri w u y) x x) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w u (tri x x x) x) (tie_refl (tri (tri w u y) (tri x x x) x))) (tie_refl (tri w (tri u y (tri x x x)) x))) (tie_refl (tri (tri w u y) (tri x x x) x))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_x u y x x) (tie_refl (tri u (tri y x x) x))) (tie_refl (tri u y (tri x x x)))) (tie_meet (tie_N12_x u y x x) (tie_refl (tri (tri u y x) x x)))) (tie_refl x)))) (tie_refl (tri (tri (tri w u y) x x) x x))))) (tie_refl x) (tie_refl x))) (tie_refl (tri (tri (tri (tri w u x) x x) x x) x y))) (tie_refl (tri (tri (tri (tri w u y) x x) x x) x x))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong h (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl y)) (tie_refl (tri (tri (tri (tri w u x) x x) x x) x y))) (tie_meet (tie_meet (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w' v x) x x)) (tie_refl (tri (tri (tri (tri w' v x) x x) z x) x x))) (tie_refl (tri (tri (tri (tri w' v x) x x) x x) x y))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet
  (tie_N12_x (tri w' v x) x z x) (tie_refl (tri (tri (tri w' v x) x x) z x))) (tie_refl (tri (tri w' v x) (tri x x z) x))) (tie_refl (tri (tri (tri w' v x) x x) z x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w' v (tri x x z) x) (tie_refl (tri (tri w' v x) (tri x x z) x))) (tie_refl (tri w' (tri v x (tri x x z)) x))) (tie_refl (tri (tri w' v x) (tri x x z) x))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet (tie_N23_x v x x z) (tie_refl (tri v (tri x x x) z))) (tie_refl (tri v x (tri x x z)))) (tie_meet (tie_N12_x v x x z) (tie_refl (tri (tri v x x) x z)))) (tie_refl x)))) (tie_refl (tri (tri (tri w' v x) x x) z x))) (tie_meet (tie_meet (tie_cong (tie_refl w') (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v y x) x x))) (tie_refl x)) (tie_refl (tri w' (tri (tri v x x) x z) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri w' v y) x x x) (tie_refl (tri (tri (tri w' v y) x x) x x))) (tie_refl (tri (tri w' v y) (tri x x x) x))) (tie_refl (tri (tri (tri w' v y) x x) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w' v (tri x x x) x) (tie_refl (tri (tri w' v y) (tri x x x) x))) (tie_refl (tri w' (tri v y (tri x x x)) x))) (tie_refl (tri (tri w' v y) (tri x x x) x))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet
  (tie_N23_x v y x x) (tie_refl (tri v (tri y x x) x))) (tie_refl (tri v y (tri x x x)))) (tie_meet (tie_N12_x v y x x) (tie_refl (tri (tri v y x) x x)))) (tie_refl x)))) (tie_refl (tri (tri (tri w' v y) x x) x x))))) (tie_refl x) (tie_refl x))))))))

/-- the last letter cancels: a tie of two words that end with `x` holds with `z` in its place (`swapF_x_z` read at the reversed act) -/
theorem swapB_x_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri w u x) (tri w' v x)) :
    R (tri w u z) (tri w' v z) :=
  (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w u x) x x)) (tie_refl (tri (tri (tri (tri w u x) x x) y x) x x))) (tie_refl (tri (tri (tri (tri w u x) x x) x x) x z))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri w u x) x y x) (tie_refl (tri (tri (tri w u x) x x) y x))) (tie_refl (tri (tri w u x) (tri x x y) x))) (tie_refl (tri (tri (tri w u x) x x) y x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w u (tri x x y) x) (tie_refl (tri (tri w u x) (tri x x y) x))) (tie_refl (tri w (tri u x (tri x x y)) x))) (tie_refl (tri (tri w u x) (tri x x y) x))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_x u x x y) (tie_refl (tri u (tri x x x) y))) (tie_refl (tri u x (tri x x y)))) (tie_meet (tie_N12_x u x x y) (tie_refl (tri (tri u x x) x y)))) (tie_refl x)))) (tie_refl (tri (tri (tri w u x) x x) y x))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u z x) x x))) (tie_refl x)) (tie_refl (tri w
  (tri (tri u x x) x y) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri w u z) x x x) (tie_refl (tri (tri (tri w u z) x x) x x))) (tie_refl (tri (tri w u z) (tri x x x) x))) (tie_refl (tri (tri (tri w u z) x x) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w u (tri x x x) x) (tie_refl (tri (tri w u z) (tri x x x) x))) (tie_refl (tri w (tri u z (tri x x x)) x))) (tie_refl (tri (tri w u z) (tri x x x) x))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_x u z x x) (tie_refl (tri u (tri z x x) x))) (tie_refl (tri u z (tri x x x)))) (tie_meet (tie_N12_x u z x x) (tie_refl (tri (tri u z x) x x)))) (tie_refl x)))) (tie_refl (tri (tri (tri w u z) x x) x x))))) (tie_refl x) (tie_refl x))) (tie_refl (tri (tri (tri (tri w u x) x x) x x) x z))) (tie_refl (tri (tri (tri (tri w u z) x x) x x) x x))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong h (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl z)) (tie_refl (tri (tri (tri (tri w u x) x x) x x) x z))) (tie_meet (tie_meet (tie_meet (clauseB_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w' v x) x x)) (tie_refl (tri (tri (tri (tri w' v x) x x) y x) x x))) (tie_refl (tri (tri (tri (tri w' v x) x x) x x) x z))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet
  (tie_N12_x (tri w' v x) x y x) (tie_refl (tri (tri (tri w' v x) x x) y x))) (tie_refl (tri (tri w' v x) (tri x x y) x))) (tie_refl (tri (tri (tri w' v x) x x) y x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w' v (tri x x y) x) (tie_refl (tri (tri w' v x) (tri x x y) x))) (tie_refl (tri w' (tri v x (tri x x y)) x))) (tie_refl (tri (tri w' v x) (tri x x y) x))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet (tie_N23_x v x x y) (tie_refl (tri v (tri x x x) y))) (tie_refl (tri v x (tri x x y)))) (tie_meet (tie_N12_x v x x y) (tie_refl (tri (tri v x x) x y)))) (tie_refl x)))) (tie_refl (tri (tri (tri w' v x) x x) y x))) (tie_meet (tie_meet (tie_cong (tie_refl w') (tie_meet (clauseB_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v z x) x x))) (tie_refl x)) (tie_refl (tri w' (tri (tri v x x) x y) x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x (tri w' v z) x x x) (tie_refl (tri (tri (tri w' v z) x x) x x))) (tie_refl (tri (tri w' v z) (tri x x x) x))) (tie_refl (tri (tri (tri w' v z) x x) x x))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w' v (tri x x x) x) (tie_refl (tri (tri w' v z) (tri x x x) x))) (tie_refl (tri w' (tri v z (tri x x x)) x))) (tie_refl (tri (tri w' v z) (tri x x x) x))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet
  (tie_N23_x v z x x) (tie_refl (tri v (tri z x x) x))) (tie_refl (tri v z (tri x x x)))) (tie_meet (tie_N12_x v z x x) (tie_refl (tri (tri v z x) x x)))) (tie_refl x)))) (tie_refl (tri (tri (tri w' v z) x x) x x))))) (tie_refl x) (tie_refl x))))))))

/-- the last letter cancels: a tie of two words that end with `y` holds with `x` in its place (`swapF_y_x` read at the reversed act) -/
theorem swapB_y_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri w u y) (tri w' v y)) :
    R (tri w u x) (tri w' v x) :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w u y) y y)) (tie_refl (tri (tri (tri (tri w u y) y y) z y) y y))) (tie_refl (tri (tri (tri (tri w u y) y y) y y) y x))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri w u y) y z y) (tie_refl (tri (tri (tri w u y) y y) z y))) (tie_refl (tri (tri w u y) (tri y y z) y))) (tie_refl (tri (tri (tri w u y) y y) z y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w u (tri y y z) y) (tie_refl (tri (tri w u y) (tri y y z) y))) (tie_refl (tri w (tri u y (tri y y z)) y))) (tie_refl (tri (tri w u y) (tri y y z) y))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_y u y y z) (tie_refl (tri u (tri y y y) z))) (tie_refl (tri u y (tri y y z)))) (tie_meet (tie_N12_y u y y z) (tie_refl (tri (tri u y y) y z)))) (tie_refl y)))) (tie_refl (tri (tri (tri w u y) y y) z y))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u x y) y y))) (tie_refl y)) (tie_refl (tri w
  (tri (tri u y y) y z) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri w u x) y y y) (tie_refl (tri (tri (tri w u x) y y) y y))) (tie_refl (tri (tri w u x) (tri y y y) y))) (tie_refl (tri (tri (tri w u x) y y) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w u (tri y y y) y) (tie_refl (tri (tri w u x) (tri y y y) y))) (tie_refl (tri w (tri u x (tri y y y)) y))) (tie_refl (tri (tri w u x) (tri y y y) y))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_y u x y y) (tie_refl (tri u (tri x y y) y))) (tie_refl (tri u x (tri y y y)))) (tie_meet (tie_N12_y u x y y) (tie_refl (tri (tri u x y) y y)))) (tie_refl y)))) (tie_refl (tri (tri (tri w u x) y y) y y))))) (tie_refl y) (tie_refl y))) (tie_refl (tri (tri (tri (tri w u y) y y) y y) y x))) (tie_refl (tri (tri (tri (tri w u x) y y) y y) y y))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong h (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl x)) (tie_refl (tri (tri (tri (tri w u y) y y) y y) y x))) (tie_meet (tie_meet (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w' v y) y y)) (tie_refl (tri (tri (tri (tri w' v y) y y) z y) y y))) (tie_refl (tri (tri (tri (tri w' v y) y y) y y) y x))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet
  (tie_N12_y (tri w' v y) y z y) (tie_refl (tri (tri (tri w' v y) y y) z y))) (tie_refl (tri (tri w' v y) (tri y y z) y))) (tie_refl (tri (tri (tri w' v y) y y) z y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w' v (tri y y z) y) (tie_refl (tri (tri w' v y) (tri y y z) y))) (tie_refl (tri w' (tri v y (tri y y z)) y))) (tie_refl (tri (tri w' v y) (tri y y z) y))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet (tie_N23_y v y y z) (tie_refl (tri v (tri y y y) z))) (tie_refl (tri v y (tri y y z)))) (tie_meet (tie_N12_y v y y z) (tie_refl (tri (tri v y y) y z)))) (tie_refl y)))) (tie_refl (tri (tri (tri w' v y) y y) z y))) (tie_meet (tie_meet (tie_cong (tie_refl w') (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v x y) y y))) (tie_refl y)) (tie_refl (tri w' (tri (tri v y y) y z) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri w' v x) y y y) (tie_refl (tri (tri (tri w' v x) y y) y y))) (tie_refl (tri (tri w' v x) (tri y y y) y))) (tie_refl (tri (tri (tri w' v x) y y) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w' v (tri y y y) y) (tie_refl (tri (tri w' v x) (tri y y y) y))) (tie_refl (tri w' (tri v x (tri y y y)) y))) (tie_refl (tri (tri w' v x) (tri y y y) y))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet
  (tie_N23_y v x y y) (tie_refl (tri v (tri x y y) y))) (tie_refl (tri v x (tri y y y)))) (tie_meet (tie_N12_y v x y y) (tie_refl (tri (tri v x y) y y)))) (tie_refl y)))) (tie_refl (tri (tri (tri w' v x) y y) y y))))) (tie_refl y) (tie_refl y))))))))

/-- the last letter cancels: a tie of two words that end with `y` holds with `z` in its place (`swapF_y_z` read at the reversed act) -/
theorem swapB_y_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri w u y) (tri w' v y)) :
    R (tri w u z) (tri w' v z) :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w u y) y y)) (tie_refl (tri (tri (tri (tri w u y) y y) x y) y y))) (tie_refl (tri (tri (tri (tri w u y) y y) y y) y z))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri w u y) y x y) (tie_refl (tri (tri (tri w u y) y y) x y))) (tie_refl (tri (tri w u y) (tri y y x) y))) (tie_refl (tri (tri (tri w u y) y y) x y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w u (tri y y x) y) (tie_refl (tri (tri w u y) (tri y y x) y))) (tie_refl (tri w (tri u y (tri y y x)) y))) (tie_refl (tri (tri w u y) (tri y y x) y))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_y u y y x) (tie_refl (tri u (tri y y y) x))) (tie_refl (tri u y (tri y y x)))) (tie_meet (tie_N12_y u y y x) (tie_refl (tri (tri u y y) y x)))) (tie_refl y)))) (tie_refl (tri (tri (tri w u y) y y) x y))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u z y) y y))) (tie_refl y)) (tie_refl (tri w
  (tri (tri u y y) y x) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri w u z) y y y) (tie_refl (tri (tri (tri w u z) y y) y y))) (tie_refl (tri (tri w u z) (tri y y y) y))) (tie_refl (tri (tri (tri w u z) y y) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w u (tri y y y) y) (tie_refl (tri (tri w u z) (tri y y y) y))) (tie_refl (tri w (tri u z (tri y y y)) y))) (tie_refl (tri (tri w u z) (tri y y y) y))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_y u z y y) (tie_refl (tri u (tri z y y) y))) (tie_refl (tri u z (tri y y y)))) (tie_meet (tie_N12_y u z y y) (tie_refl (tri (tri u z y) y y)))) (tie_refl y)))) (tie_refl (tri (tri (tri w u z) y y) y y))))) (tie_refl y) (tie_refl y))) (tie_refl (tri (tri (tri (tri w u y) y y) y y) y z))) (tie_refl (tri (tri (tri (tri w u z) y y) y y) y y))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong h (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl z)) (tie_refl (tri (tri (tri (tri w u y) y y) y y) y z))) (tie_meet (tie_meet (tie_meet (clauseB_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w' v y) y y)) (tie_refl (tri (tri (tri (tri w' v y) y y) x y) y y))) (tie_refl (tri (tri (tri (tri w' v y) y y) y y) y z))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet
  (tie_N12_y (tri w' v y) y x y) (tie_refl (tri (tri (tri w' v y) y y) x y))) (tie_refl (tri (tri w' v y) (tri y y x) y))) (tie_refl (tri (tri (tri w' v y) y y) x y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w' v (tri y y x) y) (tie_refl (tri (tri w' v y) (tri y y x) y))) (tie_refl (tri w' (tri v y (tri y y x)) y))) (tie_refl (tri (tri w' v y) (tri y y x) y))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet (tie_N23_y v y y x) (tie_refl (tri v (tri y y y) x))) (tie_refl (tri v y (tri y y x)))) (tie_meet (tie_N12_y v y y x) (tie_refl (tri (tri v y y) y x)))) (tie_refl y)))) (tie_refl (tri (tri (tri w' v y) y y) x y))) (tie_meet (tie_meet (tie_cong (tie_refl w') (tie_meet (clauseB_zy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v z y) y y))) (tie_refl y)) (tie_refl (tri w' (tri (tri v y y) y x) y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y (tri w' v z) y y y) (tie_refl (tri (tri (tri w' v z) y y) y y))) (tie_refl (tri (tri w' v z) (tri y y y) y))) (tie_refl (tri (tri (tri w' v z) y y) y y))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w' v (tri y y y) y) (tie_refl (tri (tri w' v z) (tri y y y) y))) (tie_refl (tri w' (tri v z (tri y y y)) y))) (tie_refl (tri (tri w' v z) (tri y y y) y))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet
  (tie_N23_y v z y y) (tie_refl (tri v (tri z y y) y))) (tie_refl (tri v z (tri y y y)))) (tie_meet (tie_N12_y v z y y) (tie_refl (tri (tri v z y) y y)))) (tie_refl y)))) (tie_refl (tri (tri (tri w' v z) y y) y y))))) (tie_refl y) (tie_refl y))))))))

/-- the last letter cancels: a tie of two words that end with `z` holds with `x` in its place (`swapF_z_x` read at the reversed act) -/
theorem swapB_z_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri w u z) (tri w' v z)) :
    R (tri w u x) (tri w' v x) :=
  (tie_pbB_z (tie_pbB_z (tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w u z) z z)) (tie_refl (tri (tri (tri (tri w u z) z z) y z) z z))) (tie_refl (tri (tri (tri (tri w u z) z z) z z) z x))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri w u z) z y z) (tie_refl (tri (tri (tri w u z) z z) y z))) (tie_refl (tri (tri w u z) (tri z z y) z))) (tie_refl (tri (tri (tri w u z) z z) y z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w u (tri z z y) z) (tie_refl (tri (tri w u z) (tri z z y) z))) (tie_refl (tri w (tri u z (tri z z y)) z))) (tie_refl (tri (tri w u z) (tri z z y) z))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_z u z z y) (tie_refl (tri u (tri z z z) y))) (tie_refl (tri u z (tri z z y)))) (tie_meet (tie_N12_z u z z y) (tie_refl (tri (tri u z z) z y)))) (tie_refl z)))) (tie_refl (tri (tri (tri w u z) z z) y z))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u x z) z z))) (tie_refl z)) (tie_refl (tri w
  (tri (tri u z z) z y) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri w u x) z z z) (tie_refl (tri (tri (tri w u x) z z) z z))) (tie_refl (tri (tri w u x) (tri z z z) z))) (tie_refl (tri (tri (tri w u x) z z) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w u (tri z z z) z) (tie_refl (tri (tri w u x) (tri z z z) z))) (tie_refl (tri w (tri u x (tri z z z)) z))) (tie_refl (tri (tri w u x) (tri z z z) z))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_z u x z z) (tie_refl (tri u (tri x z z) z))) (tie_refl (tri u x (tri z z z)))) (tie_meet (tie_N12_z u x z z) (tie_refl (tri (tri u x z) z z)))) (tie_refl z)))) (tie_refl (tri (tri (tri w u x) z z) z z))))) (tie_refl z) (tie_refl z))) (tie_refl (tri (tri (tri (tri w u z) z z) z z) z x))) (tie_refl (tri (tri (tri (tri w u x) z z) z z) z z))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong h (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl x)) (tie_refl (tri (tri (tri (tri w u z) z z) z z) z x))) (tie_meet (tie_meet (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w' v z) z z)) (tie_refl (tri (tri (tri (tri w' v z) z z) y z) z z))) (tie_refl (tri (tri (tri (tri w' v z) z z) z z) z x))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet
  (tie_N12_z (tri w' v z) z y z) (tie_refl (tri (tri (tri w' v z) z z) y z))) (tie_refl (tri (tri w' v z) (tri z z y) z))) (tie_refl (tri (tri (tri w' v z) z z) y z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w' v (tri z z y) z) (tie_refl (tri (tri w' v z) (tri z z y) z))) (tie_refl (tri w' (tri v z (tri z z y)) z))) (tie_refl (tri (tri w' v z) (tri z z y) z))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet (tie_N23_z v z z y) (tie_refl (tri v (tri z z z) y))) (tie_refl (tri v z (tri z z y)))) (tie_meet (tie_N12_z v z z y) (tie_refl (tri (tri v z z) z y)))) (tie_refl z)))) (tie_refl (tri (tri (tri w' v z) z z) y z))) (tie_meet (tie_meet (tie_cong (tie_refl w') (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v x z) z z))) (tie_refl z)) (tie_refl (tri w' (tri (tri v z z) z y) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri w' v x) z z z) (tie_refl (tri (tri (tri w' v x) z z) z z))) (tie_refl (tri (tri w' v x) (tri z z z) z))) (tie_refl (tri (tri (tri w' v x) z z) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x w' v (tri z z z) z) (tie_refl (tri (tri w' v x) (tri z z z) z))) (tie_refl (tri w' (tri v x (tri z z z)) z))) (tie_refl (tri (tri w' v x) (tri z z z) z))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet
  (tie_N23_z v x z z) (tie_refl (tri v (tri x z z) z))) (tie_refl (tri v x (tri z z z)))) (tie_meet (tie_N12_z v x z z) (tie_refl (tri (tri v x z) z z)))) (tie_refl z)))) (tie_refl (tri (tri (tri w' v x) z z) z z))))) (tie_refl z) (tie_refl z))))))))

/-- the last letter cancels: a tie of two words that end with `z` holds with `y` in its place (`swapF_z_y` read at the reversed act) -/
theorem swapB_z_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v w w' : Word} (h : R (tri w u z) (tri w' v z)) :
    R (tri w u y) (tri w' v y) :=
  (tie_pbB_z (tie_pbB_z (tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w u z) z z)) (tie_refl (tri (tri (tri (tri w u z) z z) x z) z z))) (tie_refl (tri (tri (tri (tri w u z) z z) z z) z y))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri w u z) z x z) (tie_refl (tri (tri (tri w u z) z z) x z))) (tie_refl (tri (tri w u z) (tri z z x) z))) (tie_refl (tri (tri (tri w u z) z z) x z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w u (tri z z x) z) (tie_refl (tri (tri w u z) (tri z z x) z))) (tie_refl (tri w (tri u z (tri z z x)) z))) (tie_refl (tri (tri w u z) (tri z z x) z))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_z u z z x) (tie_refl (tri u (tri z z z) x))) (tie_refl (tri u z (tri z z x)))) (tie_meet (tie_N12_z u z z x) (tie_refl (tri (tri u z z) z x)))) (tie_refl z)))) (tie_refl (tri (tri (tri w u z) z z) x z))) (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z u) (tie_refl (tri (tri u y z) z z))) (tie_refl z)) (tie_refl (tri w
  (tri (tri u z z) z x) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri w u y) z z z) (tie_refl (tri (tri (tri w u y) z z) z z))) (tie_refl (tri (tri w u y) (tri z z z) z))) (tie_refl (tri (tri (tri w u y) z z) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w u (tri z z z) z) (tie_refl (tri (tri w u y) (tri z z z) z))) (tie_refl (tri w (tri u y (tri z z z)) z))) (tie_refl (tri (tri w u y) (tri z z z) z))) (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_meet (tie_N23_z u y z z) (tie_refl (tri u (tri y z z) z))) (tie_refl (tri u y (tri z z z)))) (tie_meet (tie_N12_z u y z z) (tie_refl (tri (tri u y z) z z)))) (tie_refl z)))) (tie_refl (tri (tri (tri w u y) z z) z z))))) (tie_refl z) (tie_refl z))) (tie_refl (tri (tri (tri (tri w u z) z z) z z) z y))) (tie_refl (tri (tri (tri (tri w u y) z z) z z) z z))) (tie_meet (tie_meet (tie_cong (tie_cong (tie_cong h (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl y)) (tie_refl (tri (tri (tri (tri w u z) z z) z z) z y))) (tie_meet (tie_meet (tie_meet (clauseB_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tri (tri w' v z) z z)) (tie_refl (tri (tri (tri (tri w' v z) z z) x z) z z))) (tie_refl (tri (tri (tri (tri w' v z) z z) z z) z y))) (tie_cong (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet
  (tie_N12_z (tri w' v z) z x z) (tie_refl (tri (tri (tri w' v z) z z) x z))) (tie_refl (tri (tri w' v z) (tri z z x) z))) (tie_refl (tri (tri (tri w' v z) z z) x z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z w' v (tri z z x) z) (tie_refl (tri (tri w' v z) (tri z z x) z))) (tie_refl (tri w' (tri v z (tri z z x)) z))) (tie_refl (tri (tri w' v z) (tri z z x) z))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet (tie_N23_z v z z x) (tie_refl (tri v (tri z z z) x))) (tie_refl (tri v z (tri z z x)))) (tie_meet (tie_N12_z v z z x) (tie_refl (tri (tri v z z) z x)))) (tie_refl z)))) (tie_refl (tri (tri (tri w' v z) z z) x z))) (tie_meet (tie_meet (tie_cong (tie_refl w') (tie_meet (clauseB_yz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z v) (tie_refl (tri (tri v y z) z z))) (tie_refl z)) (tie_refl (tri w' (tri (tri v z z) z x) z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z (tri w' v y) z z z) (tie_refl (tri (tri (tri w' v y) z z) z z))) (tie_refl (tri (tri w' v y) (tri z z z) z))) (tie_refl (tri (tri (tri w' v y) z z) z z))) (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y w' v (tri z z z) z) (tie_refl (tri (tri w' v y) (tri z z z) z))) (tie_refl (tri w' (tri v y (tri z z z)) z))) (tie_refl (tri (tri w' v y) (tri z z z) z))) (tie_cong (tie_refl w') (tie_meet (tie_meet (tie_meet
  (tie_N23_z v y z z) (tie_refl (tri v (tri y z z) z))) (tie_refl (tri v y (tri z z z)))) (tie_meet (tie_N12_z v y z z) (tie_refl (tri (tri v y z) z z)))) (tie_refl z)))) (tie_refl (tri (tri (tri w' v y) z z) z z))))) (tie_refl z) (tie_refl z))))))))

/-- a common merged pair cancels in front: `[mu(x) mu(x) u] ~ [mu(x) mu(x) v]` gives `u ~ v` -/
theorem mergeF_x_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri x x z) (tri x x z) u) (tri (tri x x z) (tri x x z) v)) :
    R u v :=
  (pull2F_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2F_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z x x (tri x x z) u) (tie_refl (tri (tri x x z) (tri x x z) u))) (tie_meet (tie_meet (tie_N23_z x x (tri x x z) u) (tie_refl (tri x (tri x z (tri x x z)) u))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x z x z u)))) (tie_refl (tri (tri x x z) (tri x x z) u))) (tie_refl (tri x x (tri z x (tri x z u))))) (tie_meet (tie_meet h (tie_refl (tri (tri x x z) (tri x x z) u))) (tie_meet (tie_meet (tie_N12_z x x (tri x x z) v) (tie_refl (tri (tri x x z) (tri x x z) v))) (tie_meet (tie_meet (tie_N23_z x x (tri x x z) v) (tie_refl (tri x (tri x z (tri x x z)) v))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x z x z v)))))))))

/-- a common merged pair cancels behind: `[u mu(x) mu(x)] ~ [v mu(x) mu(x)]` gives `u ~ v` -/
theorem mergeB_x_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri x x z) (tri x x z)) (tri v (tri x x z) (tri x x z))) :
    R u v :=
  (tie_pbB_x (pull2B_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2B_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x u x z (tri x x z)) (tie_refl (tri (tri u x x) z (tri x x z)))) (tie_refl (tri u (tri x x z) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N23_x (tri u x x) z x z) (tie_refl (tri (tri u x x) (tri z x x) z))) (tie_refl (tri (tri u x x) z (tri x x z)))) (tie_meet (tie_N12_x (tri u x x) z x z) (tie_refl (tri (tri (tri u x x) z x) x z))))) (tie_refl (tri u (tri x x z) (tri x x z)))) (tie_refl (tri (tri (tri u x x) z x) x z))) (tie_meet (tie_meet h (tie_refl (tri u (tri x x z) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N12_x v x z (tri x x z)) (tie_refl (tri (tri v x x) z (tri x x z)))) (tie_refl (tri v (tri x x z) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N23_x (tri v x x) z x z) (tie_refl (tri (tri v x x) (tri z x x) z))) (tie_refl (tri (tri v x x) z (tri x x z)))) (tie_meet (tie_N12_x (tri v x x) z x z) (tie_refl (tri (tri (tri v x x) z x) x z))))))))))

/-- a common merged pair cancels in front: `[mu(x) mu(y) u] ~ [mu(x) mu(y) v]` gives `u ~ v` -/
theorem mergeF_x_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri x x z) (tri y y x) u) (tri (tri x x z) (tri y y x) v)) :
    R u v :=
  (pull2F_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2F_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z x x (tri y y x) u) (tie_refl (tri (tri x x z) (tri y y x) u))) (tie_meet (tie_meet (tie_N23_z x x (tri y y x) u) (tie_refl (tri x (tri x z (tri y y x)) u))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y z y x u)))) (tie_refl (tri (tri x x z) (tri y y x) u))) (tie_refl (tri x x (tri z y (tri y x u))))) (tie_meet (tie_meet h (tie_refl (tri (tri x x z) (tri y y x) u))) (tie_meet (tie_meet (tie_N12_z x x (tri y y x) v) (tie_refl (tri (tri x x z) (tri y y x) v))) (tie_meet (tie_meet (tie_N23_z x x (tri y y x) v) (tie_refl (tri x (tri x z (tri y y x)) v))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y z y x v)))))))))

/-- a common merged pair cancels behind: `[u mu(x) mu(y)] ~ [v mu(x) mu(y)]` gives `u ~ v` -/
theorem mergeB_x_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri x x z) (tri y y x)) (tri v (tri x x z) (tri y y x))) :
    R u v :=
  (tie_pbB_x (pull2B_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2B_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x u x z (tri y y x)) (tie_refl (tri (tri u x x) z (tri y y x)))) (tie_refl (tri u (tri x x z) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N23_y (tri u x x) z y x) (tie_refl (tri (tri u x x) (tri z y y) x))) (tie_refl (tri (tri u x x) z (tri y y x)))) (tie_meet (tie_N12_y (tri u x x) z y x) (tie_refl (tri (tri (tri u x x) z y) y x))))) (tie_refl (tri u (tri x x z) (tri y y x)))) (tie_refl (tri (tri (tri u x x) z y) y x))) (tie_meet (tie_meet h (tie_refl (tri u (tri x x z) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N12_x v x z (tri y y x)) (tie_refl (tri (tri v x x) z (tri y y x)))) (tie_refl (tri v (tri x x z) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N23_y (tri v x x) z y x) (tie_refl (tri (tri v x x) (tri z y y) x))) (tie_refl (tri (tri v x x) z (tri y y x)))) (tie_meet (tie_N12_y (tri v x x) z y x) (tie_refl (tri (tri (tri v x x) z y) y x))))))))))

/-- a common merged pair cancels in front: `[mu(x) mu(z) u] ~ [mu(x) mu(z) v]` gives `u ~ v` -/
theorem mergeF_x_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri x x z) (tri z z y) u) (tri (tri x x z) (tri z z y) v)) :
    R u v :=
  (pull2F_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_z (tie_pbF_x (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z x x (tri z z y) u) (tie_refl (tri (tri x x z) (tri z z y) u))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) u) (tie_refl (tri x (tri x z (tri z z y)) u))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z y u)))) (tie_refl (tri (tri x x z) (tri z z y) u))) (tie_refl (tri x x (tri z z (tri z y u))))) (tie_meet (tie_meet h (tie_refl (tri (tri x x z) (tri z z y) u))) (tie_meet (tie_meet (tie_N12_z x x (tri z z y) v) (tie_refl (tri (tri x x z) (tri z z y) v))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) v) (tie_refl (tri x (tri x z (tri z z y)) v))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z y v)))))))))

/-- a common merged pair cancels behind: `[u mu(x) mu(z)] ~ [v mu(x) mu(z)]` gives `u ~ v` -/
theorem mergeB_x_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri x x z) (tri z z y)) (tri v (tri x x z) (tri z z y))) :
    R u v :=
  (tie_pbB_x (tie_pbB_z (pull2B_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x u x z (tri z z y)) (tie_refl (tri (tri u x x) z (tri z z y)))) (tie_refl (tri u (tri x x z) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N23_z (tri u x x) z z y) (tie_refl (tri (tri u x x) (tri z z z) y))) (tie_refl (tri (tri u x x) z (tri z z y)))) (tie_meet (tie_N12_z (tri u x x) z z y) (tie_refl (tri (tri (tri u x x) z z) z y))))) (tie_refl (tri u (tri x x z) (tri z z y)))) (tie_refl (tri (tri (tri u x x) z z) z y))) (tie_meet (tie_meet h (tie_refl (tri u (tri x x z) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N12_x v x z (tri z z y)) (tie_refl (tri (tri v x x) z (tri z z y)))) (tie_refl (tri v (tri x x z) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N23_z (tri v x x) z z y) (tie_refl (tri (tri v x x) (tri z z z) y))) (tie_refl (tri (tri v x x) z (tri z z y)))) (tie_meet (tie_N12_z (tri v x x) z z y) (tie_refl (tri (tri (tri v x x) z z) z y))))))))))

/-- a common merged pair cancels in front: `[mu(y) mu(x) u] ~ [mu(y) mu(x) v]` gives `u ~ v` -/
theorem mergeF_y_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri y y x) (tri x x z) u) (tri (tri y y x) (tri x x z) v)) :
    R u v :=
  (pull2F_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_x (tie_pbF_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x y y (tri x x z) u) (tie_refl (tri (tri y y x) (tri x x z) u))) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) u) (tie_refl (tri y (tri y x (tri x x z)) u))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z u)))) (tie_refl (tri (tri y y x) (tri x x z) u))) (tie_refl (tri y y (tri x x (tri x z u))))) (tie_meet (tie_meet h (tie_refl (tri (tri y y x) (tri x x z) u))) (tie_meet (tie_meet (tie_N12_x y y (tri x x z) v) (tie_refl (tri (tri y y x) (tri x x z) v))) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) v) (tie_refl (tri y (tri y x (tri x x z)) v))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z v)))))))))

/-- a common merged pair cancels behind: `[u mu(y) mu(x)] ~ [v mu(y) mu(x)]` gives `u ~ v` -/
theorem mergeB_y_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri y y x) (tri x x z)) (tri v (tri y y x) (tri x x z))) :
    R u v :=
  (tie_pbB_y (tie_pbB_x (pull2B_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y u y x (tri x x z)) (tie_refl (tri (tri u y y) x (tri x x z)))) (tie_refl (tri u (tri y y x) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N23_x (tri u y y) x x z) (tie_refl (tri (tri u y y) (tri x x x) z))) (tie_refl (tri (tri u y y) x (tri x x z)))) (tie_meet (tie_N12_x (tri u y y) x x z) (tie_refl (tri (tri (tri u y y) x x) x z))))) (tie_refl (tri u (tri y y x) (tri x x z)))) (tie_refl (tri (tri (tri u y y) x x) x z))) (tie_meet (tie_meet h (tie_refl (tri u (tri y y x) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N12_y v y x (tri x x z)) (tie_refl (tri (tri v y y) x (tri x x z)))) (tie_refl (tri v (tri y y x) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N23_x (tri v y y) x x z) (tie_refl (tri (tri v y y) (tri x x x) z))) (tie_refl (tri (tri v y y) x (tri x x z)))) (tie_meet (tie_N12_x (tri v y y) x x z) (tie_refl (tri (tri (tri v y y) x x) x z))))))))))

/-- a common merged pair cancels in front: `[mu(y) mu(y) u] ~ [mu(y) mu(y) v]` gives `u ~ v` -/
theorem mergeF_y_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri y y x) (tri y y x) u) (tri (tri y y x) (tri y y x) v)) :
    R u v :=
  (pull2F_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2F_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x y y (tri y y x) u) (tie_refl (tri (tri y y x) (tri y y x) u))) (tie_meet (tie_meet (tie_N23_x y y (tri y y x) u) (tie_refl (tri y (tri y x (tri y y x)) u))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_y x y x u)))) (tie_refl (tri (tri y y x) (tri y y x) u))) (tie_refl (tri y y (tri x y (tri y x u))))) (tie_meet (tie_meet h (tie_refl (tri (tri y y x) (tri y y x) u))) (tie_meet (tie_meet (tie_N12_x y y (tri y y x) v) (tie_refl (tri (tri y y x) (tri y y x) v))) (tie_meet (tie_meet (tie_N23_x y y (tri y y x) v) (tie_refl (tri y (tri y x (tri y y x)) v))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_y x y x v)))))))))

/-- a common merged pair cancels behind: `[u mu(y) mu(y)] ~ [v mu(y) mu(y)]` gives `u ~ v` -/
theorem mergeB_y_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri y y x) (tri y y x)) (tri v (tri y y x) (tri y y x))) :
    R u v :=
  (tie_pbB_y (pull2B_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2B_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y u y x (tri y y x)) (tie_refl (tri (tri u y y) x (tri y y x)))) (tie_refl (tri u (tri y y x) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N23_y (tri u y y) x y x) (tie_refl (tri (tri u y y) (tri x y y) x))) (tie_refl (tri (tri u y y) x (tri y y x)))) (tie_meet (tie_N12_y (tri u y y) x y x) (tie_refl (tri (tri (tri u y y) x y) y x))))) (tie_refl (tri u (tri y y x) (tri y y x)))) (tie_refl (tri (tri (tri u y y) x y) y x))) (tie_meet (tie_meet h (tie_refl (tri u (tri y y x) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N12_y v y x (tri y y x)) (tie_refl (tri (tri v y y) x (tri y y x)))) (tie_refl (tri v (tri y y x) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N23_y (tri v y y) x y x) (tie_refl (tri (tri v y y) (tri x y y) x))) (tie_refl (tri (tri v y y) x (tri y y x)))) (tie_meet (tie_N12_y (tri v y y) x y x) (tie_refl (tri (tri (tri v y y) x y) y x))))))))))

/-- a common merged pair cancels in front: `[mu(y) mu(z) u] ~ [mu(y) mu(z) v]` gives `u ~ v` -/
theorem mergeF_y_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri y y x) (tri z z y) u) (tri (tri y y x) (tri z z y) v)) :
    R u v :=
  (pull2F_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2F_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_y (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_x y y (tri z z y) u) (tie_refl (tri (tri y y x) (tri z z y) u))) (tie_meet (tie_meet (tie_N23_x y y (tri z z y) u) (tie_refl (tri y (tri y x (tri z z y)) u))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z x z y u)))) (tie_refl (tri (tri y y x) (tri z z y) u))) (tie_refl (tri y y (tri x z (tri z y u))))) (tie_meet (tie_meet h (tie_refl (tri (tri y y x) (tri z z y) u))) (tie_meet (tie_meet (tie_N12_x y y (tri z z y) v) (tie_refl (tri (tri y y x) (tri z z y) v))) (tie_meet (tie_meet (tie_N23_x y y (tri z z y) v) (tie_refl (tri y (tri y x (tri z z y)) v))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z x z y v)))))))))

/-- a common merged pair cancels behind: `[u mu(y) mu(z)] ~ [v mu(y) mu(z)]` gives `u ~ v` -/
theorem mergeB_y_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri y y x) (tri z z y)) (tri v (tri y y x) (tri z z y))) :
    R u v :=
  (tie_pbB_y (pull2B_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2B_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y u y x (tri z z y)) (tie_refl (tri (tri u y y) x (tri z z y)))) (tie_refl (tri u (tri y y x) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N23_z (tri u y y) x z y) (tie_refl (tri (tri u y y) (tri x z z) y))) (tie_refl (tri (tri u y y) x (tri z z y)))) (tie_meet (tie_N12_z (tri u y y) x z y) (tie_refl (tri (tri (tri u y y) x z) z y))))) (tie_refl (tri u (tri y y x) (tri z z y)))) (tie_refl (tri (tri (tri u y y) x z) z y))) (tie_meet (tie_meet h (tie_refl (tri u (tri y y x) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N12_y v y x (tri z z y)) (tie_refl (tri (tri v y y) x (tri z z y)))) (tie_refl (tri v (tri y y x) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N23_z (tri v y y) x z y) (tie_refl (tri (tri v y y) (tri x z z) y))) (tie_refl (tri (tri v y y) x (tri z z y)))) (tie_meet (tie_N12_z (tri v y y) x z y) (tie_refl (tri (tri (tri v y y) x z) z y))))))))))

/-- a common merged pair cancels in front: `[mu(z) mu(x) u] ~ [mu(z) mu(x) v]` gives `u ~ v` -/
theorem mergeF_z_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri z z y) (tri x x z) u) (tri (tri z z y) (tri x x z) v)) :
    R u v :=
  (pull2F_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2F_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y z z (tri x x z) u) (tie_refl (tri (tri z z y) (tri x x z) u))) (tie_meet (tie_meet (tie_N23_y z z (tri x x z) u) (tie_refl (tri z (tri z y (tri x x z)) u))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x y x z u)))) (tie_refl (tri (tri z z y) (tri x x z) u))) (tie_refl (tri z z (tri y x (tri x z u))))) (tie_meet (tie_meet h (tie_refl (tri (tri z z y) (tri x x z) u))) (tie_meet (tie_meet (tie_N12_y z z (tri x x z) v) (tie_refl (tri (tri z z y) (tri x x z) v))) (tie_meet (tie_meet (tie_N23_y z z (tri x x z) v) (tie_refl (tri z (tri z y (tri x x z)) v))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x y x z v)))))))))

/-- a common merged pair cancels behind: `[u mu(z) mu(x)] ~ [v mu(z) mu(x)]` gives `u ~ v` -/
theorem mergeB_z_x (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri z z y) (tri x x z)) (tri v (tri z z y) (tri x x z))) :
    R u v :=
  (tie_pbB_z (pull2B_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2B_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z u z y (tri x x z)) (tie_refl (tri (tri u z z) y (tri x x z)))) (tie_refl (tri u (tri z z y) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N23_x (tri u z z) y x z) (tie_refl (tri (tri u z z) (tri y x x) z))) (tie_refl (tri (tri u z z) y (tri x x z)))) (tie_meet (tie_N12_x (tri u z z) y x z) (tie_refl (tri (tri (tri u z z) y x) x z))))) (tie_refl (tri u (tri z z y) (tri x x z)))) (tie_refl (tri (tri (tri u z z) y x) x z))) (tie_meet (tie_meet h (tie_refl (tri u (tri z z y) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N12_z v z y (tri x x z)) (tie_refl (tri (tri v z z) y (tri x x z)))) (tie_refl (tri v (tri z z y) (tri x x z)))) (tie_meet (tie_meet (tie_meet (tie_N23_x (tri v z z) y x z) (tie_refl (tri (tri v z z) (tri y x x) z))) (tie_refl (tri (tri v z z) y (tri x x z)))) (tie_meet (tie_N12_x (tri v z z) y x z) (tie_refl (tri (tri (tri v z z) y x) x z))))))))))

/-- a common merged pair cancels in front: `[mu(z) mu(y) u] ~ [mu(z) mu(y) v]` gives `u ~ v` -/
theorem mergeF_z_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri z z y) (tri y y x) u) (tri (tri z z y) (tri y y x) v)) :
    R u v :=
  (pull2F_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_y (tie_pbF_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y z z (tri y y x) u) (tie_refl (tri (tri z z y) (tri y y x) u))) (tie_meet (tie_meet (tie_N23_y z z (tri y y x) u) (tie_refl (tri z (tri z y (tri y y x)) u))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y y y x u)))) (tie_refl (tri (tri z z y) (tri y y x) u))) (tie_refl (tri z z (tri y y (tri y x u))))) (tie_meet (tie_meet h (tie_refl (tri (tri z z y) (tri y y x) u))) (tie_meet (tie_meet (tie_N12_y z z (tri y y x) v) (tie_refl (tri (tri z z y) (tri y y x) v))) (tie_meet (tie_meet (tie_N23_y z z (tri y y x) v) (tie_refl (tri z (tri z y (tri y y x)) v))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y y y x v)))))))))

/-- a common merged pair cancels behind: `[u mu(z) mu(y)] ~ [v mu(z) mu(y)]` gives `u ~ v` -/
theorem mergeB_z_y (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri z z y) (tri y y x)) (tri v (tri z z y) (tri y y x))) :
    R u v :=
  (tie_pbB_z (tie_pbB_y (pull2B_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z u z y (tri y y x)) (tie_refl (tri (tri u z z) y (tri y y x)))) (tie_refl (tri u (tri z z y) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N23_y (tri u z z) y y x) (tie_refl (tri (tri u z z) (tri y y y) x))) (tie_refl (tri (tri u z z) y (tri y y x)))) (tie_meet (tie_N12_y (tri u z z) y y x) (tie_refl (tri (tri (tri u z z) y y) y x))))) (tie_refl (tri u (tri z z y) (tri y y x)))) (tie_refl (tri (tri (tri u z z) y y) y x))) (tie_meet (tie_meet h (tie_refl (tri u (tri z z y) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N12_z v z y (tri y y x)) (tie_refl (tri (tri v z z) y (tri y y x)))) (tie_refl (tri v (tri z z y) (tri y y x)))) (tie_meet (tie_meet (tie_meet (tie_N23_y (tri v z z) y y x) (tie_refl (tri (tri v z z) (tri y y y) x))) (tie_refl (tri (tri v z z) y (tri y y x)))) (tie_meet (tie_N12_y (tri v z z) y y x) (tie_refl (tri (tri (tri v z z) y y) y x))))))))))

/-- a common merged pair cancels in front: `[mu(z) mu(z) u] ~ [mu(z) mu(z) v]` gives `u ~ v` -/
theorem mergeF_z_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri (tri z z y) (tri z z y) u) (tri (tri z z y) (tri z z y) v)) :
    R u v :=
  (pull2F_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2F_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_pbF_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_y z z (tri z z y) u) (tie_refl (tri (tri z z y) (tri z z y) u))) (tie_meet (tie_meet (tie_N23_y z z (tri z z y) u) (tie_refl (tri z (tri z y (tri z z y)) u))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_z y z y u)))) (tie_refl (tri (tri z z y) (tri z z y) u))) (tie_refl (tri z z (tri y z (tri z y u))))) (tie_meet (tie_meet h (tie_refl (tri (tri z z y) (tri z z y) u))) (tie_meet (tie_meet (tie_N12_y z z (tri z z y) v) (tie_refl (tri (tri z z y) (tri z z y) v))) (tie_meet (tie_meet (tie_N23_y z z (tri z z y) v) (tie_refl (tri z (tri z y (tri z z y)) v))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_z y z y v)))))))))

/-- a common merged pair cancels behind: `[u mu(z) mu(z)] ~ [v mu(z) mu(z)]` gives `u ~ v` -/
theorem mergeB_z_z (tie_refl : ∀ (w : Word), R w w)
    (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
    (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
    (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
    (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
    (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
    (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
    (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
    (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
    (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
    (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
    (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
    (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
    (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
    (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
    (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
    (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
    (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
    (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
    (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
    (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)
    {u v : Word} (h : R (tri u (tri z z y) (tri z z y)) (tri v (tri z z y) (tri z z y))) :
    R u v :=
  (tie_pbB_z (pull2B_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (pull2B_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_meet (tie_N12_z u z y (tri z z y)) (tie_refl (tri (tri u z z) y (tri z z y)))) (tie_refl (tri u (tri z z y) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N23_z (tri u z z) y z y) (tie_refl (tri (tri u z z) (tri y z z) y))) (tie_refl (tri (tri u z z) y (tri z z y)))) (tie_meet (tie_N12_z (tri u z z) y z y) (tie_refl (tri (tri (tri u z z) y z) z y))))) (tie_refl (tri u (tri z z y) (tri z z y)))) (tie_refl (tri (tri (tri u z z) y z) z y))) (tie_meet (tie_meet h (tie_refl (tri u (tri z z y) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N12_z v z y (tri z z y)) (tie_refl (tri (tri v z z) y (tri z z y)))) (tie_refl (tri v (tri z z y) (tri z z y)))) (tie_meet (tie_meet (tie_meet (tie_N23_z (tri v z z) y z y) (tie_refl (tri (tri v z z) (tri y z z) y))) (tie_refl (tri (tri v z z) y (tri z z y)))) (tie_meet (tie_N12_z (tri v z z) y z y) (tie_refl (tri (tri (tri v z z) y z) z y))))))))))

end CubeCancel
end Tristar3

#print axioms Tristar3.CubeCancel.clauseB_yx
#print axioms Tristar3.CubeCancel.clauseB_zx
#print axioms Tristar3.CubeCancel.clauseB_xy
#print axioms Tristar3.CubeCancel.clauseB_zy
#print axioms Tristar3.CubeCancel.clauseB_xz
#print axioms Tristar3.CubeCancel.clauseB_yz
#print axioms Tristar3.CubeCancel.pull2F_x_y
#print axioms Tristar3.CubeCancel.pull2F_x_z
#print axioms Tristar3.CubeCancel.pull2F_y_x
#print axioms Tristar3.CubeCancel.pull2F_y_z
#print axioms Tristar3.CubeCancel.pull2F_z_x
#print axioms Tristar3.CubeCancel.pull2F_z_y
#print axioms Tristar3.CubeCancel.swapF_x_y
#print axioms Tristar3.CubeCancel.swapF_x_z
#print axioms Tristar3.CubeCancel.swapF_y_x
#print axioms Tristar3.CubeCancel.swapF_y_z
#print axioms Tristar3.CubeCancel.swapF_z_x
#print axioms Tristar3.CubeCancel.swapF_z_y
#print axioms Tristar3.CubeCancel.pull2B_y_x
#print axioms Tristar3.CubeCancel.pull2B_z_x
#print axioms Tristar3.CubeCancel.pull2B_x_y
#print axioms Tristar3.CubeCancel.pull2B_z_y
#print axioms Tristar3.CubeCancel.pull2B_x_z
#print axioms Tristar3.CubeCancel.pull2B_y_z
#print axioms Tristar3.CubeCancel.swapB_x_y
#print axioms Tristar3.CubeCancel.swapB_x_z
#print axioms Tristar3.CubeCancel.swapB_y_x
#print axioms Tristar3.CubeCancel.swapB_y_z
#print axioms Tristar3.CubeCancel.swapB_z_x
#print axioms Tristar3.CubeCancel.swapB_z_y
#print axioms Tristar3.CubeCancel.mergeF_x_x
#print axioms Tristar3.CubeCancel.mergeB_x_x
#print axioms Tristar3.CubeCancel.mergeF_x_y
#print axioms Tristar3.CubeCancel.mergeB_x_y
#print axioms Tristar3.CubeCancel.mergeF_x_z
#print axioms Tristar3.CubeCancel.mergeB_x_z
#print axioms Tristar3.CubeCancel.mergeF_y_x
#print axioms Tristar3.CubeCancel.mergeB_y_x
#print axioms Tristar3.CubeCancel.mergeF_y_y
#print axioms Tristar3.CubeCancel.mergeB_y_y
#print axioms Tristar3.CubeCancel.mergeF_y_z
#print axioms Tristar3.CubeCancel.mergeB_y_z
#print axioms Tristar3.CubeCancel.mergeF_z_x
#print axioms Tristar3.CubeCancel.mergeB_z_x
#print axioms Tristar3.CubeCancel.mergeF_z_y
#print axioms Tristar3.CubeCancel.mergeB_z_y
#print axioms Tristar3.CubeCancel.mergeF_z_z
#print axioms Tristar3.CubeCancel.mergeB_z_z
