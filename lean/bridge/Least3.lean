module

public import Q6

/-!
# Bridge: the least relation that holds the kernel's rules

**A bridge**: this file is not a kernel file. The kernel names no relation: each of its theorems says that every
relation `R` on words that holds the rules it names ties its pair (`ternary/Prelude3`). This file names one, at the law
the tree is built at (`pull`): `Least x y z u v`, which holds when every relation `R` on words that holds the law's 21
rules at the frame `(x, y, z)` ties `u` and `v`. It is the least such relation. A statement that takes `Least` as a
premise and concludes something else about the words (a count kept, a separation, an invariant, a cancellation, the cut)
reads that leastness: it is elimination, a statement of the model. Each such statement is the bridge's, on `Least` or on
another relation the bridge names, by where it is written. The audit (`axioms/AuditBridge`) refuses a constant of the
bridge whose type binds a relation on words; it reads the types alone, so it does not read a definition's value
(`Least`'s own binds every relation) nor a relation valued in `Bool`.

* `Least` and its rules `least_*`, each a rule of the law read at `Least`.
* `least_back`, `least_trans`, `least_push`, `least_lift_*`: the kernel's derived rules, read at `Least`.
* `least_B_*`, `least_SF_*`, `least_SB_*`: the clauses behind every word and the square, theorems of the kernel at this
  law, read at `Least`.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## The least relation -/

/-- the least relation on words that holds the law's rules at the frame `(x, y, z)`: `R u v` for every relation `R`
that holds them -/
def Least (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop),
    (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b d e : Word), R (Word.tri (Word.tri a b x) d e) (Word.tri a (Word.tri b x d) e)) →
    (∀ (a b d e : Word), R (Word.tri (Word.tri a b y) d e) (Word.tri a (Word.tri b y d) e)) →
    (∀ (a b d e : Word), R (Word.tri (Word.tri a b z) d e) (Word.tri a (Word.tri b z d) e)) →
    (∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e))) →
    (∀ (a b d e : Word), R (Word.tri a (Word.tri b y d) e) (Word.tri a b (Word.tri y d e))) →
    (∀ (a b d e : Word), R (Word.tri a (Word.tri b z d) e) (Word.tri a b (Word.tri z d e))) →
    (∀ (w : Word), R (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w))) →
    (∀ (w : Word), R (Word.tri z x (Word.tri x x w)) (Word.tri x x (Word.tri x y w))) →
    (∀ (w : Word), R (Word.tri x y (Word.tri y y w)) (Word.tri y y (Word.tri y z w))) →
    (∀ (w : Word), R (Word.tri z y (Word.tri y y w)) (Word.tri y y (Word.tri y x w))) →
    (∀ (w : Word), R (Word.tri x z (Word.tri z z w)) (Word.tri z z (Word.tri z y w))) →
    (∀ (w : Word), R (Word.tri y z (Word.tri z z w)) (Word.tri z z (Word.tri z x w))) →
    (∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v) →
    (∀ {u v : Word}, R (Word.tri y y u) (Word.tri y y v) → R u v) →
    (∀ {u v : Word}, R (Word.tri z z u) (Word.tri z z v) → R u v) →
    (∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v) →
    (∀ {u v : Word}, R (Word.tri u y y) (Word.tri v y y) → R u v) →
    (∀ {u v : Word}, R (Word.tri u z z) (Word.tri v z z) → R u v) →
    R u v

/-! ## The rules, read at `Least` -/

section
variable {x y z : Word}

theorem least_refl (w : Word) : Least x y z w w :=
  fun _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => r w

theorem least_meet {s a c : Word} (h : Least x y z s a) (k : Least x y z s c) : Least x y z a c :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    m (h R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)
      (k R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

theorem least_cong {u u' c c' v v' : Word} (hu : Least x y z u u') (hc : Least x y z c c')
    (hv : Least x y z v v') : Least x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    g (hu R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)
      (hc R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)
      (hv R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

theorem least_N12_x (a b d e : Word) :
    Least x y z (Word.tri (Word.tri a b x) d e)
      (Word.tri a (Word.tri b x d) e) :=
  fun _ _ _ _ n12x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    n12x a b d e

theorem least_N12_y (a b d e : Word) :
    Least x y z (Word.tri (Word.tri a b y) d e)
      (Word.tri a (Word.tri b y d) e) :=
  fun _ _ _ _ _ n12y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    n12y a b d e

theorem least_N12_z (a b d e : Word) :
    Least x y z (Word.tri (Word.tri a b z) d e)
      (Word.tri a (Word.tri b z d) e) :=
  fun _ _ _ _ _ _ n12z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    n12z a b d e

theorem least_N23_x (a b d e : Word) :
    Least x y z (Word.tri a (Word.tri b x d) e)
      (Word.tri a b (Word.tri x d e)) :=
  fun _ _ _ _ _ _ _ n23x _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    n23x a b d e

theorem least_N23_y (a b d e : Word) :
    Least x y z (Word.tri a (Word.tri b y d) e)
      (Word.tri a b (Word.tri y d e)) :=
  fun _ _ _ _ _ _ _ _ n23y _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    n23y a b d e

theorem least_N23_z (a b d e : Word) :
    Least x y z (Word.tri a (Word.tri b z d) e)
      (Word.tri a b (Word.tri z d e)) :=
  fun _ _ _ _ _ _ _ _ _ n23z _ _ _ _ _ _ _ _ _ _ _ _ =>
    n23z a b d e

theorem least_F_yxxx (w : Word) :
    Least x y z (Word.tri y x (Word.tri x x w))
      (Word.tri x x (Word.tri x z w)) :=
  fun _ _ _ _ _ _ _ _ _ _ fyxxx _ _ _ _ _ _ _ _ _ _ _ =>
    fyxxx w

theorem least_F_zxxx (w : Word) :
    Least x y z (Word.tri z x (Word.tri x x w))
      (Word.tri x x (Word.tri x y w)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ fzxxx _ _ _ _ _ _ _ _ _ _ =>
    fzxxx w

theorem least_F_xyyy (w : Word) :
    Least x y z (Word.tri x y (Word.tri y y w))
      (Word.tri y y (Word.tri y z w)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ fxyyy _ _ _ _ _ _ _ _ _ =>
    fxyyy w

theorem least_F_zyyy (w : Word) :
    Least x y z (Word.tri z y (Word.tri y y w))
      (Word.tri y y (Word.tri y x w)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ fzyyy _ _ _ _ _ _ _ _ =>
    fzyyy w

theorem least_F_xzzz (w : Word) :
    Least x y z (Word.tri x z (Word.tri z z w))
      (Word.tri z z (Word.tri z y w)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ fxzzz _ _ _ _ _ _ _ =>
    fxzzz w

theorem least_F_yzzz (w : Word) :
    Least x y z (Word.tri y z (Word.tri z z w))
      (Word.tri z z (Word.tri z x w)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fyzzz _ _ _ _ _ _ =>
    fyzzz w

theorem least_pbF_x {u v : Word} (h : Least x y z (Word.tri x x u) (Word.tri x x v)) :
    Least x y z u v :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    pbfx (h R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

theorem least_pbF_y {u v : Word} (h : Least x y z (Word.tri y y u) (Word.tri y y v)) :
    Least x y z u v :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    pbfy (h R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

theorem least_pbF_z {u v : Word} (h : Least x y z (Word.tri z z u) (Word.tri z z v)) :
    Least x y z u v :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    pbfz (h R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

theorem least_pbB_x {u v : Word} (h : Least x y z (Word.tri u x x) (Word.tri v x x)) :
    Least x y z u v :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    pbbx (h R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

theorem least_pbB_y {u v : Word} (h : Least x y z (Word.tri u y y) (Word.tri v y y)) :
    Least x y z u v :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    pbby (h R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

theorem least_pbB_z {u v : Word} (h : Least x y z (Word.tri u z z) (Word.tri v z z)) :
    Least x y z u v :=
  fun R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz =>
    pbbz (h R r m g n12x n12y n12z n23x n23y n23z fyxxx fzxxx fxyyy fzyyy fxzzz fyzzz pbfx pbfy pbfz pbbx pbby pbbz)

end

/-! ## The derived rules, read at `Least` -/

section
variable {x y z : Word}

theorem least_back {a b : Word} (h : Least x y z a b) : Least x y z b a := least_meet h (least_refl a)

theorem least_trans {a b c : Word} (h : Least x y z a b) (k : Least x y z b c) : Least x y z a c :=
  least_meet (least_back h) k

/-- congruence in the last place, with the first two kept -/
theorem least_push {a b u v : Word} (h : Least x y z u v) : Least x y z (Word.tri a b u) (Word.tri a b v) :=
  least_cong (least_refl a) (least_refl b) h

/-- the lift at the letter `x`: `[[a b x] d e] ~ [a b [x d e]]` -/
theorem least_lift_x (a b d e : Word) :
    Least x y z (Word.tri (Word.tri a b x) d e) (Word.tri a b (Word.tri x d e)) :=
  least_trans (least_N12_x a b d e) (least_N23_x a b d e)

/-- the lift at the letter `y`: `[[a b y] d e] ~ [a b [y d e]]` -/
theorem least_lift_y (a b d e : Word) :
    Least x y z (Word.tri (Word.tri a b y) d e) (Word.tri a b (Word.tri y d e)) :=
  least_trans (least_N12_y a b d e) (least_N23_y a b d e)

/-- the lift at the letter `z`: `[[a b z] d e] ~ [a b [z d e]]` -/
theorem least_lift_z (a b d e : Word) :
    Least x y z (Word.tri (Word.tri a b z) d e) (Word.tri a b (Word.tri z d e)) :=
  least_trans (least_N12_z a b d e) (least_N23_z a b d e)

end

/-! ## Theorems of the kernel, read at `Least`

The clauses behind every word and the square, rules of the square law, are theorems of the kernel at this law
(`ternary/Q6`): each is read at `Least` by its rules read there. -/

section
variable {x y z : Word}

theorem least_B_yxxx (w : Word) :
    Least x y z (Word.tri (Word.tri w y x) x x)
      (Word.tri (Word.tri w x x) x z) :=
  Tristar3.tie_B_yxxx least_refl least_meet least_cong least_N12_x least_N12_z least_F_yxxx least_pbB_x w

theorem least_B_zxxx (w : Word) :
    Least x y z (Word.tri (Word.tri w z x) x x)
      (Word.tri (Word.tri w x x) x y) :=
  Tristar3.tie_B_zxxx least_refl least_meet least_cong least_N12_x least_N12_y least_F_zxxx least_pbB_x w

theorem least_B_xyyy (w : Word) :
    Least x y z (Word.tri (Word.tri w x y) y y)
      (Word.tri (Word.tri w y y) y z) :=
  Tristar3.tie_B_xyyy least_refl least_meet least_cong least_N12_y least_N12_z least_F_xyyy least_pbB_y w

theorem least_B_zyyy (w : Word) :
    Least x y z (Word.tri (Word.tri w z y) y y)
      (Word.tri (Word.tri w y y) y x) :=
  Tristar3.tie_B_zyyy least_refl least_meet least_cong least_N12_x least_N12_y least_F_zyyy least_pbB_y w

theorem least_B_xzzz (w : Word) :
    Least x y z (Word.tri (Word.tri w x z) z z)
      (Word.tri (Word.tri w z z) z y) :=
  Tristar3.tie_B_xzzz least_refl least_meet least_cong least_N12_y least_N12_z least_F_xzzz least_pbB_z w

theorem least_B_yzzz (w : Word) :
    Least x y z (Word.tri (Word.tri w y z) z z)
      (Word.tri (Word.tri w z z) z x) :=
  Tristar3.tie_B_yzzz least_refl least_meet least_cong least_N12_x least_N12_z least_F_yzzz least_pbB_z w

theorem least_SF_x_y (W : Word) :
    Least x y z (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri y y (Word.tri y y (Word.tri y y W))) :=
  Tristar3.tie_SF_x_y least_refl least_meet least_cong least_N23_x least_N23_y least_N23_z least_F_zxxx least_F_zyyy
    least_F_xzzz least_pbF_z W

theorem least_SF_x_z (W : Word) :
    Least x y z (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri z z (Word.tri z z (Word.tri z z W))) :=
  Tristar3.tie_SF_x_z least_refl least_meet least_cong least_N23_x least_N23_y least_N23_z least_F_yxxx least_F_xyyy
    least_F_yzzz least_pbF_y W

theorem least_SF_y_x (W : Word) :
    Least x y z (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  Tristar3.tie_SF_y_x least_refl least_meet least_cong least_N23_x least_N23_y least_N23_z least_F_zxxx least_F_zyyy
    least_F_xzzz least_pbF_z W

theorem least_SF_y_z (W : Word) :
    Least x y z (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri z z (Word.tri z z (Word.tri z z W))) :=
  Tristar3.tie_SF_y_z least_refl least_meet least_cong least_N23_x least_N23_y least_N23_z least_F_zxxx least_F_xyyy
    least_F_xzzz least_pbF_x W

theorem least_SF_z_x (W : Word) :
    Least x y z (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  Tristar3.tie_SF_z_x least_refl least_meet least_cong least_N23_x least_N23_y least_N23_z least_F_yxxx least_F_xyyy
    least_F_yzzz least_pbF_y W

theorem least_SF_z_y (W : Word) :
    Least x y z (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri y y (Word.tri y y (Word.tri y y W))) :=
  Tristar3.tie_SF_z_y least_refl least_meet least_cong least_N23_x least_N23_y least_N23_z least_F_zxxx least_F_xyyy
    least_F_xzzz least_pbF_x W

theorem least_SB_x_y (W : Word) :
    Least x y z (Word.tri (Word.tri (Word.tri W x x) x x) x x)
      (Word.tri (Word.tri (Word.tri W y y) y y) y y) :=
  Tristar3.tie_SB_x_y least_refl least_meet least_cong least_N12_x least_N12_y least_N12_z least_N23_x least_N23_y
    least_N23_z least_F_yxxx least_F_xyyy least_F_yzzz least_pbB_z W

theorem least_SB_x_z (W : Word) :
    Least x y z (Word.tri (Word.tri (Word.tri W x x) x x) x x)
      (Word.tri (Word.tri (Word.tri W z z) z z) z z) :=
  Tristar3.tie_SB_x_z least_refl least_meet least_cong least_N12_x least_N12_y least_N12_z least_N23_x least_N23_y
    least_N23_z least_F_zxxx least_F_zyyy least_F_xzzz least_pbB_y W

theorem least_SB_y_x (W : Word) :
    Least x y z (Word.tri (Word.tri (Word.tri W y y) y y) y y)
      (Word.tri (Word.tri (Word.tri W x x) x x) x x) :=
  Tristar3.tie_SB_y_x least_refl least_meet least_cong least_N12_x least_N12_y least_N12_z least_N23_x least_N23_y
    least_N23_z least_F_yxxx least_F_xyyy least_F_yzzz least_pbB_z W

theorem least_SB_y_z (W : Word) :
    Least x y z (Word.tri (Word.tri (Word.tri W y y) y y) y y)
      (Word.tri (Word.tri (Word.tri W z z) z z) z z) :=
  Tristar3.tie_SB_y_z least_refl least_meet least_cong least_N12_x least_N12_y least_N12_z least_N23_x least_N23_y
    least_N23_z least_F_yxxx least_F_zyyy least_F_yzzz least_pbB_x W

theorem least_SB_z_x (W : Word) :
    Least x y z (Word.tri (Word.tri (Word.tri W z z) z z) z z)
      (Word.tri (Word.tri (Word.tri W x x) x x) x x) :=
  Tristar3.tie_SB_z_x least_refl least_meet least_cong least_N12_x least_N12_y least_N12_z least_N23_x least_N23_y
    least_N23_z least_F_zxxx least_F_zyyy least_F_xzzz least_pbB_y W

theorem least_SB_z_y (W : Word) :
    Least x y z (Word.tri (Word.tri (Word.tri W z z) z z) z z)
      (Word.tri (Word.tri (Word.tri W y y) y y) y y) :=
  Tristar3.tie_SB_z_y least_refl least_meet least_cong least_N12_x least_N12_y least_N12_z least_N23_x least_N23_y
    least_N23_z least_F_yxxx least_F_zyyy least_F_yzzz least_pbB_x W

end

#print axioms least_refl
#print axioms least_meet
#print axioms least_cong
#print axioms least_N12_x
#print axioms least_N12_y
#print axioms least_N12_z
#print axioms least_N23_x
#print axioms least_N23_y
#print axioms least_N23_z
#print axioms least_F_yxxx
#print axioms least_F_zxxx
#print axioms least_F_xyyy
#print axioms least_F_zyyy
#print axioms least_F_xzzz
#print axioms least_F_yzzz
#print axioms least_pbF_x
#print axioms least_pbF_y
#print axioms least_pbF_z
#print axioms least_pbB_x
#print axioms least_pbB_y
#print axioms least_pbB_z
#print axioms least_back
#print axioms least_trans
#print axioms least_push
#print axioms least_lift_x
#print axioms least_lift_y
#print axioms least_lift_z
#print axioms least_B_yxxx
#print axioms least_B_zxxx
#print axioms least_B_xyyy
#print axioms least_B_zyyy
#print axioms least_B_xzzz
#print axioms least_B_yzzz
#print axioms least_SF_x_y
#print axioms least_SF_x_z
#print axioms least_SF_y_x
#print axioms least_SF_y_z
#print axioms least_SF_z_x
#print axioms least_SF_z_y
#print axioms least_SB_x_y
#print axioms least_SB_x_z
#print axioms least_SB_y_x
#print axioms least_SB_y_z
#print axioms least_SB_z_x
#print axioms least_SB_z_y

end Tristar3.Bridge
