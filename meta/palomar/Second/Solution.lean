module

public import MetaTwelve
public import MetaThetaP
public import MetaTheta
public import MetaTower
public import MetaMate
public import MetaSheets

/-!
# The proofs of the theorems of `Second.Challenge`

The proofs use induction, on words, strings, derivations and numbers, and Lean's core library; they use no axiom. The
definitions of `Second.Challenge` are those of the library of this project, under the same names, so they come here
with its files. Each theorem is proved by a theorem of the library. The library states what a premise gives over the
laws in their eleven-law form (`Implies`); `not_implies12` of `MetaTwelve` carries each statement to the twelve laws,
since the two forms hold in the same models (`lines_iff`). The proofs are in these files, under the numbers of the
article:

* 6.4(2) and 6.3(3), `MetaThetaP`: permutation models of `Θ_5` on 75 points and of `Θ_7` on 21, by the cycles of their
  letters.
* 6.8(2), `MetaTheta`: a model of `Θ` on 48 points, in which the nine hold and each of the 687 fails.
* D.4(2), `MetaTower` and `MetaMate`: models of the affine reading at orders 54 and 162, and a permutation model on 27
  points.
* B.4 and B.5, `MetaChi`: the crossing map, step by step, and the counts of each letter modulo three in `Tw`.
* B.6, `MetaNoFree`: the words modulo the congruence that the rules and one pair generate, in which a word variable is
  alone in its class.
* B.9(1), `MetaNoFree`: an induction on the derivation of the equality, where each side of each generating relation has
  two different letters.
* C.5, `MetaSheets`: the table of the 27 states and their outputs, each tie of `B₃*` a path of replacements, checked.
-/

@[expose] public section

namespace TernaryKernel

open Tristar3.Meta

/-- a property of every member of a list holds at each member -/
theorem allL_mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllL P l → ∀ q, q ∈ l → P q
  | [], _, _, m => nomatch m
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, q, .tail _ m => allL_mem h.2 q m

theorem closing_five (w : Tm) : Implies12 (Clos 5) (pre (xyzp 1) w) (pre (lp 1) w) → False :=
  not_implies12 (t5_not_clos1 w)

theorem copies_five :
    Implies12 (Pair (wstr (xyzs 15)) (wstr (lxyzs 5))) (wstr (xyzs 3)) (wstr (lxyzs 1)) → False :=
  not_implies12 t5_copies

theorem closing_seven (w : Tm) : Implies12 (Clos 7) (pre (xyzp 1) w) (pre (lp 1) w) → False :=
  not_implies12 (t7_not_clos1 w)

theorem copies_seven :
    Implies12 (Pair (wstr (xyzs 21)) (wstr (lxyzs 7))) (wstr (xyzs 3)) (wstr (lxyzs 1)) → False :=
  not_implies12 t7_copies

theorem theta_rest_count : thetaRest.length = 687 := thetaRest_length

theorem theta_rest : ∀ q, q ∈ thetaRest → Implies12 Nine q.1 q.2 → False :=
  fun q m => not_implies12 (allL_mem m48_rest q m)

theorem p162_not_gstar (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 P162 (pre (gsl x' y') w) (pre (gsr x' y') w) → False :=
  not_implies12 (Tristar3.Meta.p162_not_gstar x' y' h' w)

theorem gstar_not_p162 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 Gstar (pre (p162l x' y') w) (pre (p162r x' y') w) → False :=
  not_implies12 (Tristar3.Meta.gstar_not_p162 x' y' h' w)

theorem p162_not_p54 (x' y' z' : L3) (hxy : x' ≠ y') (hxz : x' ≠ z') (hyz : y' ≠ z') (w : Tm) :
    Implies12 P162 (pre (p54l x' y' z') w) (pre (p54r x') w) → False :=
  not_implies12 (Tristar3.Meta.p162_not_p54 x' y' z' hxy hxz hyz w)

theorem p162_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 P162 (pre (p18l x' y') w) (pre (p18r x' y') w) → False :=
  not_implies12 (Tristar3.Meta.p162_not_p18 x' y' h' w)

theorem p54_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 P54 (pre (p18l x' y') w) (pre (p18r x' y') w) → False :=
  not_implies12 (Tristar3.Meta.p54_not_p18 x' y' h' w)

theorem gstar_not_p18 (x' y' : L3) (h' : x' ≠ y') (w : Tm) :
    Implies12 Gstar (pre (p18l x' y') w) (pre (p18r x' y') w) → False :=
  not_implies12 (Tristar3.Meta.gstar_not_p18 x' y' h' w)

theorem crossing_involution {X : Type} (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) : ∀ w : List X, chi τ (chi τ w) = w :=
  chi_chi τ hinv hconj

theorem crossing_length {X : Type} (τ : X → X → X) : ∀ w : List X, (chi τ w).length = w.length :=
  length_chi τ

theorem crossing_carries {X : Type} (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (u w : List X) :
    Cong (MRel τ j) u w ↔ Cong (TRel τ j) (chi τ u) (chi τ w) :=
  chi_carries τ hinv hfix hconj j u w

theorem crossing_carries_back {X : Type} (τ : X → X → X) (hinv : ∀ a c, τ a (τ a c) = c) (hfix : ∀ a, τ a a = a)
    (hconj : ∀ a b c, τ (τ a b) c = τ a (τ b (τ a c))) (j : Nat) (u w : List X) :
    Cong (TRel τ j) u w ↔ Cong (MRel τ j) (chi τ u) (chi τ w) :=
  chi_carries_back τ hinv hfix hconj j u w

theorem crossing_not_hom :
    Cong WRel (chi L3.tau ([.T] ++ [.F])) (chi L3.tau [.T] ++ chi L3.tau [.F]) → False :=
  chi_not_hom

theorem no_hom (f : List L3 → List L3) (h : QHom f) : False := Tristar3.Meta.no_hom f h

theorem no_anti (f : List L3 → List L3) (h : QAnti f) : False := Tristar3.Meta.no_anti f h

theorem no_cancel (I : Tm → Tm → Prop) (hs : ∀ s t : Tm, I s t → s.Compound)
    (ht : ∀ s t : Tm, I s t → t.Compound) (a b : Tm) (ha : a.Compound) (hb : b.Compound) :
    Gives I a b (.v 0) (.v 1) → False :=
  Tristar3.Meta.no_cancel I hs ht a b ha hb

theorem no_cancel_lap (I : Tm → Tm → Prop) (hs : ∀ s t : Tm, I s t → s.Compound)
    (ht : ∀ s t : Tm, I s t → t.Compound) : Gives I (lap (.v 0)) (lap (.v 1)) (.v 0) (.v 1) → False :=
  Tristar3.Meta.no_cancel_lap I hs ht

theorem power_alone : ∀ {u w : List L3}, SEq u w → ∀ a : L3, (Pure a u → u = w) ∧ (Pure a w → u = w) :=
  Tristar3.Meta.power_alone

theorem sheets_rules (s : Nat) (hs : s < 27) {l r : List L3} (h : CRule l r) :
    (read s l).1 = (read s r).1 ∧ MEq (read s l).2 (read s r).2 :=
  Tristar3.Meta.sheets_rules s hs h

theorem merge_read (a : L3) : (read 0 [a, a, rho a]).1 = 0 ∧ MEq (read 0 [a, a, rho a]).2 (a :: lapM) :=
  mu_read a

theorem doubled_lap :
    MEq [.B, .B, .F, .F, .T, .T] lapM ∧ MEq [.T, .T, .B, .B, .F, .F] lapM ∧ MEq [.F, .F, .T, .T, .B, .B] lapM :=
  Tristar3.Meta.doubled_lap

end TernaryKernel

#print axioms TernaryKernel.closing_five
#print axioms TernaryKernel.copies_five
#print axioms TernaryKernel.closing_seven
#print axioms TernaryKernel.copies_seven
#print axioms TernaryKernel.theta_rest_count
#print axioms TernaryKernel.theta_rest
#print axioms TernaryKernel.p162_not_gstar
#print axioms TernaryKernel.gstar_not_p162
#print axioms TernaryKernel.p162_not_p54
#print axioms TernaryKernel.p162_not_p18
#print axioms TernaryKernel.p54_not_p18
#print axioms TernaryKernel.gstar_not_p18
#print axioms TernaryKernel.crossing_involution
#print axioms TernaryKernel.crossing_length
#print axioms TernaryKernel.crossing_carries
#print axioms TernaryKernel.crossing_carries_back
#print axioms TernaryKernel.crossing_not_hom
#print axioms TernaryKernel.no_hom
#print axioms TernaryKernel.no_anti
#print axioms TernaryKernel.no_cancel
#print axioms TernaryKernel.no_cancel_lap
#print axioms TernaryKernel.power_alone
#print axioms TernaryKernel.sheets_rules
#print axioms TernaryKernel.merge_read
#print axioms TernaryKernel.doubled_lap
