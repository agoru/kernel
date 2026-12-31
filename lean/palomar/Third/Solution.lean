module

public import RestatedLinesOneAction
public import Star
public import Tetra

/-!
# The proofs of the theorems of `Challenge`

Each theorem of `Challenge` has the statement of a theorem of the library, and is proved by that theorem applied to its
binders in the library's order; the docstring of each section of `Challenge` names the library's theorems. The library's
files start with `prelude` and import nothing of Lean's core library, which this file imports only because the export
that the comparator reads needs it; the proofs name the library's derivations alone and use no axiom.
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

/-! ## Short strings at two letters (Derived rule 5.13) -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT
theorem Lines.One.inverse_after_zx (w : Word) : K (tri B T (tri T T (tri T T (tri T B (tri B B (tri B B w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT w
theorem Lines.One.inverse_after_zxx (w : Word) : K (tri B T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zxx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT
    w
theorem Lines.One.inverse_after_xzx (w : Word) : K (tri T B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xzx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT
    w
theorem Lines.One.inverse_before_xz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri T B w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT
    w
theorem Lines.One.inverse_before_xxz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xxz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT
    w
theorem Lines.One.inverse_before_xzx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri T T (tri T T
    (tri T T (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xzx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eFBT
    w
theorem Lines.One.inverse_after_behind_yx (w : Word) : K (tri (tri (tri (tri (tri (tri w F T) T T) T T) T F) F F) F F)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_yx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB
    eFBT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF
theorem Lines.One.inverse_after_yyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yyy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_after_behind_xy (w : Word) : K (tri (tri (tri (tri (tri (tri w T F) F F) F F) F T) T T) T T)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_xy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF
    w
theorem Lines.One.inverse_before_yyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yyy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_after_xyy (w : Word) : K (tri T F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xyy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_before_xyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri T T (tri T T
    (tri T T (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xyy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_before_yx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri F T w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yx Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_after_yy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_after_yyx (w : Word) : K (tri F F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yyx Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_before_yxx (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri F F (tri F F
    (tri F F (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yxx Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_before_yy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_before_yyx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yyx Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_after_xxy (w : Word) : K (tri T T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xxy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
theorem Lines.One.inverse_after_xy (w : Word) : K (tri T F (tri F F (tri F F (tri F T (tri T T (tri T T w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xy Word tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF w
end

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Lines.One.screw3_zy (p w : Word) : K (tri B B (tri B B (tri B B (tri T p w)))) (tri B B (tri B F (tri B B (tri
    B p w)))) :=
  @Tristar3.Restated.Lines.One.screw3_zy Word tri F B T K pushM pullM sym nest tsen trans eFBT p w

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem Lines.One.inverse_after_zxy (w : Word) : K (tri B T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zxy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
theorem Lines.One.inverse_before_xzy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri T T (tri T T
    (tri T T (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xzy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
theorem Lines.One.inverse_after_behind_yy (w : Word) : K (tri (tri (tri (tri (tri (tri w F F) F F) F F) F F) F F) F F)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_yy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB
    eBFT eTBF eFBT w
theorem Lines.One.inverse_before_xyz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri T T (tri T T
    (tri T T (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xyz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
theorem Lines.One.inverse_after_behind_zz (w : Word) : K (tri (tri (tri (tri (tri (tri w B B) B B) B B) B B) B B) B B)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_zz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB
    eBFT eTBF eFBT w
theorem Lines.One.inverse_before_zxy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri B B (tri B B
    (tri B B (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zxy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
theorem Lines.One.inverse_before_yxz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri F F (tri F F
    (tri F F (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yxz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
theorem Lines.One.inverse_after_yzx (w : Word) : K (tri F B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yzx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
theorem Lines.One.inverse_after_behind_yz (w : Word) : K (tri (tri (tri (tri (tri (tri w F B) B B) B B) B F) F F) F F)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_yz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB
    eBFT eTBF eFBT w
theorem Lines.One.inverse_after_behind_zy (w : Word) : K (tri (tri (tri (tri (tri (tri w B F) F F) F F) F B) B B) B B)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_zy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB
    eBFT eTBF eFBT w
theorem Lines.One.inverse_after_yxz (w : Word) : K (tri F T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yxz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
theorem Lines.One.inverse_after_zyx (w : Word) : K (tri B F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zyx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF eFBT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF
theorem Lines.One.inverse_after_yxy (w : Word) : K (tri F T (tri F F (tri F F (tri F F (tri T T (tri T T (tri T F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yxy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF w
theorem Lines.One.inverse_before_yxy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri F F (tri F F
    (tri F F (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yxy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT
    eTBF w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
theorem Lines.One.inverse_before_zyy (w : Word) : K (tri F F (tri F F (tri F F (tri F F (tri F F (tri B B (tri B B
    (tri B B (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zyy Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_after_yzy (w : Word) : K (tri F B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yzy Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_before_zy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri B F w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zy Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_after_yz (w : Word) : K (tri F B (tri B B (tri B B (tri B F (tri F F (tri F F w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yz Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF w
theorem Lines.One.inverse_after_xyz (w : Word) : K (tri T F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xyz Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_after_yyz (w : Word) : K (tri F F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yyz Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_before_zyx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri B B (tri B B
    (tri B B (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zyx Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_after_yzz (w : Word) : K (tri F B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yzz Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_before_yzy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri F F (tri F F
    (tri F F (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yzy Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
theorem Lines.One.inverse_before_zzy (w : Word) : K (tri F F (tri F F (tri F B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zzy Word tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT eTBF
    w
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT
theorem Lines.One.inverse_after_behind_xz (w : Word) : K (tri (tri (tri (tri (tri (tri w T B) B B) B B) B T) T T) T T)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_xz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT
    w
theorem Lines.One.inverse_before_zxx (w : Word) : K (tri T T (tri T T (tri T T (tri T T (tri T T (tri B B (tri B B
    (tri B B (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zxx Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_before_xzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri T T (tri T T
    (tri T T (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xzz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_after_zzx (w : Word) : K (tri B B (tri T T (tri T T (tri T T (tri B B (tri B B (tri B B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zzx Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_after_xxz (w : Word) : K (tri T T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xxz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_after_zz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_before_zx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri B T w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zx Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_after_xz (w : Word) : K (tri T B (tri B B (tri B B (tri B T (tri T T (tri T T w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_before_zz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_before_zzx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zzx Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_after_zzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zzz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_after_xzz (w : Word) : K (tri T B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xzz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
theorem Lines.One.inverse_before_zzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B
    (tri B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zzz Word tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF eFBT
theorem Lines.One.inverse_before_zxz (w : Word) : K (tri B B (tri B B (tri B T (tri T T (tri T T (tri B B (tri B B
    (tri B B (tri T B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zxz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_before_yzz (w : Word) : K (tri B B (tri B B (tri B B (tri B B (tri B B (tri F F (tri F F
    (tri F F (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yzz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_before_yyz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri F F (tri F F
    (tri F F (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yyz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_after_zxz (w : Word) : K (tri B T (tri B B (tri B B (tri B B (tri T T (tri T T (tri T B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zxz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_after_xzy (w : Word) : K (tri T B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xzy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_after_zyz (w : Word) : K (tri B F (tri B B (tri B B (tri B B (tri F F (tri F F (tri F B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zyz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_after_zzy (w : Word) : K (tri B B (tri F F (tri F F (tri F F (tri B B (tri B B (tri B B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zzy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_before_zyz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri B B (tri B B
    (tri B B (tri F B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_zyz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_before_yzx (w : Word) : K (tri T T (tri T T (tri T B (tri B B (tri B B (tri F F (tri F F
    (tri F F (tri B T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yzx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_before_yz (w : Word) : K (tri B B (tri B B (tri B F (tri F F (tri F F (tri F B w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_yz Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_after_zy (w : Word) : K (tri B F (tri F F (tri F F (tri F B (tri B B (tri B B w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
theorem Lines.One.inverse_after_zyy (w : Word) : K (tri B F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F B (tri
    B B (tri B B w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_zyy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eTBF
    eFBT w
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF
theorem Lines.One.inverse_after_behind_zx (w : Word) : K (tri (tri (tri (tri (tri (tri w B T) T T) T T) T B) B B) B B)
    (tri (tri (tri (tri (tri (tri w T T) T T) T T) T T) T T) T T) :=
  @Tristar3.Restated.Lines.One.inverse_after_behind_zx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT
    eTBF w
theorem Lines.One.inverse_before_xxy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri T T (tri T T
    (tri T T (tri T F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xxy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF
    w
theorem Lines.One.inverse_after_yx (w : Word) : K (tri F T (tri T T (tri T T (tri T F (tri F F (tri F F w)))))) (tri T
    T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF w
theorem Lines.One.inverse_after_yxx (w : Word) : K (tri F T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T F (tri
    F F (tri F F w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_yxx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF
    w
theorem Lines.One.inverse_before_xyx (w : Word) : K (tri T T (tri T T (tri T F (tri F F (tri F F (tri T T (tri T T
    (tri T T (tri F T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xyx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF
    w
theorem Lines.One.inverse_before_xy (w : Word) : K (tri F F (tri F F (tri F T (tri T T (tri T T (tri T F w)))))) (tri
    T T (tri T T (tri T T (tri T T (tri T T (tri T T w)))))) :=
  @Tristar3.Restated.Lines.One.inverse_before_xy Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF
    w
theorem Lines.One.inverse_after_xyx (w : Word) : K (tri T F (tri T T (tri T T (tri T T (tri F F (tri F F (tri F T (tri
    T T (tri T T w))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T
    w))))))))) :=
  @Tristar3.Restated.Lines.One.inverse_after_xyx Word tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT eTBF
    w
end

include tri F B T K pushM pullM sym nest tsen trans eBFT in
theorem Lines.One.screw3_yz (p w : Word) : K (tri F F (tri F F (tri F F (tri T p w)))) (tri F F (tri F B (tri F F (tri
    F p w)))) :=
  @Tristar3.Restated.Lines.One.screw3_yz Word tri F B T K pushM pullM sym nest tsen trans eBFT p w

include tri F B T K pushM pullM sym nest tsen trans eTBF in
theorem Lines.One.screw3_zx (p w : Word) : K (tri B B (tri B B (tri B B (tri F p w)))) (tri B B (tri B T (tri B B (tri
    B p w)))) :=
  @Tristar3.Restated.Lines.One.screw3_zx Word tri F B T K pushM pullM sym nest tsen trans eTBF p w

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Lines.One.screw3_xy (p w : Word) : K (tri T T (tri T T (tri T T (tri B p w)))) (tri T T (tri T F (tri T T (tri
    T p w)))) :=
  @Tristar3.Restated.Lines.One.screw3_xy Word tri F B T K pushM pullM sym nest tsen trans eFTB p w

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Lines.One.screw3_xz (p w : Word) : K (tri T T (tri T T (tri T T (tri F p w)))) (tri T T (tri T B (tri T T (tri
    T p w)))) :=
  @Tristar3.Restated.Lines.One.screw3_xz Word tri F B T K pushM pullM sym nest tsen trans eBTF p w

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Lines.One.screw3_yx (p w : Word) : K (tri F F (tri F F (tri F F (tri B p w)))) (tri F F (tri F T (tri F F (tri
    F p w)))) :=
  @Tristar3.Restated.Lines.One.screw3_yx Word tri F B T K pushM pullM sym nest tsen trans eTFB p w

end

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
variable (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (carry : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullF : ∀ (a b u v : Word), K (tri a b u) (tri a b v) → K u v)
variable (pullB : ∀ (a b u v : Word), K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ (a b c : Word), K a c → K b c → K a b)

/-! ## The clauses (C) at a letter congruent to its cube (Derived rule 5.18, item 1) -/

include tri F B T K nest eBTF carry pullF pullB meet in
theorem Star.fold_BTF (hT : K (tri T T T) T) (w : Word) : K (tri B T w) (tri T F w) :=
  @Tristar3.Star.fold_BTF Word tri F B T K carry pullF pullB eBTF meet nest hT w

include tri F B T K nest eFTB carry pullF pullB meet in
theorem Star.fold_FTB (hT : K (tri T T T) T) (w : Word) : K (tri F T w) (tri T B w) :=
  @Tristar3.Star.fold_FTB Word tri F B T K carry pullF pullB eFTB meet nest hT w

include tri F B T K nest eTFB carry pullF pullB meet in
theorem Star.fold_TFB (hF : K (tri F F F) F) (w : Word) : K (tri T F w) (tri F B w) :=
  @Tristar3.Star.fold_TFB Word tri F B T K carry pullF pullB eTFB meet nest hF w

include tri F B T K nest eBFT carry pullF pullB meet in
theorem Star.fold_BFT (hF : K (tri F F F) F) (w : Word) : K (tri B F w) (tri F T w) :=
  @Tristar3.Star.fold_BFT Word tri F B T K carry pullF pullB eBFT meet nest hF w

include tri F B T K nest eTBF carry pullF pullB meet in
theorem Star.fold_TBF (hB : K (tri B B B) B) (w : Word) : K (tri T B w) (tri B F w) :=
  @Tristar3.Star.fold_TBF Word tri F B T K carry pullF pullB eTBF meet nest hB w

include tri F B T K nest eFBT carry pullF pullB meet in
theorem Star.fold_FBT (hB : K (tri B B B) B) (w : Word) : K (tri F B w) (tri B T w) :=
  @Tristar3.Star.fold_FBT Word tri F B T K carry pullF pullB eFBT meet nest hB w

end

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (carry : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullF : ∀ (a b u v : Word), K (tri a b u) (tri a b v) → K u v)
variable (pullB : ∀ (a b u v : Word), K (tri u a b) (tri v a b) → K u v)
variable (meet : ∀ (a b c : Word), K a c → K b c → K a b)

/-! ## The far clauses (Derived rule 7.6) -/

section
include tri K nest carry pullF pullB meet
theorem Tetra.bond4_caaa_b {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri b b (tri b b (tri c a (tri a a w)))) (tri b b
    (tri b b (tri a a (tri a c w)))) :=
  @Tristar3.Tetra.bond4_caaa_b Word tri K carry pullF pullB meet nest a b c d e f g_bae g_fad g_dec g_fbc w
theorem Tetra.bond4_caaa_d {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri d d (tri d d (tri c a (tri a a w)))) (tri d d
    (tri d d (tri a a (tri a c w)))) :=
  @Tristar3.Tetra.bond4_caaa_d Word tri K carry pullF pullB meet nest a b c d e f g_eab g_daf g_edc g_bfc w
theorem Tetra.bond4_caaa_e {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri e e (tri e e (tri c a (tri a a w)))) (tri e e
    (tri e e (tri a a (tri a c w)))) :=
  @Tristar3.Tetra.bond4_caaa_e Word tri K carry pullF pullB meet nest a b c d e f g_eab g_daf g_dec g_fbc w
theorem Tetra.bond4_caaa_f {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri f f (tri f f (tri c a (tri a a w)))) (tri f f
    (tri f f (tri a a (tri a c w)))) :=
  @Tristar3.Tetra.bond4_caaa_f Word tri K carry pullF pullB meet nest a b c d e f g_bae g_fad g_edc g_bfc w
theorem Tetra.bond4_accc_b {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri b b (tri b b (tri a c (tri c c w)))) (tri b b
    (tri b b (tri c c (tri c a w)))) :=
  @Tristar3.Tetra.bond4_accc_b Word tri K carry pullF pullB meet nest a b c d e f g_eba g_dfa g_ecd g_bcf w
theorem Tetra.bond4_accc_d {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri d d (tri d d (tri a c (tri c c w)))) (tri d d
    (tri d d (tri c c (tri c a w)))) :=
  @Tristar3.Tetra.bond4_accc_d Word tri K carry pullF pullB meet nest a b c d e f g_bea g_fda g_dce g_fcb w
theorem Tetra.bond4_accc_e {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri e e (tri e e (tri a c (tri c c w)))) (tri e e
    (tri e e (tri c c (tri c a w)))) :=
  @Tristar3.Tetra.bond4_accc_e Word tri K carry pullF pullB meet nest a b c d e f g_bea g_fda g_ecd g_bcf w
theorem Tetra.bond4_accc_f {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri f f (tri f f (tri a c (tri c c w)))) (tri f f
    (tri f f (tri c c (tri c a w)))) :=
  @Tristar3.Tetra.bond4_accc_f Word tri K carry pullF pullB meet nest a b c d e f g_eba g_dfa g_dce g_fcb w
theorem Tetra.bond4_dbbb_a {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri a a (tri a a (tri d b (tri b b w)))) (tri a a
    (tri a a (tri b b (tri b d w)))) :=
  @Tristar3.Tetra.bond4_dbbb_a Word tri K carry pullF pullB meet nest a b c d e f g_abe g_fad g_ced g_fbc w
theorem Tetra.bond4_dbbb_c {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri c c (tri c c (tri d b (tri b b w)))) (tri c c
    (tri c c (tri b b (tri b d w)))) :=
  @Tristar3.Tetra.bond4_dbbb_c Word tri K carry pullF pullB meet nest a b c d e f g_eba g_afd g_ecd g_cbf w
theorem Tetra.bond4_dbbb_e {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_fad : K
    (tri f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri e e (tri e e (tri d b (tri b b w)))) (tri e e
    (tri e e (tri b b (tri b d w)))) :=
  @Tristar3.Tetra.bond4_dbbb_e Word tri K carry pullF pullB meet nest a b c d e f g_eba g_fad g_ced g_cbf w
theorem Tetra.bond4_dbbb_f {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_fbc : K
    (tri f b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri f f (tri f f (tri d b (tri b b w)))) (tri f f
    (tri f f (tri b b (tri b d w)))) :=
  @Tristar3.Tetra.bond4_dbbb_f Word tri K carry pullF pullB meet nest a b c d e f g_abe g_afd g_ecd g_fbc w
theorem Tetra.bond4_bddd_a {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri a a (tri a a (tri b d (tri d d w)))) (tri a a
    (tri a a (tri d d (tri d b w)))) :=
  @Tristar3.Tetra.bond4_bddd_a Word tri K carry pullF pullB meet nest a b c d e f g_eab g_adf g_edc g_cfb w
theorem Tetra.bond4_bddd_c {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri c c (tri c c (tri b d (tri d d w)))) (tri c c
    (tri c c (tri d d (tri d b w)))) :=
  @Tristar3.Tetra.bond4_bddd_c Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_fda g_cde g_fcb w
theorem Tetra.bond4_bddd_e {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_fcb : K
    (tri f c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri e e (tri e e (tri b d (tri d d w)))) (tri e e
    (tri e e (tri d d (tri d b w)))) :=
  @Tristar3.Tetra.bond4_bddd_e Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_adf g_edc g_fcb w
theorem Tetra.bond4_bddd_f {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_fda : K
    (tri f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri f f (tri f f (tri b d (tri d d w)))) (tri f f
    (tri f f (tri d d (tri d b w)))) :=
  @Tristar3.Tetra.bond4_bddd_f Word tri K carry pullF pullB meet nest a b c d e f g_eab g_fda g_cde g_cfb w
theorem Tetra.bond4_feee_a {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri a a (tri a a (tri f e (tri e e w)))) (tri a a
    (tri a a (tri e e (tri e f w)))) :=
  @Tristar3.Tetra.bond4_feee_a Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_daf g_dec g_cbf w
theorem Tetra.bond4_feee_b {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_daf : K
    (tri d a (tri a a a)) (tri a a (tri a f a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K
    (tri c b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri b b (tri b b (tri f e (tri e e w)))) (tri b b
    (tri b b (tri e e (tri e f w)))) :=
  @Tristar3.Tetra.bond4_feee_b Word tri K carry pullF pullB meet nest a b c d e f g_bea g_daf g_ced g_cbf w
theorem Tetra.bond4_feee_c {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri c c (tri c c (tri f e (tri e e w)))) (tri c c
    (tri c c (tri e e (tri e f w)))) :=
  @Tristar3.Tetra.bond4_feee_c Word tri K carry pullF pullB meet nest a b c d e f g_bea g_adf g_ced g_bcf w
theorem Tetra.bond4_feee_d {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K
    (tri a d (tri d d d)) (tri d d (tri d f d))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_bcf : K
    (tri b c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri d d (tri d d (tri f e (tri e e w)))) (tri d d
    (tri d d (tri e e (tri e f w)))) :=
  @Tristar3.Tetra.bond4_feee_d Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_adf g_dec g_bcf w
theorem Tetra.bond4_efff_a {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri a a (tri a a (tri e f (tri f f w)))) (tri a a
    (tri a a (tri f f (tri f e w)))) :=
  @Tristar3.Tetra.bond4_efff_a Word tri K carry pullF pullB meet nest a b c d e f g_bae g_afd g_cde g_bfc w
theorem Tetra.bond4_efff_b {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K
    (tri a f (tri f f f)) (tri f f (tri f d f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_bfc : K
    (tri b f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri b b (tri b b (tri e f (tri f f w)))) (tri b b
    (tri b b (tri f f (tri f e w)))) :=
  @Tristar3.Tetra.bond4_efff_b Word tri K carry pullF pullB meet nest a b c d e f g_abe g_afd g_dce g_bfc w
theorem Tetra.bond4_efff_c {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri c c (tri c c (tri e f (tri f f w)))) (tri c c
    (tri c c (tri f f (tri f e w)))) :=
  @Tristar3.Tetra.bond4_efff_c Word tri K carry pullF pullB meet nest a b c d e f g_abe g_dfa g_dce g_cfb w
theorem Tetra.bond4_efff_d {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_dfa : K
    (tri d f (tri f f f)) (tri f f (tri f a f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K
    (tri c f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri d d (tri d d (tri e f (tri f f w)))) (tri d d
    (tri d d (tri f f (tri f e w)))) :=
  @Tristar3.Tetra.bond4_efff_d Word tri K carry pullF pullB meet nest a b c d e f g_bae g_dfa g_cde g_cfb w
theorem Tetra.bond_caaa_b {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  @Tristar3.Tetra.bond_caaa_b Word tri K carry pullF pullB meet nest a b c d e f g_bae g_fad g_dec g_fbc w
theorem Tetra.bond_caaa_d {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  @Tristar3.Tetra.bond_caaa_d Word tri K carry pullF pullB meet nest a b c d e f g_eab g_daf g_edc g_bfc w
theorem Tetra.bond_caaa_e {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  @Tristar3.Tetra.bond_caaa_e Word tri K carry pullF pullB meet nest a b c d e f g_eab g_daf g_dec g_fbc w
theorem Tetra.bond_caaa_f {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri c a (tri a a w)) (tri a a (tri a c w)) :=
  @Tristar3.Tetra.bond_caaa_f Word tri K carry pullF pullB meet nest a b c d e f g_bae g_fad g_edc g_bfc w
theorem Tetra.bond_accc_b {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  @Tristar3.Tetra.bond_accc_b Word tri K carry pullF pullB meet nest a b c d e f g_eba g_dfa g_ecd g_bcf w
theorem Tetra.bond_accc_d {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  @Tristar3.Tetra.bond_accc_d Word tri K carry pullF pullB meet nest a b c d e f g_bea g_fda g_dce g_fcb w
theorem Tetra.bond_accc_e {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  @Tristar3.Tetra.bond_accc_e Word tri K carry pullF pullB meet nest a b c d e f g_bea g_fda g_ecd g_bcf w
theorem Tetra.bond_accc_f {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri a c (tri c c w)) (tri c c (tri c a w)) :=
  @Tristar3.Tetra.bond_accc_f Word tri K carry pullF pullB meet nest a b c d e f g_eba g_dfa g_dce g_fcb w
theorem Tetra.bond_dbbb_a {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  @Tristar3.Tetra.bond_dbbb_a Word tri K carry pullF pullB meet nest a b c d e f g_abe g_fad g_ced g_fbc w
theorem Tetra.bond_dbbb_c {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  @Tristar3.Tetra.bond_dbbb_c Word tri K carry pullF pullB meet nest a b c d e f g_eba g_afd g_ecd g_cbf w
theorem Tetra.bond_dbbb_e {a b c d e f : Word} (g_eba : K (tri e b (tri b b b)) (tri b b (tri b a b))) (g_fad : K (tri
    f a (tri a a a)) (tri a a (tri a d a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  @Tristar3.Tetra.bond_dbbb_e Word tri K carry pullF pullB meet nest a b c d e f g_eba g_fad g_ced g_cbf w
theorem Tetra.bond_dbbb_f {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_ecd : K (tri e c (tri c c c)) (tri c c (tri c d c))) (g_fbc : K (tri f
    b (tri b b b)) (tri b b (tri b c b))) (w : Word) : K (tri d b (tri b b w)) (tri b b (tri b d w)) :=
  @Tristar3.Tetra.bond_dbbb_f Word tri K carry pullF pullB meet nest a b c d e f g_abe g_afd g_ecd g_fbc w
theorem Tetra.bond_bddd_a {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  @Tristar3.Tetra.bond_bddd_a Word tri K carry pullF pullB meet nest a b c d e f g_eab g_adf g_edc g_cfb w
theorem Tetra.bond_bddd_c {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  @Tristar3.Tetra.bond_bddd_c Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_fda g_cde g_fcb w
theorem Tetra.bond_bddd_e {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_edc : K (tri e d (tri d d d)) (tri d d (tri d c d))) (g_fcb : K (tri f
    c (tri c c c)) (tri c c (tri c b c))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  @Tristar3.Tetra.bond_bddd_e Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_adf g_edc g_fcb w
theorem Tetra.bond_bddd_f {a b c d e f : Word} (g_eab : K (tri e a (tri a a a)) (tri a a (tri a b a))) (g_fda : K (tri
    f d (tri d d d)) (tri d d (tri d a d))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri b d (tri d d w)) (tri d d (tri d b w)) :=
  @Tristar3.Tetra.bond_bddd_f Word tri K carry pullF pullB meet nest a b c d e f g_eab g_fda g_cde g_cfb w
theorem Tetra.bond_feee_a {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  @Tristar3.Tetra.bond_feee_a Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_daf g_dec g_cbf w
theorem Tetra.bond_feee_b {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_daf : K (tri
    d a (tri a a a)) (tri a a (tri a f a))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_cbf : K (tri c
    b (tri b b b)) (tri b b (tri b f b))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  @Tristar3.Tetra.bond_feee_b Word tri K carry pullF pullB meet nest a b c d e f g_bea g_daf g_ced g_cbf w
theorem Tetra.bond_feee_c {a b c d e f : Word} (g_bea : K (tri b e (tri e e e)) (tri e e (tri e a e))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_ced : K (tri c e (tri e e e)) (tri e e (tri e d e))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  @Tristar3.Tetra.bond_feee_c Word tri K carry pullF pullB meet nest a b c d e f g_bea g_adf g_ced g_bcf w
theorem Tetra.bond_feee_d {a b c d e f : Word} (g_aeb : K (tri a e (tri e e e)) (tri e e (tri e b e))) (g_adf : K (tri
    a d (tri d d d)) (tri d d (tri d f d))) (g_dec : K (tri d e (tri e e e)) (tri e e (tri e c e))) (g_bcf : K (tri b
    c (tri c c c)) (tri c c (tri c f c))) (w : Word) : K (tri f e (tri e e w)) (tri e e (tri e f w)) :=
  @Tristar3.Tetra.bond_feee_d Word tri K carry pullF pullB meet nest a b c d e f g_aeb g_adf g_dec g_bcf w
theorem Tetra.bond_efff_a {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  @Tristar3.Tetra.bond_efff_a Word tri K carry pullF pullB meet nest a b c d e f g_bae g_afd g_cde g_bfc w
theorem Tetra.bond_efff_b {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_afd : K (tri
    a f (tri f f f)) (tri f f (tri f d f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_bfc : K (tri b
    f (tri f f f)) (tri f f (tri f c f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  @Tristar3.Tetra.bond_efff_b Word tri K carry pullF pullB meet nest a b c d e f g_abe g_afd g_dce g_bfc w
theorem Tetra.bond_efff_c {a b c d e f : Word} (g_abe : K (tri a b (tri b b b)) (tri b b (tri b e b))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_dce : K (tri d c (tri c c c)) (tri c c (tri c e c))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  @Tristar3.Tetra.bond_efff_c Word tri K carry pullF pullB meet nest a b c d e f g_abe g_dfa g_dce g_cfb w
theorem Tetra.bond_efff_d {a b c d e f : Word} (g_bae : K (tri b a (tri a a a)) (tri a a (tri a e a))) (g_dfa : K (tri
    d f (tri f f f)) (tri f f (tri f a f))) (g_cde : K (tri c d (tri d d d)) (tri d d (tri d e d))) (g_cfb : K (tri c
    f (tri f f f)) (tri f f (tri f b f))) (w : Word) : K (tri e f (tri f f w)) (tri f f (tri f e w)) :=
  @Tristar3.Tetra.bond_efff_d Word tri K carry pullF pullB meet nest a b c d e f g_bae g_dfa g_cde g_cfb w
end

end

end TernaryKernel
