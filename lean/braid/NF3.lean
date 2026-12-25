module

prelude
public import Tri3

/-!
# The normal form of the centre tie, its local steps: a pair passing the centre and meeting a chain

In the plain writing: every place of the act read alike. The normal form itself (every written word is tied to `k`
steps of the centre followed by a chain) reads a word one step at a time, through the right comb: it is not in the
kernel; the right comb is in `lean/steps/NF3Steps.lean`, which no kernel file imports.

**What is compiled here** (under `prelude`, `#print axioms` empty):
- `Load`, `Spelled`, `Ok`: the loads (a generated predicate with three generators, so the case analysis on a load is its
  application and nothing is chosen), the words written from the loads, and the pairs at which no clause reads. Read
  plainly, the front and the back clauses read the same three pairs `yx`, `xz`, `zy`, one at the first two places of
  an act and one across two acts, so one predicate `Ok` holds the six pairs no clause reads, `xx`, `xy`, `yy`, `yz`,
  `zz`, `zx`, at both ends;
- `pass_*`, `pass_ex`: a pair in front of a step of the centre passes through it, the turn on its two loads, nine
  lemmas at a generic tail;
- `base4_*`, `base3_*`: a pair meets a chain and at most two steps of the centre close, in the 30 cases at a generic
  tail and the 15 at count 3 that need a tie;
- `centre_meets_*`, `centre_turns_*`, `mirror_*`: the frame of the prelude's letters, `A`, `B` dual and `C` self-dual.

Each tie between two rows is proved by the nesting tie and a shortest chain of moves of `M`. That two normal forms
are never tied is model-side, a fact of the free model; as a theorem it would deny, so it is not stated.
-/

@[expose] public section

namespace Tristar3

/-! ## The generated predicates -/

/-- a load: one of the three letters of the frame -/
def Load (x y z l : Word) : Prop := ∀ (Q : Word → Prop), Q x → Q y → Q z → Q l

/-- a word written from the loads by the act -/
def Spelled (x y z w : Word) : Prop :=
  ∀ (Q : Word → Prop), (∀ (l : Word), Load x y z l → Q l) →
    (∀ (u c v : Word), Q u → Q c → Q v → Q (Word.tri u c v)) → Q w

/-- the pairs that no clause reads (the clauses read `yx`, `xz`, `zy`), at the first two places of an act and across
two acts alike -/
def Ok (x y z c d : Word) : Prop :=
  ∀ (R : Word → Word → Prop), R x x → R x y → R y y → R y z → R z z → R z x → R c d

/-- two loads reached by a tie of a given shape -/
def Ex2 (x y z : Word) (P : Word → Word → Prop) : Prop :=
  ∀ (R : Prop), (∀ (a' b' : Word), Load x y z a' → Load x y z b' → P a' b' → R) → R

/-- two facts at once -/
def Both (P Q : Prop) : Prop := ∀ (R : Prop), (P → Q → R) → R

section
variable {x y z : Word}

theorem load_x : Load x y z x := fun _ h _ _ => h
theorem load_y : Load x y z y := fun _ _ h _ => h
theorem load_z : Load x y z z := fun _ _ _ h => h

theorem ok_xx : Ok x y z x x := fun _ h _ _ _ _ _ => h
theorem ok_xy : Ok x y z x y := fun _ _ h _ _ _ _ => h
theorem ok_yy : Ok x y z y y := fun _ _ _ h _ _ _ => h
theorem ok_yz : Ok x y z y z := fun _ _ _ _ h _ _ => h
theorem ok_zz : Ok x y z z z := fun _ _ _ _ _ h _ => h
theorem ok_zx : Ok x y z z x := fun _ _ _ _ _ _ h => h

end

/-! ## A pair passes through a step of the centre (the turn on its two loads), at every tail -/

section
variable {x y z : Word}

/-- `xzyxW ~ yxyxW` -/
theorem pass_xz (W : Word) :
    TTie x y z (Word.tri x z (Word.tri y x W))
      (Word.tri y x (Word.tri y x W)) :=
  tF_xz_yx _

/-- `xyyxW ~ yxyzW` -/
theorem pass_xy (W : Word) :
    TTie x y z (Word.tri x y (Word.tri y x W))
      (Word.tri y x (Word.tri y z W)) :=
  ttrans (tpush (tF_yx_xz _))
    (ttrans (tbpair (tB_yx_zy x))
    (tF_xz_yx _))

/-- `xxyxW ~ yxyyW` -/
theorem pass_xx (W : Word) :
    TTie x y z (Word.tri x x (Word.tri y x W))
      (Word.tri y x (Word.tri y y W)) :=
  ttrans (tpush (tF_yx_zy _))
    (ttrans (tbpair (tB_xz_zy x))
    (tF_xz_yx _))

/-- `yzyxW ~ yxzxW` -/
theorem pass_yz (W : Word) :
    TTie x y z (Word.tri y z (Word.tri y x W))
      (Word.tri y x (Word.tri z x W)) :=
  tbpair (tB_zy_xz y)

/-- `yyyxW ~ yxzzW` -/
theorem pass_yy (W : Word) :
    TTie x y z (Word.tri y y (Word.tri y x W))
      (Word.tri y x (Word.tri z z W)) :=
  ttrans (tpush (tF_yx_xz _))
    (tbpair (tB_yx_xz y))

/-- `yxyxW ~ yxzyW` -/
theorem pass_yx (W : Word) :
    TTie x y z (Word.tri y x (Word.tri y x W))
      (Word.tri y x (Word.tri z y W)) :=
  tpush (tF_yx_zy _)

/-- `zzyxW ~ yxxxW` -/
theorem pass_zz (W : Word) :
    TTie x y z (Word.tri z z (Word.tri y x W))
      (Word.tri y x (Word.tri x x W)) :=
  ttrans (tbpair (tB_zy_yx z))
    (tF_zy_yx _)

/-- `zyyxW ~ yxxzW` -/
theorem pass_zy (W : Word) :
    TTie x y z (Word.tri z y (Word.tri y x W))
      (Word.tri y x (Word.tri x z W)) :=
  ttrans (tF_zy_yx _)
    (tpush (tF_yx_xz _))

/-- `zxyxW ~ yxxyW` -/
theorem pass_zx (W : Word) :
    TTie x y z (Word.tri z x (Word.tri y x W))
      (Word.tri y x (Word.tri x y W)) :=
  ttrans (tpush (tF_yx_zy _))
    (ttrans (tbpair (tB_xz_yx z))
    (tF_zy_yx _))

/-- a pair of loads in front of a step of the centre passes through it, onto two loads -/
theorem pass_ex {a b : Word} (v : Word) (ha : Load x y z a) (hb : Load x y z b) :
    Ex2 x y z (fun a' b' => TTie x y z (Word.tri a b (Word.tri y x v)) (Word.tri y x (Word.tri a' b' v))) :=
  ha (fun a => ∀ (b : Word), Load x y z b →
      Ex2 x y z (fun a' b' => TTie x y z (Word.tri a b (Word.tri y x v)) (Word.tri y x (Word.tri a' b' v))))
    (fun _ hb => hb (fun b => Ex2 x y z (fun a' b' => TTie x y z (Word.tri x b (Word.tri y x v)) (Word.tri y x (Word.tri a' b' v))))
        (fun _ k => k y y load_y load_y (pass_xx v))
        (fun _ k => k y z load_y load_z (pass_xy v))
        (fun _ k => k y x load_y load_x (pass_xz v)))
    (fun _ hb => hb (fun b => Ex2 x y z (fun a' b' => TTie x y z (Word.tri y b (Word.tri y x v)) (Word.tri y x (Word.tri a' b' v))))
        (fun _ k => k z y load_z load_y (pass_yx v))
        (fun _ k => k z z load_z load_z (pass_yy v))
        (fun _ k => k z x load_z load_x (pass_yz v)))
    (fun _ hb => hb (fun b => Ex2 x y z (fun a' b' => TTie x y z (Word.tri z b (Word.tri y x v)) (Word.tri y x (Word.tri a' b' v))))
        (fun _ k => k x y load_x load_y (pass_zx v))
        (fun _ k => k x z load_x load_z (pass_zy v))
        (fun _ k => k x x load_x load_x (pass_zz v)))
    b hb

end

/-! ## A pair meets a chain: at most two steps of the centre close -/

section
variable {x y z : Word}

/-- `xzxxW ~ yxxxW` -/
theorem base4_xzxx (W : Word) :
    TTie x y z (Word.tri x z (Word.tri x x W))
      (Word.tri y x (Word.tri x x W)) :=
  tF_xz_yx _

/-- `xzxyW ~ yxxyW` -/
theorem base4_xzxy (W : Word) :
    TTie x y z (Word.tri x z (Word.tri x y W))
      (Word.tri y x (Word.tri x y W)) :=
  tF_xz_yx _

/-- `xzyyW ~ yxyyW` -/
theorem base4_xzyy (W : Word) :
    TTie x y z (Word.tri x z (Word.tri y y W))
      (Word.tri y x (Word.tri y y W)) :=
  tF_xz_yx _

/-- `xzyzW ~ yxyzW` -/
theorem base4_xzyz (W : Word) :
    TTie x y z (Word.tri x z (Word.tri y z W))
      (Word.tri y x (Word.tri y z W)) :=
  tF_xz_yx _

/-- `xzzzW ~ yxzzW` -/
theorem base4_xzzz (W : Word) :
    TTie x y z (Word.tri x z (Word.tri z z W))
      (Word.tri y x (Word.tri z z W)) :=
  tF_xz_yx _

/-- `xzzxW ~ yxzxW` -/
theorem base4_xzzx (W : Word) :
    TTie x y z (Word.tri x z (Word.tri z x W))
      (Word.tri y x (Word.tri z x W)) :=
  tF_xz_yx _

/-- `xyxxW ~ yxyxW` -/
theorem base4_xyxx (W : Word) :
    TTie x y z (Word.tri x y (Word.tri x x W))
      (Word.tri y x (Word.tri y x W)) :=
  ttrans (tbpair (tB_yx_zy x))
    (tF_xz_yx _)

/-- `xyxyW ~ yxyyW` -/
theorem base4_xyxy (W : Word) :
    TTie x y z (Word.tri x y (Word.tri x y W))
      (Word.tri y x (Word.tri y y W)) :=
  ttrans (tbpair (tB_yx_zy x))
    (tF_xz_yx _)

/-- `xxzzW ~ yxyzW` -/
theorem base4_xxzz (W : Word) :
    TTie x y z (Word.tri x x (Word.tri z z W))
      (Word.tri y x (Word.tri y z W)) :=
  ttrans (tbpair (tB_xz_zy x))
    (tF_xz_yx _)

/-- `xxzxW ~ yxyxW` -/
theorem base4_xxzx (W : Word) :
    TTie x y z (Word.tri x x (Word.tri z x W))
      (Word.tri y x (Word.tri y x W)) :=
  ttrans (tbpair (tB_xz_zy x))
    (tF_xz_yx _)

/-- `yzyyW ~ yxyxW` -/
theorem base4_yzyy (W : Word) :
    TTie x y z (Word.tri y z (Word.tri y y W))
      (Word.tri y x (Word.tri y x W)) :=
  ttrans (tbpair (tB_zy_xz y))
    (tpush (tF_zy_yx _))

/-- `yzyzW ~ yxzzW` -/
theorem base4_yzyz (W : Word) :
    TTie x y z (Word.tri y z (Word.tri y z W))
      (Word.tri y x (Word.tri z z W)) :=
  tbpair (tB_zy_xz y)

/-- `yyxxW ~ yxzxW` -/
theorem base4_yyxx (W : Word) :
    TTie x y z (Word.tri y y (Word.tri x x W))
      (Word.tri y x (Word.tri z x W)) :=
  tbpair (tB_yx_xz y)

/-- `yyxyW ~ yxyxW` -/
theorem base4_yyxy (W : Word) :
    TTie x y z (Word.tri y y (Word.tri x y W))
      (Word.tri y x (Word.tri y x W)) :=
  ttrans (tbpair (tB_yx_xz y))
    (tpush (tF_zy_yx _))

/-- `yxxxW ~ yxxxW` -/
theorem base4_yxxx (W : Word) :
    TTie x y z (Word.tri y x (Word.tri x x W))
      (Word.tri y x (Word.tri x x W)) :=
  trefl _

/-- `yxxyW ~ yxxyW` -/
theorem base4_yxxy (W : Word) :
    TTie x y z (Word.tri y x (Word.tri x y W))
      (Word.tri y x (Word.tri x y W)) :=
  trefl _

/-- `yxyyW ~ yxyyW` -/
theorem base4_yxyy (W : Word) :
    TTie x y z (Word.tri y x (Word.tri y y W))
      (Word.tri y x (Word.tri y y W)) :=
  trefl _

/-- `yxyzW ~ yxyzW` -/
theorem base4_yxyz (W : Word) :
    TTie x y z (Word.tri y x (Word.tri y z W))
      (Word.tri y x (Word.tri y z W)) :=
  trefl _

/-- `yxzzW ~ yxzzW` -/
theorem base4_yxzz (W : Word) :
    TTie x y z (Word.tri y x (Word.tri z z W))
      (Word.tri y x (Word.tri z z W)) :=
  trefl _

/-- `yxzxW ~ yxzxW` -/
theorem base4_yxzx (W : Word) :
    TTie x y z (Word.tri y x (Word.tri z x W))
      (Word.tri y x (Word.tri z x W)) :=
  trefl _

/-- `zzyyW ~ yxxyW` -/
theorem base4_zzyy (W : Word) :
    TTie x y z (Word.tri z z (Word.tri y y W))
      (Word.tri y x (Word.tri x y W)) :=
  ttrans (tbpair (tB_zy_yx z))
    (tF_zy_yx _)

/-- `zzyzW ~ yxyxW` -/
theorem base4_zzyz (W : Word) :
    TTie x y z (Word.tri z z (Word.tri y z W))
      (Word.tri y x (Word.tri y x W)) :=
  ttrans (tbpair (tB_zy_yx z))
    (ttrans (tF_zy_yx _)
    (tpush (tF_xz_yx _)))

/-- `zyxxW ~ yxxxW` -/
theorem base4_zyxx (W : Word) :
    TTie x y z (Word.tri z y (Word.tri x x W))
      (Word.tri y x (Word.tri x x W)) :=
  tF_zy_yx _

/-- `zyxyW ~ yxxyW` -/
theorem base4_zyxy (W : Word) :
    TTie x y z (Word.tri z y (Word.tri x y W))
      (Word.tri y x (Word.tri x y W)) :=
  tF_zy_yx _

/-- `zyyyW ~ yxyyW` -/
theorem base4_zyyy (W : Word) :
    TTie x y z (Word.tri z y (Word.tri y y W))
      (Word.tri y x (Word.tri y y W)) :=
  tF_zy_yx _

/-- `zyyzW ~ yxyzW` -/
theorem base4_zyyz (W : Word) :
    TTie x y z (Word.tri z y (Word.tri y z W))
      (Word.tri y x (Word.tri y z W)) :=
  tF_zy_yx _

/-- `zyzzW ~ yxzzW` -/
theorem base4_zyzz (W : Word) :
    TTie x y z (Word.tri z y (Word.tri z z W))
      (Word.tri y x (Word.tri z z W)) :=
  tF_zy_yx _

/-- `zyzxW ~ yxzxW` -/
theorem base4_zyzx (W : Word) :
    TTie x y z (Word.tri z y (Word.tri z x W))
      (Word.tri y x (Word.tri z x W)) :=
  tF_zy_yx _

/-- `zxzzW ~ yxyxW` -/
theorem base4_zxzz (W : Word) :
    TTie x y z (Word.tri z x (Word.tri z z W))
      (Word.tri y x (Word.tri y x W)) :=
  ttrans (tbpair (tB_xz_yx z))
    (ttrans (tF_zy_yx _)
    (tpush (tF_xz_yx _)))

/-- `zxzxW ~ yxxxW` -/
theorem base4_zxzx (W : Word) :
    TTie x y z (Word.tri z x (Word.tri z x W))
      (Word.tri y x (Word.tri x x W)) :=
  ttrans (tbpair (tB_xz_yx z))
    (tF_zy_yx _)

/-- `xzx ~ yxx` -/
theorem base3_xzx :
    TTie x y z (Word.tri x z x)
      (Word.tri y x x) :=
  tF_xz_yx _

/-- `xzy ~ yxy` -/
theorem base3_xzy :
    TTie x y z (Word.tri x z y)
      (Word.tri y x y) :=
  tF_xz_yx _

/-- `xzz ~ yxz` -/
theorem base3_xzz :
    TTie x y z (Word.tri x z z)
      (Word.tri y x z) :=
  tF_xz_yx _

/-- `xyx ~ yxy` -/
theorem base3_xyx :
    TTie x y z (Word.tri x y x)
      (Word.tri y x y) :=
  ttrans (tB_yx_zy x)
    (tF_xz_yx _)

/-- `xxz ~ yxy` -/
theorem base3_xxz :
    TTie x y z (Word.tri x x z)
      (Word.tri y x y) :=
  ttrans (tB_xz_zy x)
    (tF_xz_yx _)

/-- `yzy ~ yxz` -/
theorem base3_yzy :
    TTie x y z (Word.tri y z y)
      (Word.tri y x z) :=
  tB_zy_xz y

/-- `yyx ~ yxz` -/
theorem base3_yyx :
    TTie x y z (Word.tri y y x)
      (Word.tri y x z) :=
  tB_yx_xz y

/-- `yxx ~ yxx` -/
theorem base3_yxx :
    TTie x y z (Word.tri y x x)
      (Word.tri y x x) :=
  trefl _

/-- `yxy ~ yxy` -/
theorem base3_yxy :
    TTie x y z (Word.tri y x y)
      (Word.tri y x y) :=
  trefl _

/-- `yxz ~ yxz` -/
theorem base3_yxz :
    TTie x y z (Word.tri y x z)
      (Word.tri y x z) :=
  trefl _

/-- `zzy ~ yxx` -/
theorem base3_zzy :
    TTie x y z (Word.tri z z y)
      (Word.tri y x x) :=
  ttrans (tB_zy_yx z)
    (tF_zy_yx _)

/-- `zyx ~ yxx` -/
theorem base3_zyx :
    TTie x y z (Word.tri z y x)
      (Word.tri y x x) :=
  tF_zy_yx _

/-- `zyy ~ yxy` -/
theorem base3_zyy :
    TTie x y z (Word.tri z y y)
      (Word.tri y x y) :=
  tF_zy_yx _

/-- `zyz ~ yxz` -/
theorem base3_zyz :
    TTie x y z (Word.tri z y z)
      (Word.tri y x z) :=
  tF_zy_yx _

/-- `zxz ~ yxx` -/
theorem base3_zxz :
    TTie x y z (Word.tri z x z)
      (Word.tri y x x) :=
  ttrans (tB_xz_yx z)
    (tF_zy_yx _)

end

/-! ## The frame of the prelude's letters

In the frame `(x, y, z) = (A, C, B)`: `A` and `B` dual, `C` self-dual. The centre is written `CA ~ AB ~ BC`, at the
front of every word and at the back. Read plainly, a letter doubled, `AA` or `BB`, is the square of a load and writes no
centre. -/

/-- the centre at the front, in the prelude's letters: `AB.w ~ CA.w` -/
theorem centre_meets_front (w : Word) :
    TTie Word.A Word.C Word.B (Word.tri Word.A Word.B w)
      (Word.tri Word.C Word.A w) :=
  tF_xz_yx _

/-- the centre at the back: `w.AB ~ w.CA` -/
theorem centre_meets_back (w : Word) :
    TTie Word.A Word.C Word.B (Word.tri w Word.A Word.B)
      (Word.tri w Word.C Word.A) :=
  tB_xz_yx w

/-- the centre turns `A` to `B`: `CA.A ~ B.BC` -/
theorem centre_turns_A (P W : Word) :
    TTie Word.A Word.C Word.B (Word.tri Word.C Word.A (Word.tri Word.A P W))
      (Word.tri Word.B Word.B (Word.tri Word.C P W)) :=
  ttrans (tF_yx_zy _)
    (tbpair (tB_yx_zy Word.B))

/-- the centre turns `B` to `C`: `CA.B ~ C.BC` -/
theorem centre_turns_B (P W : Word) :
    TTie Word.A Word.C Word.B (Word.tri Word.C Word.A (Word.tri Word.B P W))
      (Word.tri Word.C Word.B (Word.tri Word.C P W)) :=
  tbpair (tB_xz_zy Word.C)

/-- the centre turns `C` to `A`: `CA.C ~ A.BC` -/
theorem centre_turns_C (P W : Word) :
    TTie Word.A Word.C Word.B (Word.tri Word.C Word.A (Word.tri Word.C P W))
      (Word.tri Word.A Word.B (Word.tri Word.C P W)) :=
  tF_yx_xz _

/-- the mirror exchanges `A` and `B` -/
theorem mirror_AB : TDual Word.A Word.C Word.B Word.A Word.B := TDual.xz Word.A Word.C Word.B

/-- the mirror keeps `C` -/
theorem mirror_C : TDual Word.A Word.C Word.B Word.C Word.C := TDual.yy Word.A Word.C Word.B

/-- the mirror carries the centre `AB` at the front to the centre `AB` at the back -/
theorem mirror_centre_front {w w' : Word} (h : TDual Word.A Word.C Word.B w w') :
    TDual Word.A Word.C Word.B (Word.tri Word.A Word.B w) (Word.tri w' Word.A Word.B) := front_dual_xz h

end Tristar3

#print axioms Tristar3.load_x
#print axioms Tristar3.load_y
#print axioms Tristar3.load_z
#print axioms Tristar3.ok_xx
#print axioms Tristar3.ok_xy
#print axioms Tristar3.ok_yy
#print axioms Tristar3.ok_yz
#print axioms Tristar3.ok_zz
#print axioms Tristar3.ok_zx
#print axioms Tristar3.pass_xz
#print axioms Tristar3.pass_xy
#print axioms Tristar3.pass_xx
#print axioms Tristar3.pass_yz
#print axioms Tristar3.pass_yy
#print axioms Tristar3.pass_yx
#print axioms Tristar3.pass_zz
#print axioms Tristar3.pass_zy
#print axioms Tristar3.pass_zx
#print axioms Tristar3.pass_ex
#print axioms Tristar3.base4_xzxx
#print axioms Tristar3.base4_xzxy
#print axioms Tristar3.base4_xzyy
#print axioms Tristar3.base4_xzyz
#print axioms Tristar3.base4_xzzz
#print axioms Tristar3.base4_xzzx
#print axioms Tristar3.base4_xyxx
#print axioms Tristar3.base4_xyxy
#print axioms Tristar3.base4_xxzz
#print axioms Tristar3.base4_xxzx
#print axioms Tristar3.base4_yzyy
#print axioms Tristar3.base4_yzyz
#print axioms Tristar3.base4_yyxx
#print axioms Tristar3.base4_yyxy
#print axioms Tristar3.base4_yxxx
#print axioms Tristar3.base4_yxxy
#print axioms Tristar3.base4_yxyy
#print axioms Tristar3.base4_yxyz
#print axioms Tristar3.base4_yxzz
#print axioms Tristar3.base4_yxzx
#print axioms Tristar3.base4_zzyy
#print axioms Tristar3.base4_zzyz
#print axioms Tristar3.base4_zyxx
#print axioms Tristar3.base4_zyxy
#print axioms Tristar3.base4_zyyy
#print axioms Tristar3.base4_zyyz
#print axioms Tristar3.base4_zyzz
#print axioms Tristar3.base4_zyzx
#print axioms Tristar3.base4_zxzz
#print axioms Tristar3.base4_zxzx
#print axioms Tristar3.base3_xzx
#print axioms Tristar3.base3_xzy
#print axioms Tristar3.base3_xzz
#print axioms Tristar3.base3_xyx
#print axioms Tristar3.base3_xxz
#print axioms Tristar3.base3_yzy
#print axioms Tristar3.base3_yyx
#print axioms Tristar3.base3_yxx
#print axioms Tristar3.base3_yxy
#print axioms Tristar3.base3_yxz
#print axioms Tristar3.base3_zzy
#print axioms Tristar3.base3_zyx
#print axioms Tristar3.base3_zyy
#print axioms Tristar3.base3_zyz
#print axioms Tristar3.base3_zxz
#print axioms Tristar3.centre_meets_front
#print axioms Tristar3.centre_meets_back
#print axioms Tristar3.centre_turns_A
#print axioms Tristar3.centre_turns_B
#print axioms Tristar3.centre_turns_C
#print axioms Tristar3.mirror_AB
#print axioms Tristar3.mirror_C
#print axioms Tristar3.mirror_centre_front
