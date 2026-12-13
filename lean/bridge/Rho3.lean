module

public import Starred3

/-!
# Bridge: the map `ρ` from the plain writing to the starred writing (Proposition `prop:rho`, Theorem `thm:kernel`)

**A bridge**, as `Free3`: Lean's core library, facts of the model, no axiom.

**The frame.** Every statement is at the frame of the letters, `(x, y, z) = (A, C, B)`, whose written words are the
closed terms of the three letters and the act. There the duality is a map of words, `D`, read off a word's own Church form with
the first two letters exchanged and every act read backwards: `D A = B`, `D B = A`, `D C = C`,
`D [u c w] = [D w, D c, D u]`, and `D (D w) = w` at every word, each by `rfl`.

**The map `ρ`** (`ψ` in `Starred3`). It applies the duality to the content of every middle place: `ρ a = a` at a
letter and `ρ [u c w] = [ρ u, (ρ c)*, ρ w]`. It is read off a word's own Church form at pairs, the image and the
image's mirror: `ρ` takes the first, `ρM` the second, a letter goes to the pair of it and its dual, and the act on
pairs is `(p, p') (q, q') (r, r') -> ([p q' r], [r' q p'])`. So `ρ [u c w] = [ρ u, ρM c, ρ w]` and
`ρM [u c w] = [ρM w, ρ c, ρM u]` at every word, by `rfl`, and on a written word `ρM u = D (ρ u)` (`rhoM_dual`).

**What is proved.**
- `rho_tri_dual`: on written words `ρ [u c w] = [ρ u, D (ρ c), ρ w]`, the definition of `prop:rho`;
- `rho_rho`: `ρ` is an involution of the written words; `rho_dual`, `rho_tdual`: it commutes with the duality, as a
  map on written words and as the frame's relation `TDual` at every word; `rho_spelled`: it keeps written words;
- `rho_plain`: the plain tie `TTie` carries into the starred centre tie `TTieS`: `u ~ v` gives `ρ u ~ ρ v`, at
  every word, by induction on the plain tie: the nesting tie goes to the lift and the centre rule, the front and
  back clauses to the starred ones;
- `rho_starred`: the starred centre tie carries into the plain tie, at every word, by the same computation read
  backwards;
- `rho_iff`, `rho_iffS`: on written words, `u ~ v` in the plain tie exactly when `ρ u ~ ρ v` in the starred, and
  the other way round (**Proposition `prop:rho`**);
- `KTie`, the kernel's tie as `def:words` writes it: the rules of a tie, closure under `D`, the front clause and the
  first nesting tie; `ttie_dual`: the plain tie is closed under `D`; `ktie_ttie`, `ttie_ktie`: `KTie` is the plain
  tie;
- `rho_kernel`: **Proposition `prop:rho`** for `KTie`;
- `kernel` (**Theorem `thm:kernel`**): two written words are tied by the kernel's tie exactly when their strings are
  equal in `M`, from `free` at the frame of the letters;
- `ev_rho_tri`, `free_starred`: the string of `ρ u` reads every middle place of `u` through `φ`, and two written words
  are tied by the starred centre tie exactly when the strings of their images are equal in `M`.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## The duality of the frame of the letters, as a map -/

/-- the duality at the frame of the letters: `A <-> B`, `C` kept, every act read backwards -/
noncomputable def dualW (w : Word) : Word := fun X a b c t => w X b a c (fun p q r => t r q p)

theorem dualW_A : dualW Word.A = Word.B := rfl

theorem dualW_B : dualW Word.B = Word.A := rfl

theorem dualW_C : dualW Word.C = Word.C := rfl

theorem dualW_tri (u c w : Word) : dualW (Word.tri u c w) = Word.tri (dualW w) (dualW c) (dualW u) := rfl

/-- the duality is an involution, at every word -/
theorem dualW_dualW (w : Word) : dualW (dualW w) = w := rfl

/-- on a written word the map is the frame's duality -/
theorem dualW_tdual {w : Word} (h : Spelled Word.A Word.C Word.B w) : TDual Word.A Word.C Word.B w (dualW w) :=
  h (fun w => TDual Word.A Word.C Word.B w (dualW w))
    (fun _ hl => hl (fun l => TDual Word.A Word.C Word.B l (dualW l))
      (TDual.xz _ _ _) (TDual.yy _ _ _) (TDual.zx _ _ _))
    (fun _ _ _ hu hc hw => TDual.tri hu hc hw)

/-! ## The map `ρ` -/

/-- the act on pairs, a word's image and the image's mirror -/
def actR {X : Type} (t : X → X → X → X) (p q r : X × X) : X × X := (t p.1 q.2 r.1, t r.2 q.1 p.2)

/-- `ρ`: the content of every middle place read through the duality -/
noncomputable def rho (u : Word) : Word := fun X a b c t => (u (X × X) (a, b) (b, a) (c, c) (actR t)).1

/-- `ρM`: the mirror of `ρ` -/
noncomputable def rhoM (u : Word) : Word := fun X a b c t => (u (X × X) (a, b) (b, a) (c, c) (actR t)).2

theorem rho_A : rho Word.A = Word.A := rfl

theorem rho_B : rho Word.B = Word.B := rfl

theorem rho_C : rho Word.C = Word.C := rfl

theorem rhoM_A : rhoM Word.A = Word.B := rfl

theorem rhoM_B : rhoM Word.B = Word.A := rfl

theorem rhoM_C : rhoM Word.C = Word.C := rfl

theorem rho_tri (u c w : Word) : rho (Word.tri u c w) = Word.tri (rho u) (rhoM c) (rho w) := rfl

theorem rhoM_tri (u c w : Word) : rhoM (Word.tri u c w) = Word.tri (rhoM w) (rho c) (rhoM u) := rfl

section
variable {u v : Word}

/-- on a written word, `ρM` is the dual of `ρ` -/
theorem rhoM_dual (h : Spelled Word.A Word.C Word.B u) : rhoM u = dualW (rho u) :=
  h (fun u => rhoM u = dualW (rho u))
    (fun _ hl => hl (fun l => rhoM l = dualW (rho l)) rfl rfl rfl)
    (fun u c w hu hc hw => by
      show Word.tri (rhoM w) (rho c) (rhoM u) = Word.tri (dualW (rho w)) (dualW (rhoM c)) (dualW (rho u))
      rw [hu, hc, hw]
      rfl)

/-- **the definition of `prop:rho`**: on a written middle word, `ρ [u c w] = [ρ u, (ρ c)*, ρ w]` -/
theorem rho_tri_dual (u w : Word) {c : Word} (hc : Spelled Word.A Word.C Word.B c) :
    rho (Word.tri u c w) = Word.tri (rho u) (dualW (rho c)) (rho w) := by
  rw [rho_tri, rhoM_dual hc]

/-- **`ρ` is an involution** of the written words, and so is `ρM` -/
theorem rho_rho (h : Spelled Word.A Word.C Word.B u) : rho (rho u) = u ∧ rhoM (rhoM u) = u :=
  h (fun u => rho (rho u) = u ∧ rhoM (rhoM u) = u)
    (fun _ hl => hl (fun l => rho (rho l) = l ∧ rhoM (rhoM l) = l) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (fun u c w hu hc hw => ⟨by
        show Word.tri (rho (rho u)) (rhoM (rhoM c)) (rho (rho w)) = Word.tri u c w
        rw [hu.1, hc.2, hw.1], by
        show Word.tri (rhoM (rhoM u)) (rho (rho c)) (rhoM (rhoM w)) = Word.tri u c w
        rw [hu.2, hc.1, hw.2]⟩)

/-- **`ρ` commutes with the duality**, on written words -/
theorem rho_dual (h : Spelled Word.A Word.C Word.B u) :
    rho (dualW u) = dualW (rho u) ∧ rhoM (dualW u) = dualW (rhoM u) :=
  h (fun u => rho (dualW u) = dualW (rho u) ∧ rhoM (dualW u) = dualW (rhoM u))
    (fun _ hl => hl (fun l => rho (dualW l) = dualW (rho l) ∧ rhoM (dualW l) = dualW (rhoM l))
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
    (fun u c w hu hc hw => ⟨by
        show Word.tri (rho (dualW w)) (rhoM (dualW c)) (rho (dualW u))
          = Word.tri (dualW (rho w)) (dualW (rhoM c)) (dualW (rho u))
        rw [hu.1, hc.2, hw.1], by
        show Word.tri (rhoM (dualW u)) (rho (dualW c)) (rhoM (dualW w))
          = Word.tri (dualW (rhoM u)) (dualW (rho c)) (dualW (rhoM w))
        rw [hu.2, hc.1, hw.2]⟩)

/-- **`ρ` commutes with the frame's duality**, as a relation, at every word -/
theorem rho_tdual (h : TDual Word.A Word.C Word.B u v) :
    TDual Word.A Word.C Word.B (rho u) (rho v) ∧ TDual Word.A Word.C Word.B (rhoM u) (rhoM v) :=
  h (fun u v => TDual Word.A Word.C Word.B (rho u) (rho v) ∧ TDual Word.A Word.C Word.B (rhoM u) (rhoM v))
    ⟨TDual.xz _ _ _, TDual.zx _ _ _⟩ ⟨TDual.zx _ _ _, TDual.xz _ _ _⟩ ⟨TDual.yy _ _ _, TDual.yy _ _ _⟩
    (fun hu hc hw => ⟨TDual.tri hu.1 hc.2 hw.1, TDual.tri hw.2 hc.1 hu.2⟩)

/-- `ρ` keeps the written words -/
theorem rho_spelled (h : Spelled Word.A Word.C Word.B u) :
    Spelled Word.A Word.C Word.B (rho u) ∧ Spelled Word.A Word.C Word.B (rhoM u) :=
  h (fun u => Spelled Word.A Word.C Word.B (rho u) ∧ Spelled Word.A Word.C Word.B (rhoM u))
    (fun _ hl => hl (fun l => Spelled Word.A Word.C Word.B (rho l) ∧ Spelled Word.A Word.C Word.B (rhoM l))
      ⟨fun _ k _ => k _ leg_x, fun _ k _ => k _ leg_z⟩ ⟨fun _ k _ => k _ leg_y, fun _ k _ => k _ leg_y⟩
      ⟨fun _ k _ => k _ leg_z, fun _ k _ => k _ leg_x⟩)
    (fun _ _ _ hu hc hw => ⟨fun Q k t => t _ _ _ (hu.1 Q k t) (hc.2 Q k t) (hw.1 Q k t),
      fun Q k t => t _ _ _ (hw.2 Q k t) (hc.1 Q k t) (hu.2 Q k t)⟩)

/-! ## The two transports -/

/-- **the plain tie carries into the starred centre tie**: tied words have tied images under `ρ` and under `ρM`, at
every word -/
theorem rho_plain (h : TTie Word.A Word.C Word.B u v) :
    TTieS Word.A Word.C Word.B (rho u) (rho v) ∧ TTieS Word.A Word.C Word.B (rhoM u) (rhoM v) :=
  h (fun u v => TTieS Word.A Word.C Word.B (rho u) (rho v) ∧ TTieS Word.A Word.C Word.B (rhoM u) (rhoM v))
    (fun _ => ⟨treflS _, treflS _⟩)
    (fun h k => ⟨tmeetS h.1 k.1, tmeetS h.2 k.2⟩)
    (fun hu hc hv => ⟨tcongS hu.1 hc.2 hv.1, tcongS hv.2 hc.1 hu.2⟩)
    (fun a b c d e => ⟨ttransS (tliftS (rho a) (rhoM b) (rho c) (rhoM d) (rho e))
        (tbackS (tcentreS (rho a) (rhoM d) (rho c) (rhoM b) (rho e))),
      tbackS (tcentreS (rhoM e) (rho b) (rhoM c) (rho d) (rhoM a))⟩)
    (fun a b c d e => ⟨tcentreS (rho a) (rhoM d) (rho c) (rhoM b) (rho e),
      ttransS (tcentreS (rhoM e) (rho b) (rhoM c) (rho d) (rhoM a))
        (tbackS (tliftS (rhoM e) (rho d) (rhoM c) (rho b) (rhoM a)))⟩)
    (fun w => ⟨tF1S (rho w), tB1S (rhoM w)⟩)
    (fun w => ⟨tF2S (rho w), tB2S (rhoM w)⟩)
    (fun w => ⟨tbackS (tB2S (rho w)), tbackS (tF2S (rhoM w))⟩)
    (fun w => ⟨tbackS (tB1S (rho w)), tbackS (tF1S (rhoM w))⟩)

/-- **the starred centre tie carries into the plain tie**: tied words have tied images under `ρ` and under `ρM`, at
every word -/
theorem rho_starred (h : TTieS Word.A Word.C Word.B u v) :
    TTie Word.A Word.C Word.B (rho u) (rho v) ∧ TTie Word.A Word.C Word.B (rhoM u) (rhoM v) :=
  h (fun u v => TTie Word.A Word.C Word.B (rho u) (rho v) ∧ TTie Word.A Word.C Word.B (rhoM u) (rhoM v))
    (fun _ => ⟨trefl _, trefl _⟩)
    (fun h k => ⟨tmeet h.1 k.1, tmeet h.2 k.2⟩)
    (fun hu hc hv => ⟨tcong hu.1 hc.2 hv.1, tcong hv.2 hc.1 hu.2⟩)
    (fun a b c d e => ⟨tlift (rho a) (rhoM b) (rho c) (rhoM d) (rho e),
      tback (tlift (rhoM e) (rho d) (rhoM c) (rho b) (rhoM a))⟩)
    (fun c d e f g => ⟨tN23 (rho c) (rhoM f) (rho e) (rhoM d) (rho g),
      tback (tN12 (rhoM g) (rho d) (rhoM e) (rho f) (rhoM c))⟩)
    (fun w => ⟨tF1 (rho w), tback (tB2 (rhoM w))⟩)
    (fun w => ⟨tF2 (rho w), tback (tB1 (rhoM w))⟩)
    (fun w => ⟨tback (tB2 (rho w)), tF1 (rhoM w)⟩)
    (fun w => ⟨tback (tB1 (rho w)), tF2 (rhoM w)⟩)

/-- **Proposition `prop:rho`**: two written words are tied by the plain tie exactly when their images under `ρ` are
tied by the starred centre tie -/
theorem rho_iff (hu : Spelled Word.A Word.C Word.B u) (hv : Spelled Word.A Word.C Word.B v) :
    TTie Word.A Word.C Word.B u v ↔ TTieS Word.A Word.C Word.B (rho u) (rho v) :=
  ⟨fun h => (rho_plain h).1, fun h => by
    have k := (rho_starred h).1
    rw [(rho_rho hu).1, (rho_rho hv).1] at k
    exact k⟩

/-- and the other way round: two written words are tied by the starred centre tie exactly when their images under
`ρ` are tied by the plain tie -/
theorem rho_iffS (hu : Spelled Word.A Word.C Word.B u) (hv : Spelled Word.A Word.C Word.B v) :
    TTieS Word.A Word.C Word.B u v ↔ TTie Word.A Word.C Word.B (rho u) (rho v) :=
  ⟨fun h => (rho_starred h).1, fun h => by
    have k := (rho_plain h).1
    rw [(rho_rho hu).1, (rho_rho hv).1] at k
    exact k⟩

/-! ## The kernel's tie of `def:words` is the plain tie -/

/-- the plain tie is closed under the duality, at every word -/
theorem ttie_dual (h : TTie Word.A Word.C Word.B u v) : TTie Word.A Word.C Word.B (dualW u) (dualW v) :=
  h (fun u v => TTie Word.A Word.C Word.B (dualW u) (dualW v))
    (fun _ => trefl _)
    (fun h k => tmeet h k)
    (fun hu hc hv => tcong hv hc hu)
    (fun a b c d e => tback (tN23 (dualW e) (dualW d) (dualW c) (dualW b) (dualW a)))
    (fun a b c d e => tback (tN12 (dualW e) (dualW d) (dualW c) (dualW b) (dualW a)))
    (fun w => tback (tB2 (dualW w)))
    (fun w => tback (tB1 (dualW w)))
    (fun w => tback (tF2 (dualW w)))
    (fun w => tback (tF1 (dualW w)))

end

/-- **the kernel's tie**, as `def:words` writes it at the frame of the letters: reflexive, Euclidean, a congruence,
closed under the duality, generated by the front clause `[y x w] ~ [x z w] ~ [z y w]` and the nesting tie
`[[a b c] d e] ~ [a [b c d] e]` -/
def KTie (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ {u v : Word}, R u v → R (dualW u) (dualW v)) →
    (∀ (w : Word), R (Word.tri Word.C Word.A w) (Word.tri Word.A Word.B w)) →
    (∀ (w : Word), R (Word.tri Word.A Word.B w) (Word.tri Word.B Word.C w)) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    R u v

section
variable {u v : Word}

/-- the kernel's tie is inside the plain tie -/
theorem ktie_ttie (h : KTie u v) : TTie Word.A Word.C Word.B u v :=
  h (TTie Word.A Word.C Word.B) trefl tmeet tcong ttie_dual tF1 tF2 tN12

theorem kback {a b : Word} (h : KTie a b) : KTie b a :=
  fun R r m g d f1 f2 n => m (h R r m g d f1 f2 n) (r a)

/-- the plain tie is inside the kernel's tie: the back clause and the second nesting tie are the duals of the front
clause and the first nesting tie -/
theorem ttie_ktie (h : TTie Word.A Word.C Word.B u v) : KTie u v :=
  h KTie
    (fun w _ r _ _ _ _ _ _ => r w)
    (fun h k R r m g d f1 f2 n => m (h R r m g d f1 f2 n) (k R r m g d f1 f2 n))
    (fun hu hc hv R r m g d f1 f2 n => g (hu R r m g d f1 f2 n) (hc R r m g d f1 f2 n) (hv R r m g d f1 f2 n))
    (fun a b c d e _ _ _ _ _ _ _ n => n a b c d e)
    (fun a b c d e => kback (fun _ _ _ _ dl _ _ n => dl (n (dualW e) (dualW d) (dualW c) (dualW b) (dualW a))))
    (fun w _ _ _ _ _ f1 _ _ => f1 w)
    (fun w _ _ _ _ _ _ f2 _ => f2 w)
    (fun w => kback (fun _ _ _ _ dl _ f2 _ => dl (f2 (dualW w))))
    (fun w => kback (fun _ _ _ _ dl f1 _ _ => dl (f1 (dualW w))))

/-- **Theorem `thm:kernel`**: two written words are tied by the kernel's tie exactly when their strings are equal in
`M = <x, y, z | yx = xz = zy>` -/
theorem kernel (hu : Spelled Word.A Word.C Word.B u) (hv : Spelled Word.A Word.C Word.B v) :
    KTie u v ↔ MEq (ev .x .z .y u).1 (ev .x .z .y v).1 :=
  ⟨fun h => (free frame_ACB hu hv).1 (ktie_ttie h), fun h => ttie_ktie ((free frame_ACB hu hv).2 h)⟩

/-- **Proposition `prop:rho`** for the kernel's tie as `def:words` writes it -/
theorem rho_kernel (hu : Spelled Word.A Word.C Word.B u) (hv : Spelled Word.A Word.C Word.B v) :
    KTie u v ↔ TTieS Word.A Word.C Word.B (rho u) (rho v) :=
  ⟨fun h => (rho_iff hu hv).1 (ktie_ttie h), fun h => ttie_ktie ((rho_iff hu hv).2 h)⟩

/-- the string of an image reads its middle place through `φ`: on a written middle word,
`ev (ρ [u c w]) = ev (ρ u) φ(ev (ρ c)) ev (ρ w)` -/
theorem ev_rho_tri (u w : Word) {c : Word} (hc : Spelled Word.A Word.C Word.B c) :
    (ev .x .z .y (rho (Word.tri u c w))).1
      = (ev .x .z .y (rho u)).1 ++ phiL (ev .x .z .y (rho c)).1 ++ (ev .x .z .y (rho w)).1 := by
  rw [rho_tri_dual u w hc]
  show (ev .x .z .y (rho u)).1 ++ (ev .x .z .y (dualW (rho c))).1 ++ (ev .x .z .y (rho w)).1 = _
  rw [spelled_dual frame_ACB (rho_spelled hc).1 (dualW_tdual (rho_spelled hc).1)]

/-- the starred centre tie, read through `ρ`: two written words are tied exactly when the strings of their images are
equal in `M`, the strings that read every middle place through `φ` (`ev_rho_tri`) -/
theorem free_starred (hu : Spelled Word.A Word.C Word.B u) (hv : Spelled Word.A Word.C Word.B v) :
    TTieS Word.A Word.C Word.B u v ↔ MEq (ev .x .z .y (rho u)).1 (ev .x .z .y (rho v)).1 :=
  (rho_iffS hu hv).trans (free frame_ACB (rho_spelled hu).1 (rho_spelled hv).1)

end

#print axioms dualW_A
#print axioms dualW_B
#print axioms dualW_C
#print axioms dualW_tri
#print axioms dualW_dualW
#print axioms dualW_tdual
#print axioms rho_A
#print axioms rho_B
#print axioms rho_C
#print axioms rhoM_A
#print axioms rhoM_B
#print axioms rhoM_C
#print axioms rho_tri
#print axioms rhoM_tri
#print axioms rhoM_dual
#print axioms rho_tri_dual
#print axioms rho_rho
#print axioms rho_dual
#print axioms rho_tdual
#print axioms rho_spelled
#print axioms rho_plain
#print axioms rho_starred
#print axioms rho_iff
#print axioms rho_iffS
#print axioms ttie_dual
#print axioms ktie_ttie
#print axioms kback
#print axioms ttie_ktie
#print axioms kernel
#print axioms rho_kernel
#print axioms ev_rho_tri
#print axioms free_starred

end Tristar3.Bridge
