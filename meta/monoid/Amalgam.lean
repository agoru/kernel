module

public import Solvable

/-!
# Bridge: the group modulo the sixth power is the amalgam of `S₃` and `ℤ/6` over `ℤ/2`

**A bridge**: this file is not a kernel file. `G0`, the group of the prelude modulo `L`, is read on strings (`REq` of
`Group0`): the six cube clauses and `a^6 = 1`.

* `bw p`, a product of cubes of letters for each permutation `p` of the letters: `bw_mul` and `bw_inj`, the cubes of the
  letters generate a copy of `S₃` in `G0`, the cube of `a` the transposition `tau a` that fixes `a`; and `x_six`, the
  letter `x` has order six. The two groups share `x^3`.
* `amalgam`: **a homomorphism of `S₃` into any group and an element `c` whose cube is the image of the transposition of
  `x` extend to `G0`, `x` going to `c`, in exactly one way**. So `G0` is the free product of `S₃` and `ℤ/6` with `ℤ/2`
  amalgamated.
-/

set_option linter.constructorNameAsVariable false

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## The two groups in `G0` -/

/-- the products of cubes multiply as the permutations of the letters -/
theorem bw_mul (p q : Pm) : REq (bw p ++ bw q) (bw (Pm.comp p q)) := by
  refine req_iff.2 ?_
  rw [elt_app, elt_bw, elt_bw, elt_bw]
  rfl

/-- two products of cubes with two permutations are apart in `G0` -/
theorem bw_inj {p q : Pm} (h : REq (bw p) (bw q)) : p = q := by
  have k := req_iff.1 h
  rw [elt_bw, elt_bw] at k
  exact congrArg El.q k

/-- the product of cubes of a transposition is a cube -/
theorem bw_tau (a : G) : REq [a, a, a] (bw (tau a)) := by
  refine req_iff.2 ?_
  rw [elt_bw]
  cases a <;> rfl

/-- `x` has order six in `G0`: the string of `n` letters `x`, `n` at most five, is the empty string only at `n = 0` -/
theorem x_six : REq [.x, .x, .x, .x, .x, .x] [] ∧ ¬ REq [.x] [] ∧ ¬ REq [.x, .x] [] ∧ ¬ REq [.x, .x, .x] [] ∧
    ¬ REq [.x, .x, .x, .x] [] ∧ ¬ REq [.x, .x, .x, .x, .x] [] := by
  refine ⟨req_iff.2 rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have k := req_iff.1 h
  · exact Pm.noConfusion (congrArg El.q k)
  · exact Bool.noConfusion (congrArg (fun e : El => e.h.isEmpty) k)
  · exact Pm.noConfusion (congrArg El.q k)
  · exact Bool.noConfusion (congrArg (fun e : El => e.h.isEmpty) k)
  · exact Pm.noConfusion (congrArg El.q k)

/-! ## The two groups generate `G0` with no other relation -/

section
variable {A : Type} (g : Gp A) (f : Pm → A) (c : A)

/-- a permutation that takes `x` to the letter -/
def kp : G → Pm
  | .x => .e
  | .y => .tz
  | .z => .ty

/-- the conjugate of `c` by the image of a permutation -/
def cp (p : Pm) : A := g.cj (f p) c

variable {g f c}

theorem hom_e (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) : f .e = g.one := by
  have h : g.mul (f .e) (f .e) = g.mul (f .e) g.one := by
    rw [← hf, g.mul_one]
    rfl
  exact g.cancel_l h

theorem cj_unit (a : A) : g.cj g.one a = a := by
  show g.mul g.one (g.mul a (g.mul (g.inv g.one) g.one)) = a
  rw [g.one_mul, g.inv_mul, g.mul_one]

theorem cp_mul (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) (p q : Pm) :
    g.cj (f p) (cp g f c q) = cp g f c (Pm.comp p q) := by
  show g.cj (f p) (g.cj (f q) c) = g.cj (f (Pm.comp p q)) c
  rw [g.cj_cj, hf]

theorem f_inv (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) (p : Pm) : f (ip p) = g.inv (f p) :=
  g.inv_uniq (by rw [← hf, ip_r, hom_e hf])

theorem cj_f (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) (p q : Pm) :
    g.cj (f p) (f q) = f (Pm.comp p (Pm.comp q (ip p))) := by
  show g.mul (f p) (g.mul (f q) (g.mul (g.inv (f p)) g.one)) = _
  rw [g.mul_one, ← f_inv hf, ← hf, ← hf]

theorem cj_comm {k a : A} (h : g.mul k a = g.mul a k) : g.cj k a = a := by
  show g.mul k (g.mul a (g.mul (g.inv k) g.one)) = a
  rw [g.mul_one, ← g.assoc, h, g.assoc, g.mul_inv, g.mul_one]

theorem pr_cons3 (a b : A) : g.pr [a, a, a, b] = g.mul (g.pr [a, a, a]) b :=
  (g.pr_app [a, a, a] [b]).trans (congrArg (g.mul _) (g.pr_one b))

/-- `c` passes its cube -/
theorem cp_tx (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) (hc : g.pr [c, c, c] = f .tx) (p : Pm) :
    cp g f c (Pm.comp p .tx) = cp g f c p := by
  have h : cp g f c .tx = cp g f c .e := by
    show g.cj (f .tx) c = g.cj (f .e) c
    rw [hom_e hf, cj_unit, ← hc]
    exact cj_comm (pr_cons3 c c).symm
  rw [← cp_mul hf, h, cp_mul hf, comp_e]

/-- the cube of a conjugate of `c` is the image of a transposition -/
theorem cp_cube (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) (hc : g.pr [c, c, c] = f .tx) (a : G) :
    g.pr [cp g f c (kp a), cp g f c (kp a), cp g f c (kp a)] = f (tau a) := by
  have h : g.pr [cp g f c (kp a), cp g f c (kp a), cp g f c (kp a)] = g.cj (f (kp a)) (g.pr [c, c, c]) :=
    (g.cj_pr (f (kp a)) [c, c, c]).symm
  rw [h, hc, cj_f hf]
  cases a <;> rfl

theorem cp_rel (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) (hc : g.pr [c, c, c] = f .tx) {u v : List G}
    (h : RRel u v) : g.pr (u.map fun a => cp g f c (kp a)) = g.pr (v.map fun a => cp g f c (kp a)) := by
  cases h with
  | cube a b =>
    show g.mul (cp g f c (kp b)) (g.pr [cp g f c (kp a), cp g f c (kp a), cp g f c (kp a)]) =
      g.pr [cp g f c (kp a), cp g f c (kp a), cp g f c (kp a), cp g f c (kp (G.tws a b))]
    rw [pr_cons3, cp_cube hf hc, cj_pass (f (tau a)), cp_mul hf]
    have e : cp g f c (Pm.comp (tau a) (kp (G.tws a b))) = cp g f c (kp b) := by
      cases a <;> cases b
      · exact cp_tx hf hc .e
      · exact cp_tx hf hc .tz
      · exact cp_tx hf hc .ty
      · rfl
      · exact cp_tx hf hc .tz
      · rfl
      · rfl
      · rfl
      · exact cp_tx hf hc .ty
    rw [e]
  | lap a =>
    show g.pr ([cp g f c (kp a), cp g f c (kp a), cp g f c (kp a)] ++ [cp g f c (kp a), cp g f c (kp a), cp g f c (kp a)]) =
      g.one
    rw [g.pr_app, cp_cube hf hc, ← hf, ← hom_e hf]
    cases a <;> rfl

/-- a map of the letters that holds the relations holds every equality of `G0` -/
theorem req_pr {X : G → A} (h : ∀ u v : List G, RRel u v → g.pr (u.map X) = g.pr (v.map X)) {u v : List G}
    (k : REq u v) : g.pr (u.map X) = g.pr (v.map X) := by
  induction k with
  | refl l => rfl
  | rel l r k => rw [map_app, map_app, map_app, map_app, g.pr_app, g.pr_app, g.pr_app, g.pr_app, h _ _ k]
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

variable (g f c) in
/-- a map `X` of the letters into a group gives a homomorphism of `G0` that is `f` on the products of cubes and takes `x`
to `c` -/
def Ext (X : G → A) : Prop :=
  (∀ u v : List G, REq u v → g.pr (u.map X) = g.pr (v.map X)) ∧ (∀ p : Pm, g.pr ((bw p).map X) = f p) ∧ X .x = c

/-- **`G0` is the amalgam of `S₃` and `ℤ/6` over `ℤ/2`**: a homomorphism `f` of the permutations of the letters into a
group and an element `c` with `c^3 = f (tau x)` extend to `G0` in exactly one way -/
theorem amalgam (hf : ∀ p q, f (Pm.comp p q) = g.mul (f p) (f q)) (hc : g.pr [c, c, c] = f .tx) :
    ∃ X : G → A, Ext g f c X ∧ ∀ X' : G → A, Ext g f c X' → ∀ a, X' a = X a := by
  have hx : cp g f c .e = c := by
    show g.cj (f .e) c = c
    rw [hom_e hf, cj_unit]
  have h6 : ∀ a b : G, g.pr [cp g f c (kp a), cp g f c (kp a), cp g f c (kp a), cp g f c (kp b), cp g f c (kp b),
      cp g f c (kp b)] = f (Pm.comp (tau a) (tau b)) := fun a b => by
    rw [hf, ← cp_cube hf hc a, ← cp_cube hf hc b]
    exact g.pr_app [_, _, _] [_, _, _]
  refine ⟨fun a => cp g f c (kp a), ⟨fun u v k => req_pr (fun _ _ h => cp_rel hf hc h) k, fun p => ?_, hx⟩, ?_⟩
  · cases p
    · exact (hom_e hf).symm
    · exact cp_cube hf hc .x
    · exact cp_cube hf hc .y
    · exact cp_cube hf hc .z
    · exact h6 .x .y
    · exact h6 .y .x
  · intro X' ⟨hr, hp, hx'⟩ a
    have two : ∀ (b : G) (p : Pm), REq [b] (bw p ++ ([.x] ++ bw p)) → X' b = g.mul (f p) (g.mul c (f p)) := by
      intro b p k
      have e := hr _ _ k
      rw [map_app, map_app, g.pr_app, g.pr_app, hp] at e
      change g.pr [X' b] = g.mul (f p) (g.mul (g.pr [X' .x]) (f p)) at e
      rw [g.pr_one, g.pr_one, hx'] at e
      exact e
    have back : ∀ p : Pm, ip p = p → cp g f c p = g.mul (f p) (g.mul c (f p)) := by
      intro p e
      show g.mul (f p) (g.mul c (g.mul (g.inv (f p)) g.one)) = _
      rw [g.mul_one, ← f_inv hf, e]
    cases a
    · exact hx'.trans hx.symm
    · exact (two .y .tz (req_iff.2 rfl)).trans (back .tz rfl).symm
    · exact (two .z .ty (req_iff.2 rfl)).trans (back .ty rfl).symm

end

#print axioms bw_mul
#print axioms bw_inj
#print axioms bw_tau
#print axioms x_six
#print axioms hom_e
#print axioms cj_unit
#print axioms cp_mul
#print axioms f_inv
#print axioms cj_f
#print axioms cj_comm
#print axioms pr_cons3
#print axioms cp_tx
#print axioms cp_cube
#print axioms cp_rel
#print axioms req_pr
#print axioms amalgam

end Tristar3.Bridge
