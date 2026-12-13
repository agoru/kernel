module

public import Rho3

/-!
# The odd part of the dual braid monoid of three strands: the proofs

**A bridge**, read in the model of `bridge/`. `kernel` is the theorem of `bridge/Rho3.lean`, which reads the kernel's
tie through the free model of the centre tie (`bridge/Free3.lean`, `free`). `onto` is `ev_dec` of
`bridge/Free3.lean` at the frame of the letters, the decoded right comb of a string of odd length. `odd` is proved here,
by the induction that `Spelled` states: a letter has a string of one generator, and the act joins three strings of odd
length into one.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-- a string of odd length, a generator and a string of odd length, joined, have odd length -/
theorem oddL_mid : ∀ {a : List G}, OddL a → ∀ (g : G) {b : List G}, OddL b → OddL (a ++ g :: b)
  | _, OddL.one a, g, _, hb => OddL.two a g hb
  | _, OddL.two a1 a2 ha, g, _, hb => OddL.two a1 a2 (oddL_mid ha g hb)

/-- three strings of odd length, joined, have odd length -/
theorem oddL_app3 {c : List G} (hc : OddL c) :
    ∀ {b : List G}, OddL b → ∀ {a : List G}, OddL a → OddL (a ++ b ++ c)
  | _, OddL.one b1, a, ha => by
    rw [app_assoc]
    exact oddL_mid ha b1 hc
  | _, OddL.two b1 b2 (r := r) hr, a, ha => by
    have e : a ++ (b1 :: b2 :: r) ++ c = a ++ [b1, b2] ++ r ++ c := by
      rw [app_assoc a [b1, b2] r]
      rfl
    rw [e]
    exact oddL_app3 hc hr (oddL_mid ha b1 (OddL.one b2))

/-- the string of every word written from the letters has odd length -/
theorem odd {u : Word} (hu : Spelled Word.A Word.C Word.B u) : OddL (ev .x .z .y u).1 :=
  hu (fun w => OddL (ev .x .z .y w).1)
    (fun _ hl => hl (fun w => OddL (ev .x .z .y w).1) (OddL.one .x) (OddL.one .y) (OddL.one .z))
    (fun _ _ _ hu hc hv => oddL_app3 hv hc hu)

/-- every string of odd length is the string of a word written from the letters -/
theorem onto {s : List G} (h : OddL s) : ∃ (u : Word), Spelled Word.A Word.C Word.B u ∧ (ev .x .z .y u).1 = s :=
  ⟨_, ev_dec frame_ACB h⟩

end Tristar3.Bridge

#print axioms Tristar3.Bridge.kernel
#print axioms Tristar3.Bridge.odd
#print axioms Tristar3.Bridge.onto
