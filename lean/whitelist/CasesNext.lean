module

prelude
public import Cases

/-! The whitelist's own cases, a module that imports another (`Cases.lean`): a chain whose proof names a chain of that
module. Its row of imports is the one the fence is tried on: `whitelist.py` reads this module as gated, once with
`Cases` gated, where the fence must say nothing, and once with `Cases` semantic, where it must say that this module
imports it, although every declaration it names there passes. -/

@[expose] public section

namespace WhitelistCases

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)

include pushM pullM sym nest trans in
/-- a chain that names the chain `refl` of the other module -/
theorem carriedRefl (u a c : Word) : K (tri a u c) (tri a u c) :=
  pushM _ _ a c (refl pullM sym nest trans u)

end WhitelistCases

end
