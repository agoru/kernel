module

/-! The whitelist's own cases of the three claims (`whitelist.py`, `claims`), one each: this file is not `prelude`, so
it imports Lean's core library (claim 3); it declares an inductive type of words, and a theorem names its recursor
(claim 2); and a theorem takes a tie as a premise and concludes a proposition that is no tie (claim 1). `whitelist.py`
builds it beside the command, reads it with the command apart from the other cases, and fails unless each claim finds
its case here, and claim 2 does not find the case of claim 1. -/

@[expose] public section

namespace WhitelistClaims

/-- claim 2: an inductive type of words -/
inductive Word where
  | x : Word
  | tri : Word → Word → Word → Word

/-- claim 2: a theorem by the recursor of that type -/
theorem byRec (P : Word → Prop) (hx : P Word.x) (ht : ∀ a b c, P a → P b → P c → P (Word.tri a b c)) (w : Word) :
    P w :=
  Word.rec hx (fun a b c ha hb hc => ht a b c ha hb hc) w

/-- claim 1: a tie as a premise, and a conclusion that is no tie -/
theorem notTie {W : Type} {K : W → W → Prop} (Q : Prop) (u : W) (_ : K u u) (q : Q) : Q := q

end WhitelistClaims
