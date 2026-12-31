module

public import MetaSheets

/-! # Metatheorems: the pairing of the clauses by their pivots, the one that the twelve maps keep

**A metatheorem**. Statements about the six exchanges and the maps of the letters, proved by ordinary mathematics,
never a step of a derivation (the header of `MetaLines`).

The exchange with front `p`, pivot `q` and back `r`, three different letters (`IsCl`), is the tie
`[p q [q q q]] ~ [q q [q r q]]` (`clTie`), and on strings the cube clause `p qqq ~ qqq r` (`clStr`). The twelve maps of
the letters are the six relabellings, each a one to one map `σ` of the letters, and these followed by reading
backwards. A relabelling takes the exchange `(p, q, r)` to `(σ p, σ q, σ r)`, as a tie and as strings (`clRelab`,
`clTie_relab`, `clStr_relab`); reading backwards takes the strings `p qqq ~ qqq r` to `qqq p ~ r qqq`, the strings of
the exchange `(r, q, p)` with the two sides exchanged (`clRev`, `clStr_rev`).

Here a map of the exchanges with no fixed point, `P`, taking each exchange to another (`IsCl`), stands for a pairing;
a matching of the six, one of the fifteen, is such a map that is its own inverse. It is kept by a map when `P`
commutes with it. The pairing by the pivots, each exchange with the other of its pivot, is `clRev`, and
the twelve maps keep it (`pairing_kept`). It is the only one: a map of the exchanges that commutes with the six
relabellings and with reading backwards, and takes no exchange to itself, is `clRev` (`pairing_unique`).
-/

@[expose] public section

namespace Tristar3.Meta

/-- an exchange: front, pivot and back three different letters -/
def IsCl (c : L3 × L3 × L3) : Prop := c.1 ≠ c.2.1 ∧ c.2.1 ≠ c.2.2 ∧ c.1 ≠ c.2.2

/-- the exchange as the prelude writes it, `[p q [q q q]] ~ [q q [q r q]]` -/
def clTie (c : L3 × L3 × L3) : Tm × Tm :=
  (.tri c.1.tm c.2.1.tm (.tri c.2.1.tm c.2.1.tm c.2.1.tm), .tri c.2.1.tm c.2.1.tm (.tri c.2.1.tm c.2.2.tm c.2.1.tm))

/-- the exchange on strings, the cube clause `p qqq ~ qqq r` -/
def clStr (c : L3 × L3 × L3) : List L3 × List L3 :=
  ([c.1, c.2.1, c.2.1, c.2.1], [c.2.1, c.2.1, c.2.1, c.2.2])

/-- a relabelling of the exchange -/
def clRelab (σ : L3 → L3) (c : L3 × L3 × L3) : L3 × L3 × L3 := (σ c.1, σ c.2.1, σ c.2.2)

/-- the exchange read backwards, and the other exchange of its pivot: front and back exchanged -/
def clRev (c : L3 × L3 × L3) : L3 × L3 × L3 := (c.2.2, c.2.1, c.1)

/-- a word relabelled: each letter `a` read as `σ a` -/
def Tm.relab (σ : L3 → L3) (w : Tm) : Tm := w.ev Tm.tri (σ .F).tm (σ .B).tm (σ .T).tm Tm.v

theorem tm_relab (σ : L3 → L3) : ∀ a : L3, Tm.relab σ a.tm = (σ a).tm
  | .F => rfl
  | .B => rfl
  | .T => rfl

/-- a relabelling takes the tie of an exchange to the tie of the relabelled exchange -/
theorem clTie_relab (σ : L3 → L3) (c : L3 × L3 × L3) :
    Tm.relab σ (clTie c).1 = (clTie (clRelab σ c)).1 ∧ Tm.relab σ (clTie c).2 = (clTie (clRelab σ c)).2 := by
  obtain ⟨p, q, r⟩ := c
  constructor
  · show Tm.tri (Tm.relab σ p.tm) (Tm.relab σ q.tm)
        (.tri (Tm.relab σ q.tm) (Tm.relab σ q.tm) (Tm.relab σ q.tm)) = _
    rw [tm_relab, tm_relab]
    rfl
  · show Tm.tri (Tm.relab σ q.tm) (Tm.relab σ q.tm)
        (.tri (Tm.relab σ q.tm) (Tm.relab σ r.tm) (Tm.relab σ q.tm)) = _
    rw [tm_relab, tm_relab]
    rfl

/-- a relabelling takes the strings of an exchange to those of the relabelled exchange -/
theorem clStr_relab (σ : L3 → L3) (c : L3 × L3 × L3) :
    (clStr c).1.map σ = (clStr (clRelab σ c)).1 ∧ (clStr c).2.map σ = (clStr (clRelab σ c)).2 :=
  ⟨rfl, rfl⟩

/-- reading backwards takes the strings of an exchange to those of `clRev`, the two sides exchanged -/
theorem clStr_rev (c : L3 × L3 × L3) :
    (clStr c).1.reverse = (clStr (clRev c)).2 ∧ (clStr c).2.reverse = (clStr (clRev c)).1 :=
  ⟨rfl, rfl⟩

/-- the pairing by the pivots takes each exchange to another and is its own inverse, so it is a matching; it commutes
with every relabelling, and reading backwards on the exchanges is the pairing itself: the twelve maps keep it -/
theorem pairing_kept :
    (∀ c, IsCl c → IsCl (clRev c) ∧ (clRev c = c → False)) ∧
    (∀ σ : L3 → L3, ∀ c, clRev (clRelab σ c) = clRelab σ (clRev c)) ∧ (∀ c, clRev (clRev c) = c) := by
  refine ⟨?_, fun _ _ => rfl, fun _ => rfl⟩
  intro c hc
  obtain ⟨p, q, r⟩ := c
  obtain ⟨hpq, hqr, hpr⟩ := hc
  refine ⟨⟨fun e => hqr e.symm, fun e => hpq e.symm, fun e => hpr e.symm⟩, fun e => ?_⟩
  exact hpr (congrArg Prod.fst e).symm

/-- the relabelling that takes `(B, T, F)` to the exchange `(p, q, r)` -/
def sigOf (c : L3 × L3 × L3) : L3 → L3
  | .B => c.1
  | .T => c.2.1
  | .F => c.2.2

theorem sigOf_inj (c : L3 × L3 × L3) (hc : IsCl c) : ∀ a b : L3, sigOf c a = sigOf c b → a = b := by
  obtain ⟨p, q, r⟩ := c
  obtain ⟨hpq, hqr, hpr⟩ := hc
  intro a b e
  cases a <;> cases b
  · rfl
  · exact (hpr e.symm).elim
  · exact (hqr e.symm).elim
  · exact (hpr e).elim
  · rfl
  · exact (hpq e).elim
  · exact (hqr e).elim
  · exact (hpq e.symm).elim
  · rfl

theorem sigOf_c0 (c : L3 × L3 × L3) : clRelab (sigOf c) (.B, .T, .F) = c := rfl

/-- the pairing by the pivots is the only one that the twelve maps keep: a map of the exchanges that takes each to
another and commutes with the six relabellings and with reading backwards is `clRev` -/
theorem pairing_unique (P : L3 × L3 × L3 → L3 × L3 × L3) (hcl : ∀ c, IsCl c → IsCl (P c))
    (hne : ∀ c, IsCl c → P c = c → False)
    (hσ : ∀ σ : L3 → L3, (∀ a b, σ a = σ b → a = b) → ∀ c, IsCl c → P (clRelab σ c) = clRelab σ (P c))
    (hrev : ∀ c, IsCl c → P (clRev c) = clRev (P c)) : ∀ c, IsCl c → P c = clRev c := by
  have h0 : IsCl (.B, .T, .F) := ⟨(fun e => nomatch e), (fun e => nomatch e), (fun e => nomatch e)⟩
  -- the value at (B, T, F) decides every value
  have hall : ∀ c, IsCl c → P c = clRelab (sigOf c) (P (.B, .T, .F)) := by
    intro c hc
    have := hσ (sigOf c) (sigOf_inj c hc) (.B, .T, .F) h0
    rw [sigOf_c0] at this
    exact this
  -- reading backwards at (B, T, F): the relabelling exchanging B and F fixes the value read backwards
  have hd := hrev (.B, .T, .F) h0
  have h1 : IsCl (clRev (.B, .T, .F)) := ⟨(fun e => nomatch e), (fun e => nomatch e),
    (fun e => nomatch e)⟩
  rw [hall _ h1] at hd
  have hd0 := hcl _ h0
  have hn0 := hne _ h0
  have key : P (.B, .T, .F) = (.F, .T, .B) := by
    revert hd hd0 hn0
    obtain ⟨p, q, r⟩ := P (.B, .T, .F)
    intro hd hd0 hn0
    obtain ⟨hpq, hqr, hpr⟩ := hd0
    cases p <;> cases q <;> cases r
    · exact (hpq rfl).elim
    · exact (hpq rfl).elim
    · exact (hpq rfl).elim
    · exact (hpr rfl).elim
    · exact (hqr rfl).elim
    · exact absurd hd (fun e => nomatch congrArg Prod.fst e)
    · exact (hpr rfl).elim
    · rfl
    · exact (hqr rfl).elim
    · exact (hqr rfl).elim
    · exact (hpr rfl).elim
    · exact absurd hd (fun e => nomatch congrArg Prod.fst e)
    · exact (hpq rfl).elim
    · exact (hpq rfl).elim
    · exact (hpq rfl).elim
    · exact (hn0 rfl).elim
    · exact (hpr rfl).elim
    · exact (hqr rfl).elim
    · exact (hqr rfl).elim
    · exact absurd hd (fun e => nomatch congrArg Prod.fst e)
    · exact (hpr rfl).elim
    · exact absurd hd (fun e => nomatch congrArg Prod.fst e)
    · exact (hqr rfl).elim
    · exact (hpr rfl).elim
    · exact (hpq rfl).elim
    · exact (hpq rfl).elim
    · exact (hpq rfl).elim
  intro c hc
  rw [hall c hc, key]
  rfl

#print axioms tm_relab
#print axioms clTie_relab
#print axioms clStr_relab
#print axioms clStr_rev
#print axioms pairing_kept
#print axioms sigOf_inj
#print axioms sigOf_c0
#print axioms pairing_unique

end Tristar3.Meta
