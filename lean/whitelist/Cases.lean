module

prelude

/-! The whitelist's own cases: statements written by hand over a signature of their own, each with the verdict and
the marks that `cases.tsv` writes for it. `whitelist.py` builds this file beside the command, reads it with the
command, the laws being those `cases.tsv` marks `law`, and fails on any verdict or mark that is not the one written.
The file imports nothing. -/

@[expose] public section

namespace WhitelistCases

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

/-! The laws: reflexivity, symmetry, transitivity, the nest moved to the third place, and an exchange read as itself. -/

include meet nest pullF in
theorem refl (u : Word) : K u u :=
  pullF (tri u u u) u u u (meet _ _ _ (nest u u u u u) (nest u u u u u))
include meet nest pullF in
theorem symm {a b : Word} (h : K a b) : K b a :=
  meet b a b (refl pullF meet nest b) h
include meet nest pullF in
theorem trans {a b c : Word} (h1 : K a b) (h2 : K b c) : K a c :=
  meet a c b h1 (symm pullF meet nest h2)
include carry pullF pullB meet nest in
theorem n23 (a b c d e : Word) : K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  pullB a a _ _ (trans pullF meet nest
    (trans pullF meet nest (nest a (tri b c d) e a a) (carry _ _ a a (nest b c d e a)))
    (symm pullF meet nest (nest a b (tri c d e) a a)))
theorem legLaw {p q r : Word} (h : K (tri p q (tri q q q)) (tri q q (tri q r q))) :
    K (tri p q (tri q q q)) (tri q q (tri q r q)) := h

/-! Premises beyond the lines that one law derives: no nesting. -/

/-- the nest moved to the third place, at a letter, for every four words -/
theorem lift {x : Word} (h : ∀ a b d e : Word, K (tri a (tri b x d) e) (tri a b (tri x d e))) (u : Word) :
    K (tri u (tri u x u) u) (tri u u (tri x u u)) := h u u u u
/-- the meet read with a common source: the meet, each premise turned -/
theorem euclid (e : ∀ s a c : Word, K s a → K s c → K a c) {u v : Word} (h : K u v) : K v v := e u v v h h
/-- an exchange at the letters, under a quantifier over a word it does not name -/
theorem legLetters {F B T : Word} (h : ∀ _w : Word, K (tri B T (tri T T T)) (tri T T (tri T F T))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) := h F

/-! Premises no law derives: nested. -/

/-- a power of a letter is a neutral -/
theorem neutral {x : Word} (h : ∀ w : Word, K (tri x x w) w) (u : Word) : K (tri x x u) u := h u
/-- an exchange at every three words: an exchange at the premise's own variables is no line -/
theorem allLegs (h : ∀ p q r : Word, K (tri p q (tri q q q)) (tri q q (tri q r q))) (x : Word) :
    K (tri x x (tri x x x)) (tri x x (tri x x x)) := h x x x

/-! Named conclusions: read unfolded. -/

/-- a tie by another name -/
def Tie (u v : Word) : Prop := K u v
include meet nest pullF in
/-- a chain whose conclusion is a named tie -/
theorem tieRefl (u : Word) : Tie (K := K) u u := refl pullF meet nest u
/-- a premise hidden in a named conclusion -/
def Hid (F T : Word) : Prop := (∀ a b : Word, K a b) → K T F
/-- a collapse rule whose premise is hidden in its named conclusion -/
theorem hid {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) : Hid (K := K) F T :=
  fun h => h T F

/-- the same, the named formula made irreducible once the rule is proved -/
def HidI (F T : Word) : Prop := (∀ a b : Word, K a b) → K T F
/-- a collapse rule whose premise is hidden in an irreducible named conclusion -/
theorem hidI {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) : HidI (K := K) F T :=
  fun h => h T F
attribute [irreducible] HidI

/-! Collapse rules. -/

/-- a premise that ties two letters -/
theorem letterTie {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (h : K T F) : K T F := h
/-- a premise that ties two letters through an abstraction applied: a function of words in a premise, which fails as in a
conclusion -/
theorem letterRedex {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : K ((fun x : Word => x) T) F) : K T F := h
/-- a named word that is its argument -/
noncomputable def idw (x : Word) : Word := x
/-- a premise that ties two letters through a named word -/
theorem letterNamed {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : K (idw T) F) : K T F := h
/-- a named word that is its argument, made irreducible once the rule below is proved -/
noncomputable def idwI (x : Word) : Word := x
/-- a premise that ties two letters through a named word made irreducible -/
theorem letterIrreducible {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : K (idwI T) F) : K T F := h
attribute [irreducible] idwI
include pullF in
/-- two words of three letters with one front pair tied: the pull in front collapses the letters -/
theorem frontPair {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : K (tri T T T) (tri T T F)) : K T F := pullF T T T F h

/-! A `let` of a written word in a statement: notation, read unfolded. Any other `let` in a statement fails. -/

include meet nest pullF in
/-- a `let` before the tie at the end -/
theorem letChain (u : Word) : let w := tri u u u; K w w := refl pullF meet nest _
include pullF in
/-- the collapse of `frontPair`, its words named by `let`s in a premise and before the conclusion: a premise read
only once unfolded -/
theorem letFrontPair {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : let t3 := tri T T T; K t3 (tri T T F)) : let t := T; K t F := pullF T T T F h
include meet nest pullF in
/-- twenty `let`s, each word the act at three copies of the one before: each word read once, not at each of its
three to the twentieth places -/
theorem letDeep {F B T : Word} :
    let w0 := tri T F B; let w1 := tri w0 w0 w0; let w2 := tri w1 w1 w1; let w3 := tri w2 w2 w2;
    let w4 := tri w3 w3 w3; let w5 := tri w4 w4 w4; let w6 := tri w5 w5 w5; let w7 := tri w6 w6 w6;
    let w8 := tri w7 w7 w7; let w9 := tri w8 w8 w8; let w10 := tri w9 w9 w9; let w11 := tri w10 w10 w10;
    let w12 := tri w11 w11 w11; let w13 := tri w12 w12 w12; let w14 := tri w13 w13 w13; let w15 := tri w14 w14 w14;
    let w16 := tri w15 w15 w15; let w17 := tri w16 w16 w16; let w18 := tri w17 w17 w17; let w19 := tri w18 w18 w18;
    let w20 := tri w19 w19 w19; K w20 w20 :=
  refl pullF meet nest _
include meet nest pullF in
/-- a `let` of a proposition -/
theorem letProp (u : Word) : let p := K u u; p := refl pullF meet nest u
include meet nest pullF in
/-- a `let` of a proof inside a word of a premise -/
theorem letInner (u : Word) (_h : K (let _p := refl pullF meet nest u; u) u) : K u u := refl pullF meet nest u
include meet nest pullF in
/-- a `let` of a word that is no written word, an abstraction over a hypothesis applied, which the statement does not
use: fails by the `let` alone -/
theorem letHyp (u : Word) : let _w := (fun (_ : K u u) => tri u u u) (refl pullF meet nest u); K u u :=
  refl pullF meet nest _
include meet nest pullF in
/-- the same value in a `let` of a premise, where the `let`s of a premise are read (`unletWords`): unused, so that
read unfolded it leaves nothing, and it fails by that `let` alone -/
theorem letHypPrem (u : Word) (_h : let _w := (fun (_ : K u u) => tri u u u) (refl pullF meet nest u); K u u) :
    K u u :=
  refl pullF meet nest u
include meet nest pullF in
/-- a `let` of a word that is no written word: an abstraction applied. It fails also as an abstraction of a word,
so it pins neither reading alone (`letHyp` pins the `let`) -/
theorem letRedex (u : Word) : let w := (fun x : Word => tri x x x) u; K w w := refl pullF meet nest _

/-! A failure: a proposition bound inside a proof. -/

theorem church (r : ∀ w : Word, K w w) (u : Word) : K u u := (fun (Q : Prop) (_ : Q) => r u) (K u u) (r u)

/-! Functions of words: a `fun` over a word whose body is no proof is a context, a Church term, and fails; a `fun` over a
word whose body is a proof is the proof at a word variable, and passes. -/

/-- a lemma over any act of its own -/
theorem anyAct {A : Word → Word → Word → Word} (h : ∀ u : Word, K (A u u u) u) (u : Word) : K (A u u u) u := h u
/-- the lemma read at the reversed act, passed as a function of words: fails -/
theorem mirrorAct (h : ∀ u : Word, K (tri u u u) u) (u : Word) : K (tri u u u) u :=
  anyAct (A := fun a b c => tri c b a) h u
/-- the same, inside an abstraction over a word that eta-reduces to an application: read at what it reduces to, fails -/
theorem etaMirror (h : ∀ u : Word, K (tri u u u) u) (u : Word) : K (tri u u u) u :=
  (fun v => anyAct (A := fun a b c => tri c b a) h v) u
/-- the same, the abstraction passed as an argument: fails -/
theorem etaMirror2 (h : ∀ u : Word, K (tri u u u) u) (u : Word) : K (tri u u u) u :=
  (fun (g : ∀ v : Word, K (tri v v v) v) => g u) (fun v => anyAct (A := fun a b c => tri c b a) h v)
/-- an abstraction that eta-reduces, a function of words in the type of its inner binder, which the reduction removes:
fails -/
theorem etaType (f : ∀ v : Word, K (tri v v v) v → K (tri v v v) v) (h : ∀ u : Word, K (tri u u u) u) (u : Word) :
    K (tri u u u) u :=
  (fun (v : Word) (q : K ((fun a => tri a a a) v) v) => f v q) u (h u)
/-- a lemma over any relation of its own -/
theorem anyRel {R : Word → Word → Prop} (h : ∀ u : Word, R u u) (u : Word) : R u u := h u
/-- the lemma read at a relation written as a function of words: fails -/
theorem relFun (h : ∀ u : Word, K (tri u u u) (tri u u u)) (u : Word) : K (tri u u u) (tri u u u) :=
  anyRel (R := fun a b => K (tri a a a) (tri b b b)) h u
include meet nest pullF in
/-- a `fun` over a word whose body is a proof: passes -/
theorem proofFun (u : Word) : K u u := (fun (h : ∀ w : Word, K w w) => h u) (fun w => refl pullF meet nest w)

/-! Words as functions of a proof: a `fun` over a hypothesis whose body is a word, applied, beta-reduces to a word,
which by proof irrelevance cannot depend on the proof; but no word is written so, and it fails, in a conclusion, a
premise or a proof; and so does a named word or formula with a hypothesis among its parameters. -/

include meet nest pullF in
/-- in a conclusion: fails -/
theorem hypWord (u : Word) : K ((fun (_ : K u u) => tri u u u) (refl pullF meet nest u)) (tri u u u) :=
  refl pullF meet nest _
include meet nest pullF in
/-- in a premise: fails -/
theorem hypWordPremise (u : Word) (h : K ((fun (_ : K u u) => tri u u u) (refl pullF meet nest u)) u) :
    K (tri u u u) u := h
include meet nest pullF in
/-- in a proof: fails -/
theorem hypWordProof (u : Word) : K (tri u u u) (tri u u u) :=
  refl pullF meet nest ((fun (_ : K u u) => tri u u u) (refl pullF meet nest u))
/-- a named word with a hypothesis among its parameters: fails -/
noncomputable def hypNamedWord (u : Word) (_ : K u u) : Word := tri u u u
/-- a named formula with a hypothesis among its parameters: fails -/
def hypNamedFormula (u : Word) (_ : K u u) : Prop := K u u

end WhitelistCases

end
