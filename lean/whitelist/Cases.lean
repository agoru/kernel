module

prelude

/-! The whitelist's own cases: statements written by hand over a signature of their own, each with the verdict and
the marks that `cases.tsv` writes for it. `whitelist.py` builds this file beside the command, reads it with the
command, the laws being those `cases.tsv` marks `law`, and fails on any verdict or mark that is not the one written.
The file imports nothing. -/

@[expose] public section

namespace WhitelistCases

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)

/-! The laws: reflexivity, symmetry, transitivity, the outer associativity, the letter-free lines of the eleven that the
prelude does not write (the two pulls, the meet), the nest moved to the third place, and an exchange read as itself. -/

include pullM sym nest trans in
theorem refl (u : Word) : K u u :=
  pullM (tri u u u) u u u (trans _ _ _ (nest u u u u u) (sym _ _ (nest u u u u u)))
include sym in
theorem symm {a b : Word} (h : K a b) : K b a :=
  sym a b h
include trans in
theorem transTie {a b c : Word} (h1 : K a b) (h2 : K b c) : K a c :=
  trans a b c h1 h2
include sym trans in
theorem meetOf (a b c : Word) (h1 : K a c) (h2 : K b c) : K a b :=
  trans a c b h1 (sym b c h2)
include nest tsen trans in
theorem glueOf (a b l d e : Word) : K (tri (tri a b l) d e) (tri a b (tri l d e)) :=
  trans _ _ _ (nest a b l d e) (tsen a b l d e)
include pushM pullM sym nest trans in
theorem pullFOf (a b u v : Word) (h : K (tri a b u) (tri a b v)) : K u v :=
  pullM (tri a a b) a u v (trans _ _ _ (nest a a b u a) (trans _ _ _ (pushM _ _ a a h) (sym _ _ (nest a a b v a))))
include pushM pullM sym tsen trans in
theorem pullBOf (a b u v : Word) (h : K (tri u a b) (tri v a b)) : K u v :=
  pullM b (tri a b b) u v (trans _ _ _ (sym _ _ (tsen b u a b b)) (trans _ _ _ (pushM _ _ b b h) (tsen b v a b b)))
include tsen in
theorem n23 (a b c d e : Word) : K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  tsen a b c d e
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
include pullM sym nest trans in
/-- a chain whose conclusion is a named tie -/
theorem tieRefl (u : Word) : Tie (K := K) u u := refl pullM sym nest trans u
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
include pushM pullM sym nest trans in
/-- two words of three letters with one front pair tied: the pull in front collapses the letters -/
theorem frontPair {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : K (tri T T T) (tri T T F)) : K T F :=
  pullFOf pushM pullM sym nest trans T T T F h

include pullM in
/-- two words of three letters tied but for the middle one: the pull from between collapses the letters -/
theorem middlePair {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : K (tri T T T) (tri T F T)) : K T F := pullM T T T F h

include pushM pullM sym tsen trans in
/-- two exchanges at a fourth word `X`, which the printed statement leaves out: they alone give the conclusion, by the
meet at their common right side and the pull behind -/
theorem hiddenLetter {F B T X : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (hB : K (tri B F (tri F F F)) (tri F F (tri F X F))) (hT : K (tri T F (tri F F F)) (tri F F (tri F X F)))
    (_h : K T (tri F F F)) : K B T :=
  pullBOf pushM pullM sym tsen trans F (tri F F F) B T (trans _ _ _ hB (sym _ _ hT))
include pushM pullM sym tsen trans in
/-- a premise that ties two letters in a context read through one exchange: the exchange `[T F [F F F]] ~ [F F [F B F]]`
with its front letter read as `B`, so the two letters `B` and `T` at the front of one word -/
theorem restated {F B T : Word} (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (h : K (tri B F (tri F F F)) (tri F F (tri F B F))) : K B T :=
  pullBOf pushM pullM sym tsen trans F (tri F F F) B T (trans _ _ _ h (sym _ _ eTFB))
include pushM pullM sym tsen trans in
/-- the same through a word `w` tied to `B` (the second premise the exchange read backwards, so no exchange at `w`): the
second premise ties two letters in a context given the first, not alone -/
theorem restatedTwo {F B T w : Word} (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (h1 : K B w) (h2 : K (tri F F (tri F B F)) (tri w F (tri F F F))) : K B T :=
  trans B w T h1 (sym T w (pullBOf pushM pullM sym tsen trans F (tri F F F) T w (trans _ _ _ eTFB h2)))
include pushM pullM sym nest tsen trans in
/-- an exchange read behind, at every word: `[r q [q q q]] ~ [q q [q p q]]` with the word `v` in front of it and its last
letter pulled off -/
theorem behindOf {p q r : Word} (e : K (tri r q (tri q q q)) (tri q q (tri q p q))) (v : Word) :
    K (tri (tri v q q) q p) (tri (tri v r q) q q) :=
  have front {a b : Word} (h : K a b) : K (tri q v a) (tri q v b) :=
    pullM q q _ _ (trans _ _ _ (sym _ _ (nest q q v a q)) (trans _ _ _ (pushM _ _ (tri q q v) q h) (nest q q v b q)))
  have move (a b c : Word) : K (tri q (tri (tri v a b) c q) q) (tri q v (tri a b (tri c q q))) :=
    trans _ _ _ (tsen q (tri v a b) c q q) (tsen q v a b (tri c q q))
  pullM q q _ _ (trans _ _ _ (trans _ _ _ (tsen q (tri v q q) q p q) (tsen q v q q (tri q p q)))
    (trans _ _ _ (front (sym _ _ e)) (sym _ _ (move r q q))))
include pushM pullM sym nest tsen trans in
/-- `restated` read backwards: the exchange read behind gives the letters `B` and `T` at the end of one word -/
theorem restatedMirror {F B T : Word} (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (h : K (tri (tri F F F) F B) (tri (tri F B F) F F)) : K B T :=
  pullFOf pushM pullM sym nest trans (tri F F F) F B T
    (trans _ _ _ h (sym _ _ (behindOf pushM pullM sym nest tsen trans eBFT F)))
include pushM pullM sym nest tsen trans in
/-- a word `w` tied to a letter, and an exchange read behind with `w` in the place of that letter: the second premise ties
two letters in a context given the first (`GroupRules.twolen_word_TF` read backwards) -/
theorem wordMirror {F B T v w : Word} (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (h1 : K T w) (h2 : K (tri (tri v F F) F w) (tri (tri v w F) F F)) : K B T :=
  have push {a b : Word} (h : K a b) : K (tri a F F) (tri b F F) :=
    pullM F F _ _ (trans _ _ _ (tsen F a F F F) (trans _ _ _ (pushM _ _ F (tri F F F) h) (sym _ _ (tsen F b F F F))))
  trans B w T (pullFOf pushM pullM sym nest trans (tri v F F) F B w
    (trans _ _ _ (behindOf pushM pullM sym nest tsen trans eTFB v)
      (trans _ _ _ (push (pushM T w v F h1)) (sym _ _ h2)))) (sym T w h1)
include pushM pullM sym nest tsen trans in
/-- a premise that ties two letters in a context, given the first, once the bracket in the middle of a word is moved to the
third place: `[F [F F F] B] ~ [F F [F F B]]`, and `X` is `[F F T]` -/
theorem nestToThird {F B T X : Word} (_eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (h1 : K X (tri F F T)) (h2 : K (tri F (tri F F F) B) (tri F F X)) : K B T :=
  have front {a b : Word} (h : K a b) : K (tri F F a) (tri F F b) :=
    pullM F F _ _ (trans _ _ _ (sym _ _ (nest F F F a F)) (trans _ _ _ (pushM _ _ (tri F F F) F h) (nest F F F b F)))
  pullFOf pushM pullM sym nest trans F (tri F F F) B T
    (trans _ _ _ h2 (trans _ _ _ (front h1) (sym _ _ (tsen F F F F T))))
include pushM pullM tsen trans in
/-- the same once the bracket at the third place is moved to the middle: `[F F [B F T]] ~ [F [F B F] T]`, and `X` is
`[F T F]` -/
theorem nestFromThird {F B T X : Word} (_eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (h1 : K X (tri F T F)) (h2 : K (tri F F (tri B F T)) (tri F X T)) : K B T :=
  pullM F F _ _ (pullM F T _ _ (trans _ _ _ (tsen F F B F T) (trans _ _ _ h2 (pushM _ _ F T h1))))
include pushM pullM sym nest tsen trans in
/-- two premises that meet only through pulls inside: the pull in front gives `F ~ u`, the pull behind `T ~ u`. No
premise is a context of two letters given the other with no pull, so the rule is not marked `letter-context`: a pull
inside is not read -/
theorem pullInside {F B T u : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h1 : K (tri T T F) (tri T T u)) (h2 : K (tri T B B) (tri u B B)) : K F T :=
  trans F u T (pullFOf pushM pullM sym nest trans T T F u h1) (sym T u (pullBOf pushM pullM sym tsen trans B B T u h2))
include pushM pullM sym nest tsen trans in
/-- the same at the letters `W`, `B`, `T`: its printed statement reads `W` as a word, and leaves out its exchanges -/
theorem renamedLetters {W B T u : Word} (_eBTW : K (tri B T (tri T T T)) (tri T T (tri T W T)))
    (h1 : K (tri T T W) (tri T T u)) (h2 : K (tri T B B) (tri u B B)) : K W T :=
  trans W u T (pullFOf pushM pullM sym nest trans T T W u h1) (sym T u (pullBOf pushM pullM sym tsen trans B B T u h2))

/-! A `let` of a written word in a statement: notation, read unfolded. Any other `let` in a statement fails. -/

include pullM sym nest trans in
/-- a `let` before the tie at the end -/
theorem letChain (u : Word) : let w := tri u u u; K w w := refl pullM sym nest trans _
include pushM pullM sym nest trans in
/-- the collapse of `frontPair`, its words named by `let`s in a premise and before the conclusion: a premise read
only once unfolded -/
theorem letFrontPair {F B T : Word} (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (h : let t3 := tri T T T; K t3 (tri T T F)) : let t := T; K t F :=
  pullFOf pushM pullM sym nest trans T T T F h
include pullM sym nest trans in
/-- twenty `let`s, each word the act at three copies of the one before: each word read once, not at each of its
three to the twentieth places -/
theorem letDeep {F B T : Word} :
    let w0 := tri T F B; let w1 := tri w0 w0 w0; let w2 := tri w1 w1 w1; let w3 := tri w2 w2 w2;
    let w4 := tri w3 w3 w3; let w5 := tri w4 w4 w4; let w6 := tri w5 w5 w5; let w7 := tri w6 w6 w6;
    let w8 := tri w7 w7 w7; let w9 := tri w8 w8 w8; let w10 := tri w9 w9 w9; let w11 := tri w10 w10 w10;
    let w12 := tri w11 w11 w11; let w13 := tri w12 w12 w12; let w14 := tri w13 w13 w13; let w15 := tri w14 w14 w14;
    let w16 := tri w15 w15 w15; let w17 := tri w16 w16 w16; let w18 := tri w17 w17 w17; let w19 := tri w18 w18 w18;
    let w20 := tri w19 w19 w19; K w20 w20 :=
  refl pullM sym nest trans _
include pullM sym nest trans in
/-- a `let` of a proposition -/
theorem letProp (u : Word) : let p := K u u; p := refl pullM sym nest trans u
include pullM sym nest trans in
/-- a `let` of a proof inside a word of a premise -/
theorem letInner (u : Word) (_h : K (let _p := refl pullM sym nest trans u; u) u) : K u u := refl pullM sym nest trans u
include pullM sym nest trans in
/-- a `let` of a word that is no written word, an abstraction over a hypothesis applied, which the statement does not
use: fails by the `let` alone -/
theorem letHyp (u : Word) : let _w := (fun (_ : K u u) => tri u u u) (refl pullM sym nest trans u); K u u :=
  refl pullM sym nest trans _
include pullM sym nest trans in
/-- the same value in a `let` of a premise, where the `let`s of a premise are read (`unletWords`): unused, so that
read unfolded it leaves nothing, and it fails by that `let` alone -/
theorem letHypPrem (u : Word) (_h : let _w := (fun (_ : K u u) => tri u u u) (refl pullM sym nest trans u); K u u) :
    K u u :=
  refl pullM sym nest trans u
include pullM sym nest trans in
/-- a `let` of a word that is no written word: an abstraction applied. It fails also as an abstraction of a word,
so it pins neither reading alone (`letHyp` pins the `let`) -/
theorem letRedex (u : Word) : let w := (fun x : Word => tri x x x) u; K w w := refl pullM sym nest trans _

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
include pullM sym nest trans in
/-- a `fun` over a word whose body is a proof: passes -/
theorem proofFun (u : Word) : K u u := (fun (h : ∀ w : Word, K w w) => h u) (fun w => refl pullM sym nest trans w)

/-! Words as functions of a proof: a `fun` over a hypothesis whose body is a word, applied, beta-reduces to a word,
which by proof irrelevance cannot depend on the proof; but no word is written so, and it fails, in a conclusion, a
premise or a proof; and so does a named word or formula with a hypothesis among its parameters. -/

include pullM sym nest trans in
/-- in a conclusion: fails -/
theorem hypWord (u : Word) : K ((fun (_ : K u u) => tri u u u) (refl pullM sym nest trans u)) (tri u u u) :=
  refl pullM sym nest trans _
include pullM sym nest trans in
/-- in a premise: fails -/
theorem hypWordPremise (u : Word) (h : K ((fun (_ : K u u) => tri u u u) (refl pullM sym nest trans u)) u) :
    K (tri u u u) u := h
include pullM sym nest trans in
/-- in a proof: fails -/
theorem hypWordProof (u : Word) : K (tri u u u) (tri u u u) :=
  refl pullM sym nest trans ((fun (_ : K u u) => tri u u u) (refl pullM sym nest trans u))
/-- a named word with a hypothesis among its parameters: fails -/
noncomputable def hypNamedWord (u : Word) (_ : K u u) : Word := tri u u u
/-- a named formula with a hypothesis among its parameters: fails -/
def hypNamedFormula (u : Word) (_ : K u u) : Prop := K u u

/-! The exchanges among the lines: the prelude writes the six, so any of them at three letters are lines, whatever
names the letters have and however many are bound. -/

/-- three exchanges, no cyclic triple: a chain -/
theorem sixThree {F B T : Word}
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (_eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (_eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) := eTFB
/-- three exchanges that a renaming of the letters (`B` and `T` read as `T` and `B`) takes into those: a chain -/
theorem sixRenamed {F B T : Word}
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (_eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) := eBFT
/-- a non-cyclic triple that no renaming of the letters takes into those: a chain -/
theorem sixOther {F B T : Word}
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (_eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (_eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) := eBFT
/-- a cyclic triple: a chain -/
theorem sixCyclic {F B T : Word}
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (_eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (_eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) := eBTF
/-- four exchanges: a chain -/
theorem sixFour {F B T : Word}
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (_eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (_eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (_eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) := eTFB
/-- one exchange alone: a chain -/
theorem sixLone {F B T : Word}
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) := eBTF
/-- a pair with front and pivot exchanged, one back letter: a chain -/
theorem sixPair {F B T : Word}
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (_eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) := eFBT
/-- an exchange at a fourth letter beside one at the three: the prelude writes the six at three letters, so a rule -/
theorem fourLetters {F B T X : Word}
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (_eXTF : K (tri X T (tri T T T)) (tri T T (tri T F T))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) := eBTF

/-! The letter-free lines of the eleven and of the nine that the prelude does not write, `pullF`, `pullB` and the meet:
each a theorem over it (the laws above). A statement that binds one of them, with lines alone besides, is a chain over
the eleven lines or the nine and a rule over the prelude (`eleven`), its premise derived in one application. The outer
associativity is no line of any of them, and the nesting at a square is no line but a special case of one: bound, each is
a premise beyond the lines, which a law or a line derives. -/

/-- reflexivity over the eleven lines, a pull, the meet and the nest bound: a rule marked `eleven` -/
theorem meetBound (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u : Word) : K u u :=
  pullF (tri u u u) u u u (meet _ _ _ (nest u u u u u) (nest u u u u u))
include sym nest trans in
/-- reflexivity over the nine lines, a pull that the prelude does not write bound beside three lines of it: a rule marked
`eleven` -/
theorem nineBound (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (u : Word) : K (tri u u u) (tri u u u) :=
  pullB u u _ _ (trans _ _ _ (nest u u u u u) (sym _ _ (nest u u u u u)))
include pushM nest in
/-- the push between two words and the nest alone, the carry and the nest of the eleven lines under other names of their
words: a chain -/
theorem carryNest (a c u : Word) :
    K (tri a (tri (tri u u u) u u) c) (tri a (tri u (tri u u u) u) c) :=
  pushM _ _ a c (nest u u u u u)
include pullM sym trans in
/-- reflexivity over the outer associativity and three lines of the prelude: a rule whose premise a law derives, with no
mark `eleven` -/
theorem glueBound (glue : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a b (tri l d e))) (u : Word) : K u u :=
  pullM (tri u u u) (tri u u u) u u
    (trans _ _ _ (glue u u u u (tri u u u)) (sym _ _ (glue u u u u (tri u u u))))
include pullM sym trans in
/-- reflexivity over the nesting at a square, its first two words one, and three lines of the prelude: a rule whose premise
the nesting derives, with no mark `eleven` -/
theorem squareBound (nestS : ∀ a l d e : Word, K (tri (tri a a l) d e) (tri a (tri a l d) e)) (u : Word) : K u u :=
  pullM (tri u u u) u u u (trans _ _ _ (nestS u u u u) (sym _ _ (nestS u u u u)))
/-- the meet bound, and an exchange at a fourth letter: no chain over the eleven lines, whose letters are three, so a
rule with no mark `eleven` -/
theorem meetFourth (meet : ∀ a b c : Word, K a c → K b c → K a b) {F B T X : Word}
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (_eXTF : K (tri X T (tri T T T)) (tri T T (tri T F T))) :
    K (tri B T (tri T T T)) (tri B T (tri T T T)) :=
  meet _ _ _ eBTF eBTF

end WhitelistCases

end
