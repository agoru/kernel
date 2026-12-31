module

/-!
# The derivations of the ternary kernel: what the twelve laws derive

This is the Palomar entry of the derivations of the article "A self-similar ternary kernel: the laws of three letters
under one ternary product" (doi:10.5281/zenodo.25063756); the numbers are those of the article.

The kernel has one ternary operation `[u c w]`, here `tri u c w`, on a sort of words, three letters and one relation
`~`, here `K`; a pair `u ~ v` is a tie. Its prelude is twelve laws (Definition 2.4). Here, as in the article's
formalization, the sort of words, the operation, the letters and the relation are variables, and the laws are
hypotheses: no type of words is declared, so there is no recursor and no induction to use, and no statement names an
empty word. Every theorem below is a derivation: its hypotheses are laws, written as the prelude writes them and under
its names, word variables and, for a derived rule, ties of words; its conclusion is a tie. The file defines nothing. The
signature and the laws are variables, declared at the head of each section, and each theorem includes the laws it takes,
and no others.

The twelve laws, over the words `Word`, the operation `tri`, the letters `F`, `B`, `T` and the relation `K` (the article
prints the letters `T`, `F`, `B` as `x`, `y`, `z`, and the exchanges `eBTF`, `eFTB`, `eTFB`, `eBFT`, `eTBF`, `eFBT` as
`ezxy`, `eyxz`, `exyz`, `ezyx`, `exzy`, `eyzx`): compatibility and cancellation in the middle place (`pushM`, `pullM`),
symmetry (`sym`), the six exchanges, each a closed tie at its pivot, `[p q [q q q]] ~ [q q [q r q]]` with front `p`,
cube `q` and back `r`, one for each order of the letters, associativity and its second link (`nest`, `tsen`), and
transitivity (`trans`). A few theorems take laws of the eleven-law form and of a nine-law form that the twelve do not
write: `carry` (compatibility, `pushM` under another name) and `pullF`, `pullB` (cancellation in the last and in the
first place). The first section derives the eleven-law form's laws from the twelve, and the laws of the twelve that the
nine do not write from the nine.

The theorems are grouped under the statements of the article that they formalize:

* The prelude's parts (Definition 2.4).
* The general lemmas over the core (Derived rule 3.1).
* The centre (Derived rule 3.2; Derived rule 3.7, item 1).
* Three clauses give the other three (Derived rule 2.5, item 2).
* The clauses in front of every word (Derived rule 2.5).
* The clauses behind every word (Derived rule 3.5).
* The sixth-power relation (Derived rule 3.6).
* The clauses at the cubes (Theorem 5.7).
* The clauses at the fifth powers (Theorem 5.7).
* The merge (Theorem 5.19).
* The odd powers up to the ninth (Derived rule 3.7; Metatheorem C.2, item 4).

More of the article's derivations are in two other entries of this project, which Palomar's cap of 1,000 lines on a
Challenge file keeps apart: the turns, the odd powers from the eleventh to the 21st, the cubes against the turn and the
cube clause at two depths in `palomar/Second/`, and the short strings, the folds at a letter congruent to its cube and
the far clauses in `palomar/Third/`.

The proofs in `Solution` use no axiom. Palomar's checkers read the core library of Lean that the exported environment
carries, so the configuration permits its three standard axioms; no theorem here depends on any.

What the laws derive exactly (the classes of the monoid `Q6` and their number, the group reading with premises), the
invariant over involutory quandles, the amalgam and its endomorphisms, the embedding of the dual braid monoid, the
collapse of 240 of the 243 pairs of length three and the separating models are metatheorems, proved by induction about
the laws. They are not stated here: the entries of the separate project `meta/` of the repository state them.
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
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
variable (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
variable (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (carry : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullF : ∀ (a b u v : Word), K (tri a b u) (tri a b v) → K u v)
variable (pullB : ∀ (a b u v : Word), K (tri u a b) (tri v a b) → K u v)

/-! ## The prelude's parts (Definition 2.4)

The three laws of the eleven-law form that the twelve do not write, left and right cancellation and the meet (two words
congruent to a third are congruent), from the twelve, with reflexivity, the outer associativity and compatibility in the
outer places; and middle cancellation, the second link and the three exchanges that the nine lines of
`prelude/Nine.lean` do not write, from those nine. So the twelve and the nine derive each other's laws, and the twelve
those of the eleven. Each is `Tristar3.PreludeLines.<name>`. -/

include tri K pullM sym nest trans in
theorem PreludeLines.refl_of (d : Word) : K d d := sorry

include tri K nest tsen trans in
theorem PreludeLines.glue_of (a b l d e : Word) : K (tri (tri a b l) d e) (tri a b (tri l d e)) := sorry

include tri K pushM pullM sym nest trans in
theorem PreludeLines.pushF_of (a b u v : Word) (h : K u v) : K (tri a b u) (tri a b v) := sorry

include tri K pushM pullM sym tsen trans in
theorem PreludeLines.pushB_of (a b u v : Word) (h : K u v) : K (tri u a b) (tri v a b) := sorry

include tri K pushM pullM sym nest trans in
theorem PreludeLines.pullF_of (a b u v : Word) (h : K (tri a b u) (tri a b v)) : K u v := sorry

include tri K pushM pullM sym tsen trans in
theorem PreludeLines.pullB_of (a b u v : Word) (h : K (tri u a b) (tri v a b)) : K u v := sorry

include K sym trans in
theorem PreludeLines.meet_of (a b c : Word) (h1 : K a c) (h2 : K b c) : K a b := sorry

section
include tri K sym nest trans carry pullF pullB
theorem PreludeLines.pullM_of (a b u v : Word) (h : K (tri a u b) (tri a v b)) : K u v := sorry
theorem PreludeLines.tsen_of (a b l d e : Word) : K (tri a (tri b l d) e) (tri a b (tri l d e)) := sorry
end

section
include tri F B T K sym nest trans eTFB eTBF eFBT carry pullF pullB
theorem PreludeLines.eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
theorem PreludeLines.eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
theorem PreludeLines.eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
end

end

section

variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
variable (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c))
variable (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v)
variable (sym : ∀ (a b : Word), K a b → K b a)
variable (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e))
variable (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e)))
variable (trans : ∀ (a b c : Word), K a b → K b c → K a c)

/-! ## The general lemmas over the core (Derived rule 3.1)

Over the six laws that name no letter, every letter a word variable: one word gives every word, carriers in a row, a
word carried, and every place pushes and pulls. Each is `Tristar3.Core.<name>`. -/

section
include tri K pushM pullM sym nest tsen trans
theorem Core.refl (d : Word) : K d d := sorry
theorem Core.glue (a b l d e : Word) : K (tri (tri a b l) d e) (tri a b (tri l d e)) := sorry
theorem Core.pushF (a b : Word) {u v : Word} (h : K u v) : K (tri a b u) (tri a b v) := sorry
theorem Core.pushB (a b : Word) {u v : Word} (h : K u v) : K (tri u a b) (tri v a b) := sorry
theorem Core.pullF {a b u v : Word} (h : K (tri a b u) (tri a b v)) : K u v := sorry
theorem Core.pullB {a b u v : Word} (h : K (tri u a b) (tri v a b)) : K u v := sorry
theorem Core.behind {p q r s w : Word} (h : K (tri p q w) (tri r s w)) (V : Word) : K (tri V p q) (tri V r s) := sorry
theorem Core.front {p q r s w : Word} (h : K (tri w p q) (tri w r s)) (V : Word) : K (tri p q V) (tri r s V) := sorry
theorem Core.every {p q r s w : Word} (h : K (tri p q w) (tri r s w)) (V : Word) : K (tri p q V) (tri r s V) := sorry
theorem Core.neutral_behind {p q w : Word} (h : K (tri p q w) w) (V : Word) : K (tri V p q) V := sorry
theorem Core.neutral_front {p q w : Word} (h : K (tri w p q) w) (V : Word) : K (tri p q V) V := sorry
theorem Core.row4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (V : Word) :
    K (tri (tri p q r) s V) (tri (tri p' q' r') s' V) := sorry
theorem Core.every4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (V : Word)
    : K (tri p q (tri r s V)) (tri p' q' (tri r' s' V)) := sorry
theorem Core.in4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (x y V : Word)
    : K (tri x p (tri q r (tri s y V))) (tri x p' (tri q' r' (tri s' y V))) := sorry
theorem Core.end4 {p q r s p' q' r' s' w : Word} (h : K (tri p q (tri r s w)) (tri p' q' (tri r' s' w))) (x : Word) :
    K (tri x p (tri q r s)) (tri x p' (tri q' r' s')) := sorry
theorem Core.row6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r'
    s' (tri t' u' w)))) (V : Word) : K (tri (tri (tri p q r) s t) u V) (tri (tri (tri p' q' r') s' t') u' V) := sorry
theorem Core.every6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r'
    s' (tri t' u' w)))) (V : Word) : K (tri p q (tri r s (tri t u V))) (tri p' q' (tri r' s' (tri t' u' V))) := sorry
theorem Core.in6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r' s'
    (tri t' u' w)))) (x y V : Word) : K (tri x p (tri q r (tri s t (tri u y V)))) (tri x p' (tri q' r' (tri s' t' (tri
    u' y V)))) := sorry
theorem Core.end6 {p q r s t u p' q' r' s' t' u' w : Word} (h : K (tri p q (tri r s (tri t u w))) (tri p' q' (tri r'
    s' (tri t' u' w)))) (x : Word) : K (tri x p (tri q r (tri s t u))) (tri x p' (tri q' r' (tri s' t' u'))) := sorry
theorem Core.carry_tie {t t' a a' b b' w : Word} (ht : K t t') (ha : K a a') (hb : K b b') (h : K (tri t a w) (tri b t
    w)) (V : Word) : K (tri t' a' V) (tri b' t' V) := sorry
theorem Core.carry_word {t a b c a' b' c' u v w : Word} (ha : K (tri t a u) (tri a' t u)) (hb : K (tri t b v) (tri b'
    t v)) (hc : K (tri t c w) (tri c' t w)) (V : Word) : K (tri t (tri a b c) V) (tri (tri a' b' c') t V) := sorry
theorem Core.carry_act {r s t a b c d u v w : Word} (hr : K (tri r c u) (tri d r u)) (hs : K (tri s b v) (tri c s v))
    (ht : K (tri t a w) (tri b t w)) (V : Word) : K (tri (tri r s t) a V) (tri d (tri r s t) V) := sorry
theorem Core.carry_row {s t a b c v w : Word} (hs : K (tri s b v) (tri c s v)) (ht : K (tri t a w) (tri b t w)) : K
    (tri s t a) (tri c s t) := sorry
theorem Core.carry_past {m n t a b c w : Word} (hr : K (tri m n b) (tri c m n)) (ht : K (tri t a w) (tri b t w)) (V :
    Word) : K (tri (tri m n t) a V) (tri c (tri m n t) V) := sorry
theorem Core.row_word {m n a b c a' b' c' : Word} (ha : K (tri m n a) (tri a' m n)) (hb : K (tri m n b) (tri b' m n))
    (hc : K (tri m n c) (tri c' m n)) : K (tri m n (tri a b c)) (tri (tri a' b' c') m n) := sorry
theorem Core.carry_rowed {m n t a b w : Word} (hr : K (tri m n t) (tri t m n)) (h : K (tri t a w) (tri b t w)) (V :
    Word) : K (tri t (tri m n a) V) (tri (tri m n b) t V) := sorry
theorem Core.carry_to {t a a' b b' v w : Word} (h : K (tri t a v) (tri b t v)) (h' : K (tri t a' w) (tri b' t w)) (e :
    K a a') : K b b' := sorry
theorem Core.carry_from {t a a' b b' v w : Word} (h : K (tri t a v) (tri b t v)) (h' : K (tri t a' w) (tri b' t w)) (e
    : K b b') : K a a' := sorry
theorem Core.carry_carry {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (ha : K (tri s a v) (tri
    a' s v)) (hb : K (tri s b w) (tri b' s w)) (h : K (tri t a x) (tri b t x)) (V : Word) : K (tri t' a' V) (tri b' t'
    V) := sorry
theorem Core.carry_back {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (ha : K (tri s a v) (tri
    a' s v)) (hb : K (tri s b w) (tri b' s w)) (h : K (tri t' a' x) (tri b' t' x)) (V : Word) : K (tri t a V) (tri b t
    V) := sorry
theorem Core.carry_past_back {m n t a b c w : Word} (hr : K (tri m n b) (tri c m n)) (h : K (tri (tri m n t) a w) (tri
    c (tri m n t) w)) (V : Word) : K (tri t a V) (tri b t V) := sorry
theorem Core.carry_carry_to {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (ha : K (tri s a v)
    (tri a' s v)) (h : K (tri t a x) (tri b t x)) (h' : K (tri t' a' w) (tri b' t' w)) (V : Word) : K (tri s b V) (tri
    b' s V) := sorry
theorem Core.carry_carry_from {s t a b t' a' b' u v w x : Word} (ht : K (tri s t u) (tri t' s u)) (hb : K (tri s b v)
    (tri b' s v)) (h : K (tri t a x) (tri b t x)) (h' : K (tri t' a' w) (tri b' t' w)) (V : Word) : K (tri s a V) (tri
    a' s V) := sorry
end

/-! ## The centre (Derived rule 3.2; Derived rule 3.7, item 1)

Over the six laws that name no letter, at word variables. A word `t` carries `a` to `b` when `[t a w] ~ [b t w]`, and
passes `a` when it carries it to itself; a pair `m n` passes `a` when `[m n a] ~ [a m n]`. An exchange `[p q [q q q]] ~
[q q [q r q]]`, a premise in the form of the prelude at `p`, `q`, `r`, says that the cube of `q` carries `r` to `p`
(`of_exchange`, and back, `to_exchange` and `level`). The turns (C1): `cube_carry`, `turn`. The pass (C2): `pass`,
`lap_pass`; the cube of a word passes it (`own`); a carrier whose square passes `a` carries back (`back`, and
`exchange_back` for an exchange). The sixth powers (C3): `lap`, `lap_third`, `laps`, `lap6`; a word twice, three times,
is its cube twice (`six`); a pair tied to the sixth power of `a` passes `a` (`lap_own`). The step of two (C4), from `s`
to `[q q s]`: `power_step`, by lemmas on a pair that passes a word, put in front of it or of a carrier (`row`,
`power_row`, `cube_row`, `past`, `shift`), with its first two uses, the clauses at the cubes and at the fifth powers
(`cubes`, `fifths`). Three clauses that give the other three (C5): `pair_1` to `pair_6`, `mixed_1` to `mixed_3`. The
braid relation `a b a ~ b a b` (`braid`), that of two cubes (`cubes_braid`), and three times `a b` as three times `a a`
(`turn3`). The merge at word variables (Theorem 5.19): `q q p p p r ~ q^3 p^3` in front of every word (`merge`), and so,
as strings, `q q p p p r ~ p p r r r q` there (`merged`). Each is `Tristar3.Frame.<name>`. -/

section
include tri K pushM pullM sym nest tsen trans
theorem Frame.pass {a x y v w : Word} (h : K (tri a x v) (tri y a v)) (h' : K (tri a y w) (tri x a w)) : K (tri a a x)
    (tri x a a) := sorry
theorem Frame.lap {a b c u v w : Word} (h1 : K (tri c a u) (tri b c u)) (h2 : K (tri c b v) (tri a c v)) (h3 : K (tri
    a c w) (tri b a w)) (V : Word) : K (tri c c V) (tri b b V) := sorry
theorem Frame.braid {a b c u v w : Word} (h1 : K (tri a b u) (tri c a u)) (h2 : K (tri b a v) (tri c b v)) (l : K (tri
    a a w) (tri b b w)) : K (tri a b a) (tri b a b) := sorry
theorem Frame.turn3 {a b w : Word} (br : K (tri a b a) (tri b a b)) (p : K (tri a a b) (tri b a a)) (l : K (tri a a w)
    (tri b b w)) (V : Word) : K (tri a b (tri a b (tri a b V))) (tri a a (tri a a (tri a a V))) := sorry
theorem Frame.own (a V : Word) : K (tri (tri a a a) a V) (tri a (tri a a a) V) := sorry
theorem Frame.six (a V : Word) : K (tri a a (tri a a (tri a a V))) (tri (tri a a a) (tri a a a) V) := sorry
theorem Frame.cube_row {m n t : Word} (h : K (tri m n t) (tri t m n)) : K (tri (tri m n t) (tri m n t) (tri m n t))
    (tri m n (tri m n (tri m n (tri t t t)))) := sorry
theorem Frame.of_exchange {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) : K (tri (tri
    q q q) r V) (tri p (tri q q q) V) := sorry
theorem Frame.to_exchange {p q r w : Word} (h : K (tri (tri q q q) r w) (tri p (tri q q q) w)) (V : Word) : K (tri p q
    (tri q q V)) (tri q q (tri q r V)) := sorry
theorem Frame.past {m n t t' a b w : Word} (c : K (tri m n b) (tri b m n)) (e : K t' (tri m n t)) (h : K (tri t a w)
    (tri b t w)) (V : Word) : K (tri t' a V) (tri b t' V) := sorry
theorem Frame.row {m n r : Word} (h : K (tri m n r) (tri r m n)) : K (tri m n (tri m n r)) (tri (tri m n r) m n) :=
    sorry
theorem Frame.shift {m n p q r w : Word} (hp : K (tri m n p) (tri p m n)) (hr : K (tri m n r) (tri r m n)) (h : K (tri
    (tri p p p) q w) (tri r (tri p p p) w)) (V : Word) : K (tri (tri (tri m n p) (tri m n p) (tri m n p)) (tri m n q)
    V) (tri (tri m n r) (tri (tri m n p) (tri m n p) (tri m n p)) V) := sorry
theorem Frame.back {t a b v : Word} (h : K (tri t a v) (tri b t v)) (l : K (tri t t a) (tri a t t)) (V : Word) : K
    (tri t b V) (tri a t V) := sorry
theorem Frame.exchange_back {p q r : Word} (e : K (tri p q (tri q q q)) (tri q q (tri q r q))) (l : K (tri (tri q q q)
    (tri q q q) r) (tri r (tri q q q) (tri q q q))) (V : Word) : K (tri r q (tri q q V)) (tri q q (tri q p V)) :=
    sorry
theorem Frame.lap_pass {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q
    q)) (tri q q (tri q p q))) : K (tri (tri q q q) (tri q q q) p) (tri p (tri q q q) (tri q q q)) := sorry
theorem Frame.power_row {q s : Word} (h : K (tri q q s) (tri s q q)) : K (tri q q (tri q q s)) (tri (tri q q s) q q)
    := sorry
theorem Frame.power_step {p q r s w : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri
    q q q)) (tri q q (tri q p q))) (hs : K (tri q q s) (tri s q q)) (h : K (tri (tri s s s) r w) (tri p (tri s s s)
    w)) (V : Word) : K (tri (tri (tri q q s) (tri q q s) (tri q q s)) r V) (tri p (tri (tri q q s) (tri q q s) (tri q
    q s)) V) := sorry
theorem Frame.level {P R S w : Word} (h : K (tri (tri S S S) R w) (tri P (tri S S S) w)) (V : Word) : K (tri P S (tri
    S S V)) (tri S S (tri S R V)) := sorry
theorem Frame.cubes {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (V : Word) : K (tri (tri p p p) (tri q q q) (tri (tri q q q) (tri q q q) V)) (tri (tri q q
    q) (tri q q q) (tri (tri q q q) (tri r r r) V)) := sorry
theorem Frame.fifths {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (V : Word) : K (tri (tri p p (tri p p p)) (tri q q (tri q q q)) (tri (tri q q (tri q q q))
    (tri q q (tri q q q)) V)) (tri (tri q q (tri q q q)) (tri q q (tri q q q)) (tri (tri q q (tri q q q)) (tri r r
    (tri r r r)) V)) := sorry
theorem Frame.cube_carry {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) : K (tri (tri
    q q q) (tri r r r) V) (tri (tri p p p) (tri q q q) V) := sorry
theorem Frame.laps {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (V : Word) : K (tri (tri q q q) (tri q
    q q) V) (tri (tri p p p) (tri p p p) V) := sorry
theorem Frame.turn {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (V : Word) : K (tri p p (tri p
    q (tri q q V))) (tri q q (tri q r (tri r r V))) := sorry
theorem Frame.cubes_braid {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q
    q q)) (tri q q (tri q p q))) (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (e4 : K (tri r p (tri p p p))
    (tri p p (tri p q p))) : K (tri (tri p p p) (tri q q q) (tri p p p)) (tri (tri q q q) (tri p p p) (tri q q q)) :=
    sorry
theorem Frame.lap6 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri p r (tri r r r)) (tri r r (tri r q r))) (V : Word) : K (tri q q (tri q q (tri
    q q V))) (tri p p (tri p p (tri p p V))) := sorry
theorem Frame.merge {p q r : Word} (e : K (tri q p (tri p p p)) (tri p p (tri p r p))) (V : Word) : K (tri q q (tri p
    p (tri p r V))) (tri q q (tri q p (tri p p V))) := sorry
theorem Frame.merged {p q r : Word} (e : K (tri q p (tri p p p)) (tri p p (tri p r p))) (e' : K (tri p r (tri r r r))
    (tri r r (tri r q r))) (V : Word) : K (tri q q (tri p p (tri p r V))) (tri p p (tri r r (tri r q V))) := sorry
theorem Frame.lap_own {a m n w : Word} (l : K (tri m n w) (tri (tri a a a) (tri a a a) w)) : K (tri m n a) (tri a m n)
    := sorry
theorem Frame.lap_third {a b c u v w : Word} (h1 : K (tri b c u) (tri a b u)) (h2 : K (tri b a v) (tri c b v)) (h3 : K
    (tri c b w) (tri a c w)) (V : Word) : K (tri b b V) (tri c c V) := sorry
theorem Frame.pair_1 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri q r (tri r r r)) (tri r r
    (tri r p r)) := sorry
theorem Frame.pair_2 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri r p (tri p p p)) (tri p p
    (tri p q p)) := sorry
theorem Frame.pair_3 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri p r (tri r r r)) (tri r r
    (tri r q r)) := sorry
theorem Frame.pair_4 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) : K (tri p r (tri r r r)) (tri r r
    (tri r q r)) := sorry
theorem Frame.pair_5 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) : K (tri q p (tri p p p)) (tri p p
    (tri p r p)) := sorry
theorem Frame.pair_6 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri r q (tri q q q))
    (tri q q (tri q p q))) (e3 : K (tri r p (tri p p p)) (tri p p (tri p q p))) : K (tri q r (tri r r r)) (tri r r
    (tri r p r)) := sorry
theorem Frame.mixed_1 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r
    r)) (tri r r (tri r q r))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri r q (tri q q q)) (tri q q
    (tri q p q)) := sorry
theorem Frame.mixed_2 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r
    r)) (tri r r (tri r q r))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri q r (tri r r r)) (tri r r
    (tri r p r)) := sorry
theorem Frame.mixed_3 {p q r : Word} (e1 : K (tri p q (tri q q q)) (tri q q (tri q r q))) (e2 : K (tri p r (tri r r
    r)) (tri r r (tri r q r))) (e3 : K (tri q p (tri p p p)) (tri p p (tri p r p))) : K (tri r p (tri p p p)) (tri p p
    (tri p q p)) := sorry
end

end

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

/-! ## Three clauses give the other three (Derived rule 2.5, item 2)

At the letters, any three of the six exchanges that are not a cyclic triple give each of the other three, with the six
laws that name no letter: the 54 derivations, three for each of the 18 such triples. Each is
`Tristar3.Restated.RG.Any3.<name>`. -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTBF eFBT
theorem RG.Any3.of_BTF_FBT_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
theorem RG.Any3.of_BTF_FBT_TBF_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
theorem RG.Any3.of_BTF_FBT_TBF_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eFBT
theorem RG.Any3.of_BFT_BTF_FBT_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
theorem RG.Any3.of_BFT_BTF_FBT_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
theorem RG.Any3.of_BFT_BTF_FBT_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eFBT
theorem RG.Any3.of_BTF_FBT_FTB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
theorem RG.Any3.of_BTF_FBT_FTB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
theorem RG.Any3.of_BTF_FBT_FTB_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eBFT
theorem RG.Any3.of_BFT_BTF_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
theorem RG.Any3.of_BFT_BTF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
theorem RG.Any3.of_BFT_BTF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF
theorem RG.Any3.of_BTF_TBF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
theorem RG.Any3.of_BTF_TBF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
theorem RG.Any3.of_BTF_TBF_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT eTBF eFBT
theorem RG.Any3.of_BFT_FBT_TBF_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
theorem RG.Any3.of_BFT_FBT_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
theorem RG.Any3.of_BFT_FBT_TBF_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT eTBF
theorem RG.Any3.of_BFT_TBF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
theorem RG.Any3.of_BFT_TBF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
theorem RG.Any3.of_BFT_TBF_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTBF
theorem RG.Any3.of_BTF_FTB_TBF_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
theorem RG.Any3.of_BTF_FTB_TBF_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
theorem RG.Any3.of_BTF_FTB_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTBF eFBT
theorem RG.Any3.of_FBT_FTB_TBF_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
theorem RG.Any3.of_FBT_FTB_TBF_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
theorem RG.Any3.of_FBT_FTB_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT eFBT
theorem RG.Any3.of_BFT_FBT_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
theorem RG.Any3.of_BFT_FBT_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
theorem RG.Any3.of_BFT_FBT_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF
theorem RG.Any3.of_BFT_BTF_TBF_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
theorem RG.Any3.of_BFT_BTF_TBF_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
theorem RG.Any3.of_BFT_BTF_TBF_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT
theorem RG.Any3.of_FBT_FTB_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
theorem RG.Any3.of_FBT_FTB_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
theorem RG.Any3.of_FBT_FTB_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eBFT
theorem RG.Any3.of_BFT_BTF_FTB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
theorem RG.Any3.of_BFT_BTF_FTB_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
theorem RG.Any3.of_BFT_BTF_FTB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eTBF eFBT
theorem RG.Any3.of_FBT_TBF_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
theorem RG.Any3.of_FBT_TBF_TFB_FTB : K (tri F T (tri T T T)) (tri T T (tri T B T)) := sorry
theorem RG.Any3.of_FBT_TBF_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT
theorem RG.Any3.of_BFT_FBT_FTB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
theorem RG.Any3.of_BFT_FBT_FTB_TFB : K (tri T F (tri F F F)) (tri F F (tri F B F)) := sorry
theorem RG.Any3.of_BFT_FBT_FTB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eTBF
theorem RG.Any3.of_FTB_TBF_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
theorem RG.Any3.of_FTB_TBF_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
theorem RG.Any3.of_FTB_TBF_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB
theorem RG.Any3.of_BTF_FTB_TFB_BFT : K (tri B F (tri F F F)) (tri F F (tri F T F)) := sorry
theorem RG.Any3.of_BTF_FTB_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
theorem RG.Any3.of_BTF_FTB_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eBFT
theorem RG.Any3.of_BFT_FTB_TFB_BTF : K (tri B T (tri T T T)) (tri T T (tri T F T)) := sorry
theorem RG.Any3.of_BFT_FTB_TFB_TBF : K (tri T B (tri B B B)) (tri B B (tri B F B)) := sorry
theorem RG.Any3.of_BFT_FTB_TFB_FBT : K (tri F B (tri B B B)) (tri B B (tri B T B)) := sorry
end

/-! ## The clauses in front of every word (Derived rule 2.5)

Each exchange in front of every word `w`. Each is `Tristar3.Restated.Spine.Kernel.<name>`. -/

include tri F B T K pushM pullM sym nest tsen trans eTBF in
theorem Spine.Kernel.tie_F_zzzy (w : Word) : K (tri B B (tri B F w)) (tri T B (tri B B w)) := sorry

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Spine.Kernel.tie_F_yyyz (w : Word) : K (tri F F (tri F B w)) (tri T F (tri F F w)) := sorry

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Spine.Kernel.tie_F_zzzx (w : Word) : K (tri B B (tri B T w)) (tri F B (tri B B w)) := sorry

include tri F B T K pushM pullM sym nest tsen trans eBFT in
theorem Spine.Kernel.tie_F_yyyx (w : Word) : K (tri F F (tri F T w)) (tri B F (tri F F w)) := sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Spine.Kernel.tie_F_xxxy (w : Word) : K (tri T T (tri T F w)) (tri B T (tri T T w)) := sorry

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Spine.Kernel.tie_F_xxxz (w : Word) : K (tri T T (tri T B w)) (tri F T (tri T T w)) := sorry

/-! ## The clauses behind every word (Derived rule 3.5)

Each clause behind every word `w`, in the two forms. Each is `Tristar3.Restated.Spine.Kernel.<name>`. -/

section
include tri F B T K pushM pullM sym nest tsen trans eTBF
theorem Spine.Kernel.tie_B_xzzz (w : Word) : K (tri (tri w T B) B B) (tri (tri w B B) B F) := sorry
theorem Spine.Kernel.tie_B_zzzy (w : Word) : K (tri (tri w B B) B F) (tri (tri w T B) B B) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB
theorem Spine.Kernel.tie_B_yyyz (w : Word) : K (tri (tri w F F) F B) (tri (tri w T F) F F) := sorry
theorem Spine.Kernel.tie_B_xyyy (w : Word) : K (tri (tri w T F) F F) (tri (tri w F F) F B) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFBT
theorem Spine.Kernel.tie_B_yzzz (w : Word) : K (tri (tri w F B) B B) (tri (tri w B B) B T) := sorry
theorem Spine.Kernel.tie_B_zzzx (w : Word) : K (tri (tri w B B) B T) (tri (tri w F B) B B) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT
theorem Spine.Kernel.tie_B_zyyy (w : Word) : K (tri (tri w B F) F F) (tri (tri w F F) F T) := sorry
theorem Spine.Kernel.tie_B_yyyx (w : Word) : K (tri (tri w F F) F T) (tri (tri w B F) F F) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF
theorem Spine.Kernel.tie_B_xxxy (w : Word) : K (tri (tri w T T) T F) (tri (tri w B T) T T) := sorry
theorem Spine.Kernel.tie_B_zxxx (w : Word) : K (tri (tri w B T) T T) (tri (tri w T T) T F) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB
theorem Spine.Kernel.tie_B_yxxx (w : Word) : K (tri (tri w F T) T T) (tri (tri w T T) T B) := sorry
theorem Spine.Kernel.tie_B_xxxz (w : Word) : K (tri (tri w T T) T B) (tri (tri w F T) T T) := sorry
end

/-! ## The sixth-power relation (Derived rule 3.6)

The sixth powers of two letters congruent in front of every word (`tie_SF_*`) and behind it (`tie_SB_*`), at the six
ordered pairs. Each is `Tristar3.Restated.Spine.Kernel.<name>`. -/

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SF_z_x (W : Word) : K (tri B B (tri B B (tri B B W))) (tri T T (tri T T (tri T T W))) :=
    sorry

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SF_x_z (W : Word) : K (tri T T (tri T T (tri T T W))) (tri B B (tri B B (tri B B W))) :=
    sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF in
theorem Spine.Kernel.tie_SF_x_y (W : Word) : K (tri T T (tri T T (tri T T W))) (tri F F (tri F F (tri F F W))) :=
    sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF in
theorem Spine.Kernel.tie_SF_y_x (W : Word) : K (tri F F (tri F F (tri F F W))) (tri T T (tri T T (tri T T W))) :=
    sorry

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eTFB eTBF
theorem Spine.Kernel.tie_SF_z_y (W : Word) : K (tri B B (tri B B (tri B B W))) (tri F F (tri F F (tri F F W))) :=
    sorry
theorem Spine.Kernel.tie_SF_y_z (W : Word) : K (tri F F (tri F F (tri F F W))) (tri B B (tri B B (tri B B W))) :=
    sorry
end

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SB_y_x (W : Word) : K (tri (tri (tri W F F) F F) F F) (tri (tri (tri W T T) T T) T T) :=
    sorry

include tri F B T K pushM pullM sym nest tsen trans eFTB eTFB eFBT in
theorem Spine.Kernel.tie_SB_x_y (W : Word) : K (tri (tri (tri W T T) T T) T T) (tri (tri (tri W F F) F F) F F) :=
    sorry

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eBFT eFBT
theorem Spine.Kernel.tie_SB_z_y (W : Word) : K (tri (tri (tri W B B) B B) B B) (tri (tri (tri W F F) F F) F F) :=
    sorry
theorem Spine.Kernel.tie_SB_y_z (W : Word) : K (tri (tri (tri W F F) F F) F F) (tri (tri (tri W B B) B B) B B) :=
    sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eBFT eTBF
theorem Spine.Kernel.tie_SB_x_z (W : Word) : K (tri (tri (tri W T T) T T) T T) (tri (tri (tri W B B) B B) B B) :=
    sorry
theorem Spine.Kernel.tie_SB_z_x (W : Word) : K (tri (tri (tri W B B) B B) B B) (tri (tri (tri W T T) T T) T T) :=
    sorry
end

/-! ## The clauses at the cubes (Theorem 5.7)

The six cube clauses at the cubes of the letters, in front of every word (`colour_F_*`) and behind it (`colour_B_*`).
Each is `Tristar3.Restated.Spine.Kernel.<name>`. -/

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.colour_F_zx (w : Word) : K (tri (tri B B B) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri
    (tri T T T) (tri T T T) (tri (tri T T T) (tri F F F) w)) := sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.colour_F_yx (w : Word) : K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri
    (tri T T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) := sorry

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.colour_F_zy (w : Word) : K (tri (tri B B B) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri
    (tri F F F) (tri F F F) (tri (tri F F F) (tri T T T) w)) := sorry
theorem Spine.Kernel.colour_F_xy (w : Word) : K (tri (tri T T T) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri
    (tri F F F) (tri F F F) (tri (tri F F F) (tri B B B) w)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.colour_F_xz (w : Word) : K (tri (tri T T T) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri
    (tri B B B) (tri B B B) (tri (tri B B B) (tri F F F) w)) := sorry
theorem Spine.Kernel.colour_F_yz (w : Word) : K (tri (tri F F F) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri
    (tri B B B) (tri B B B) (tri (tri B B B) (tri T T T) w)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB
theorem Spine.Kernel.colour_B_yx (w : Word) : K (tri (tri w (tri F F F) (tri T T T)) (tri T T T) (tri T T T)) (tri
    (tri w (tri T T T) (tri T T T)) (tri T T T) (tri B B B)) := sorry
theorem Spine.Kernel.colour_B_zx (w : Word) : K (tri (tri w (tri B B B) (tri T T T)) (tri T T T) (tri T T T)) (tri
    (tri w (tri T T T) (tri T T T)) (tri T T T) (tri F F F)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.colour_B_xy (w : Word) : K (tri (tri w (tri T T T) (tri F F F)) (tri F F F) (tri F F F)) (tri
    (tri w (tri F F F) (tri F F F)) (tri F F F) (tri B B B)) := sorry
theorem Spine.Kernel.colour_B_zy (w : Word) : K (tri (tri w (tri B B B) (tri F F F)) (tri F F F) (tri F F F)) (tri
    (tri w (tri F F F) (tri F F F)) (tri F F F) (tri T T T)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.colour_B_yz (w : Word) : K (tri (tri w (tri F F F) (tri B B B)) (tri B B B) (tri B B B)) (tri
    (tri w (tri B B B) (tri B B B)) (tri B B B) (tri T T T)) := sorry
theorem Spine.Kernel.colour_B_xz (w : Word) : K (tri (tri w (tri T T T) (tri B B B)) (tri B B B) (tri B B B)) (tri
    (tri w (tri B B B) (tri B B B)) (tri B B B) (tri F F F)) := sorry
end

/-! ## The clauses at the fifth powers (Theorem 5.7)

The six cube clauses at the fifth powers of the letters, in front of every word (`lv5F_*`) and behind it (`lv5B_*`).
Each is `Tristar3.Restated.Spine.Kernel.<name>`. -/

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.lv5F_yx (w : Word) : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B
    (tri B B B)) w)) := sorry

include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB in
theorem Spine.Kernel.lv5F_zx (w : Word) : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F
    (tri F F F)) w)) := sorry

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.lv5F_zy (w : Word) : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T
    (tri T T T)) w)) := sorry
theorem Spine.Kernel.lv5F_xy (w : Word) : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B
    (tri B B B)) w)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.lv5F_yz (w : Word) : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T
    (tri T T T)) w)) := sorry
theorem Spine.Kernel.lv5F_xz (w : Word) : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F
    (tri F F F)) w)) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB
theorem Spine.Kernel.lv5B_zx (w : Word) : K (tri (tri w (tri B B (tri B B B)) (tri T T (tri T T T))) (tri T T (tri T T
    T)) (tri T T (tri T T T))) (tri (tri w (tri T T (tri T T T)) (tri T T (tri T T T))) (tri T T (tri T T T)) (tri F F
    (tri F F F))) := sorry
theorem Spine.Kernel.lv5B_yx (w : Word) : K (tri (tri w (tri F F (tri F F F)) (tri T T (tri T T T))) (tri T T (tri T T
    T)) (tri T T (tri T T T))) (tri (tri w (tri T T (tri T T T)) (tri T T (tri T T T))) (tri T T (tri T T T)) (tri B B
    (tri B B B))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTFB eBFT
theorem Spine.Kernel.lv5B_xy (w : Word) : K (tri (tri w (tri T T (tri T T T)) (tri F F (tri F F F))) (tri F F (tri F F
    F)) (tri F F (tri F F F))) (tri (tri w (tri F F (tri F F F)) (tri F F (tri F F F))) (tri F F (tri F F F)) (tri B B
    (tri B B B))) := sorry
theorem Spine.Kernel.lv5B_zy (w : Word) : K (tri (tri w (tri B B (tri B B B)) (tri F F (tri F F F))) (tri F F (tri F F
    F)) (tri F F (tri F F F))) (tri (tri w (tri F F (tri F F F)) (tri F F (tri F F F))) (tri F F (tri F F F)) (tri T T
    (tri T T T))) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF eFBT
theorem Spine.Kernel.lv5B_yz (w : Word) : K (tri (tri w (tri F F (tri F F F)) (tri B B (tri B B B))) (tri B B (tri B B
    B)) (tri B B (tri B B B))) (tri (tri w (tri B B (tri B B B)) (tri B B (tri B B B))) (tri B B (tri B B B)) (tri T T
    (tri T T T))) := sorry
theorem Spine.Kernel.lv5B_xz (w : Word) : K (tri (tri w (tri T T (tri T T T)) (tri B B (tri B B B))) (tri B B (tri B B
    B)) (tri B B (tri B B B))) (tri (tri w (tri B B (tri B B B)) (tri B B (tri B B B))) (tri B B (tri B B B)) (tri F F
    (tri F F F))) := sorry
end

/-! ## The merge (Theorem 5.19)

At the merged letters `x x z`, `y y x`, `z z y` (here `T T B`, `F F T`, `B B F`): the clauses of the dual braid monoid
in front of every word and behind it (`mq_F1`, `mq_F2`, `mq_B1`, `mq_B2`), the nesting at each merged letter and at the
word of the three (`mq_N12_*`, `mq_N23_*`), and congruences with no premise that are steps of the cancellations along a
doubled merged letter (`mq_pbF_*`, `mq_pbB_*`); the cancellations themselves are `PreludeLines.pullF_of` and
`PreludeLines.pullB_of` at merged words. Each is `Tristar3.Restated.Spine.Kernel.<name>`. -/

section
include tri B T K pushM pullM sym nest tsen trans
theorem Spine.Kernel.mq_pbF_X_1 (W : Word) : K (tri (tri T T B) (tri T T B) W) (tri T T (tri B T (tri T B W))) :=
    sorry
theorem Spine.Kernel.mq_N12_X (a b d e : Word) : K (tri (tri a b (tri T T B)) d e) (tri a (tri b (tri T T B) d) e) :=
    sorry
theorem Spine.Kernel.mq_N23_X (a b d e : Word) : K (tri a (tri b (tri T T B) d) e) (tri a b (tri (tri T T B) d e)) :=
    sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eBFT eTBF
theorem Spine.Kernel.mq_B2 (w : Word) : K (tri w (tri T T B) (tri B B F)) (tri w (tri B B F) (tri F F T)) := sorry
theorem Spine.Kernel.mq_F2 (w : Word) : K (tri (tri T T B) (tri B B F) w) (tri (tri B B F) (tri F F T) w) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eFTB eTBF
theorem Spine.Kernel.mq_B1 (w : Word) : K (tri w (tri F F T) (tri T T B)) (tri w (tri T T B) (tri B B F)) := sorry
theorem Spine.Kernel.mq_F1 (w : Word) : K (tri (tri F F T) (tri T T B) w) (tri (tri T T B) (tri B B F) w) := sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans eTBF
theorem Spine.Kernel.mq_pbB_X_1 (W : Word) : K (tri (tri W (tri T T B) (tri T T B)) B B) (tri (tri (tri (tri W B B) B
    F) F B) F F) := sorry
theorem Spine.Kernel.mq_pbB_X_2 (W : Word) : K (tri (tri (tri W B B) B F) F B) (tri (tri (tri W T T) B B) B B) :=
    sorry
end

include tri F B T K pushM pullM sym nest tsen trans eTFB in
theorem Spine.Kernel.mq_pbF_Z_2 (W : Word) : K (tri F F (tri F B (tri B F W))) (tri T T (tri F F (tri F F W))) :=
    sorry

include tri F B T K pushM pullM sym nest tsen trans eFBT in
theorem Spine.Kernel.mq_pbF_X_2 (W : Word) : K (tri B B (tri B T (tri T B W))) (tri F F (tri B B (tri B B W))) :=
    sorry

section
include tri F B T K pushM pullM sym nest tsen trans eBFT
theorem Spine.Kernel.mq_pbB_Z_1 (W : Word) : K (tri (tri W (tri B B F) (tri B B F)) F F) (tri (tri (tri (tri W F F) F
    T) T F) T T) := sorry
theorem Spine.Kernel.mq_pbB_Z_2 (W : Word) : K (tri (tri (tri W F F) F T) T F) (tri (tri (tri W B B) F F) F F) :=
    sorry
end

include tri F B T K pushM pullM sym nest tsen trans eBTF in
theorem Spine.Kernel.mq_pbF_Y_2 (W : Word) : K (tri T T (tri T F (tri F T W))) (tri B B (tri T T (tri T T W))) :=
    sorry

include tri F B T K pushM pullM sym nest tsen trans eFTB in
theorem Spine.Kernel.mq_pbB_Y_1 (W : Word) : K (tri (tri W (tri F F T) (tri F F T)) T T) (tri (tri (tri (tri W F F) T
    T) T T) B B) := sorry

section
include tri F T K pushM pullM sym nest tsen trans
theorem Spine.Kernel.mq_pbF_Y_1 (W : Word) : K (tri (tri F F T) (tri F F T) W) (tri F F (tri T F (tri F T W))) :=
    sorry
theorem Spine.Kernel.mq_N12_Y (a b d e : Word) : K (tri (tri a b (tri F F T)) d e) (tri a (tri b (tri F F T) d) e) :=
    sorry
theorem Spine.Kernel.mq_N23_Y (a b d e : Word) : K (tri a (tri b (tri F F T) d) e) (tri a b (tri (tri F F T) d e)) :=
    sorry
end

section
include tri F B T K pushM pullM sym nest tsen trans
theorem Spine.Kernel.mq_N12_XYZ (a b d e : Word) : K (tri (tri a b (tri (tri T T B) (tri F F T) (tri B B F))) d e)
    (tri a (tri b (tri (tri T T B) (tri F F T) (tri B B F)) d) e) := sorry
theorem Spine.Kernel.mq_N12_Z (a b d e : Word) : K (tri (tri a b (tri B B F)) d e) (tri a (tri b (tri B B F) d) e) :=
    sorry
theorem Spine.Kernel.mq_N23_Z (a b d e : Word) : K (tri a (tri b (tri B B F) d) e) (tri a b (tri (tri B B F) d e)) :=
    sorry
theorem Spine.Kernel.mq_N23_XYZ (a b d e : Word) : K (tri a (tri b (tri (tri T T B) (tri F F T) (tri B B F)) d) e)
    (tri a b (tri (tri (tri T T B) (tri F F T) (tri B B F)) d e)) := sorry
theorem Spine.Kernel.mq_pbF_Z_1 (W : Word) : K (tri (tri B B F) (tri B B F) W) (tri B B (tri F B (tri B F W))) :=
    sorry
end

/-! ## The odd powers up to the ninth (Derived rule 3.7; Metatheorem C.2, item 4)

The clauses at the `m`-th powers of the letters, `m = 3, 5, 7, 9`, in front of every word (`lvl<m>_*`), and two equal
letters past the cube of another, `b b a^3 u w ~ a^3 c c u w`, `c` the twist of `b` at `a` (`pass2_*`). The step of two
powers is `Frame.power_step`, at word variables. The members from the eleventh to the 21st are in the second entry,
`palomar/Second/`. Each is `Tristar3.Restated.LinearLevels.<name>`. -/

section
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT
theorem LinearLevels.lvl3_BF (w : Word) : K (tri (tri B B B) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F
    F F) (tri F F F) (tri (tri F F F) (tri T T T) w)) := sorry
theorem LinearLevels.lvl3_BT (w : Word) : K (tri (tri B B B) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T
    T T) (tri T T T) (tri (tri T T T) (tri F F F) w)) := sorry
theorem LinearLevels.lvl3_FB (w : Word) : K (tri (tri F F F) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B
    B B) (tri B B B) (tri (tri B B B) (tri T T T) w)) := sorry
theorem LinearLevels.lvl3_FT (w : Word) : K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T
    T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) := sorry
theorem LinearLevels.lvl3_TB (w : Word) : K (tri (tri T T T) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B
    B B) (tri B B B) (tri (tri B B B) (tri F F F) w)) := sorry
theorem LinearLevels.lvl3_TF (w : Word) : K (tri (tri T T T) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F
    F F) (tri F F F) (tri (tri F F F) (tri B B B) w)) := sorry
theorem LinearLevels.lvl5_BF (w : Word) : K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T
    (tri T T T)) w)) := sorry
theorem LinearLevels.lvl5_BT (w : Word) : K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F
    (tri F F F)) w)) := sorry
theorem LinearLevels.lvl5_FB (w : Word) : K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T
    (tri T T T)) w)) := sorry
theorem LinearLevels.lvl5_FT (w : Word) : K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T
    T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B
    (tri B B B)) w)) := sorry
theorem LinearLevels.lvl5_TB (w : Word) : K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B
    B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F
    (tri F F F)) w)) := sorry
theorem LinearLevels.lvl5_TF (w : Word) : K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F
    F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B
    (tri B B B)) w)) := sorry
theorem LinearLevels.lvl7_BF (w : Word) : K (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) (tri
    (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F
    (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) w)) := sorry
theorem LinearLevels.lvl7_BT (w : Word) : K (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) (tri
    (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T
    (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) w)) := sorry
theorem LinearLevels.lvl7_FB (w : Word) : K (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) (tri
    (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B
    (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) w)) := sorry
theorem LinearLevels.lvl7_FT (w : Word) : K (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) (tri
    (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T
    (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) w)) := sorry
theorem LinearLevels.lvl7_TB (w : Word) : K (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) (tri
    (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B
    (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) w)) := sorry
theorem LinearLevels.lvl7_TF (w : Word) : K (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) (tri
    (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F
    (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) w)) := sorry
theorem LinearLevels.lvl9_BF (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F F (tri F F
    (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri
    (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F
    F (tri F F F)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) := sorry
theorem LinearLevels.lvl9_BT (w : Word) : K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri T T (tri T T (tri T T
    (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri
    (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T
    T (tri T T T)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) := sorry
theorem LinearLevels.lvl9_FB (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri B B (tri B B (tri B B
    (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri
    (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B
    B (tri B B B)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) := sorry
theorem LinearLevels.lvl9_FT (w : Word) : K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri T T (tri T T (tri T T
    (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri
    (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T
    T (tri T T T)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) := sorry
theorem LinearLevels.lvl9_TB (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri B B (tri B B (tri B B
    (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri
    (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B
    B (tri B B B)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) := sorry
theorem LinearLevels.lvl9_TF (w : Word) : K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri F F (tri F F (tri F F
    (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri
    (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F
    F (tri F F F)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) := sorry
theorem LinearLevels.pass2_BFT (u w : Word) : K (tri B B (tri F F (tri F u w))) (tri F F (tri F T (tri T u w))) :=
    sorry
theorem LinearLevels.pass2_BTF (u w : Word) : K (tri B B (tri T T (tri T u w))) (tri T T (tri T F (tri F u w))) :=
    sorry
theorem LinearLevels.pass2_FBT (u w : Word) : K (tri F F (tri B B (tri B u w))) (tri B B (tri B T (tri T u w))) :=
    sorry
theorem LinearLevels.pass2_FTB (u w : Word) : K (tri F F (tri T T (tri T u w))) (tri T T (tri T B (tri B u w))) :=
    sorry
theorem LinearLevels.pass2_TBF (u w : Word) : K (tri T T (tri B B (tri B u w))) (tri B B (tri B F (tri F u w))) :=
    sorry
theorem LinearLevels.pass2_TFB (u w : Word) : K (tri T T (tri F F (tri F u w))) (tri F F (tri F B (tri B u w))) :=
    sorry
end

end

end TernaryKernel
