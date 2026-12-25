module

prelude
public import Spine
public import Base6

/-! The spine over the prelude's lines: each lemma a single theorem over the core lines it names (`carry`, `pullF`,
`pullB`, `meet`, `nest`), its parameters words, its other hypotheses ties or laws of the tie at named words. No
clause is a hypothesis of a lemma here; the clauses enter only where a corollary applies a lemma. A tie of rows that
a lemma takes is stated in front of one word, a word variable of its own, and the tails take it to every word inside
the proof (the flip, (S1)); the one tie taken in front of every word is the clause of `clause2`, the form
`Base6.exch_of` gives from a tie at its pivot. No axiom.

- The flips of `Spine` read over the lines (`flip2FB` ... `flip6BF`), and the tails: a row tied in front of one word
  is tied in front of every word (`tail2`, `tail4`, `tail6`), and so is a row of two tied to nothing (`tail2_0`). The
  flip at any rows (`flip_rows`), its regrouping written one row at a time (`regstep`), so that the two sides may have
  different numbers of rows.
- The front laws as a monoid: two rows, each tied in front of one word, multiply (`mul2`); a row of three words, each
  of which a word `X` carries across it, is carried whole (`row3`); three words that each carry a letter carry it as
  one (`act3`); a tie of squares in front of one word gives the tie of the squares of the cubes (`pow3`); a tie of a
  row of two, repeated three times (`rep3`).
- The clause at a frame of words: if `X` carries `Y` to `Z` and `Z` to `Y`, the cube clause holds at `(X; Y, Z)`
  (`swap_clause`); a clause of four letters is the act of the cube on a letter (`clause2`).
- Conjugation by a cube is compositional: the cube carries `[u c w]` when it carries `u`, `c` and `w` (`conj_tri`).
- The catalyst over the lines (`catalyst`), and the pull through the middle place (`midpull`).

The lemmas that another lemma here subsumes are its corollaries, their statements kept:
- the pad (`Spine.pad`): `flip_rows` is the pad at `t t`, and `midpull` is `flip_rows` at the nestings of `[a a _]`
  behind `b b`, then the pull in front;
- the act of a word composed: a letter passing three words (`pass3`) and three letters passing one word (`rowt`) are
  the two carry lemmas. `act3` is `pass3` read backwards (`X a ~ b X` is `b X ~ X a` with its sides exchanged), `row3`
  is `rowt` at one letter three times, and `swap_clause` is `pass3` at `X X X` with the clauses `h1 h2 h1`, regrouped;
- `pow3` is `rep3` at `A A ~ B B` between the regroupings `sq3`.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

namespace Tristar3
namespace Spine
namespace Six

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-! ## The flips and the tails -/

theorem flip2FB (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q p' q' t : Word}
    (h : K (tri p q t) (tri p' q' t)) (w : Word) : K (tri w p q) (tri w p' q') :=
  Spine.flip2FB (Base6.refl meet nest pullF) meet carry (fun a b d f => nest a b q d f)
    (fun a b d f => nest a b q' d f) (pullB t t) h w

theorem flip2BF (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q p' q' t : Word}
    (h : K (tri t p q) (tri t p' q')) (w : Word) : K (tri p q w) (tri p' q' w) :=
  Spine.flip2BF (Base6.refl meet nest pullF) meet carry
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b p d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b p' d f) (pullF t t) h w

theorem flip4FB (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p1 p2 p3 p4 q1 q2 q3 q4 t : Word}
    (h : K (tri p1 p2 (tri p3 p4 t)) (tri q1 q2 (tri q3 q4 t))) (w : Word) :
    K (tri (tri w p1 p2) p3 p4) (tri (tri w q1 q2) q3 q4) :=
  Spine.flip4FB (Base6.refl meet nest pullF) meet carry (fun a b d f => nest a b p2 d f)
    (fun a b d f => nest a b p4 d f) (fun a b d f => nest a b q2 d f) (fun a b d f => nest a b q4 d f)
    (pullB t t) h w

theorem flip4BF (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p1 p2 p3 p4 q1 q2 q3 q4 t : Word}
    (h : K (tri (tri t p1 p2) p3 p4) (tri (tri t q1 q2) q3 q4)) (w : Word) :
    K (tri p1 p2 (tri p3 p4 w)) (tri q1 q2 (tri q3 q4 w)) :=
  Spine.flip4BF (Base6.refl meet nest pullF) meet carry
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b p1 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b p3 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b q1 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b q3 d f) (pullF t t) h w

theorem flip6FB (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 t : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 t))) (tri q1 q2 (tri q3 q4 (tri q5 q6 t)))) (w : Word) :
    K (tri (tri (tri w p1 p2) p3 p4) p5 p6) (tri (tri (tri w q1 q2) q3 q4) q5 q6) :=
  Spine.flip6FB (Base6.refl meet nest pullF) meet carry (fun a b d f => nest a b p2 d f)
    (fun a b d f => nest a b p4 d f) (fun a b d f => nest a b p6 d f) (fun a b d f => nest a b q2 d f)
    (fun a b d f => nest a b q4 d f) (fun a b d f => nest a b q6 d f) (pullB t t) h w

theorem flip6BF (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 t : Word}
    (h : K (tri (tri (tri t p1 p2) p3 p4) p5 p6) (tri (tri (tri t q1 q2) q3 q4) q5 q6)) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 w))) (tri q1 q2 (tri q3 q4 (tri q5 q6 w))) :=
  Spine.flip6BF (Base6.refl meet nest pullF) meet carry
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b p1 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b p3 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b p5 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b q1 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b q3 d f)
    (fun a b d f => Base6.n23 carry pullF pullB meet nest a b q5 d f) (pullF t t) h w

/-- a row of two words tied in front of one word is tied in front of every word: the flip and the flip back -/
theorem tail2 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q p' q' t : Word}
    (h : K (tri p q t) (tri p' q' t)) (w : Word) : K (tri p q w) (tri p' q' w) :=
  flip2BF carry pullF pullB meet nest (flip2FB carry pullF pullB meet nest h t) w

/-- a row of four words tied in front of one word is tied in front of every word -/
theorem tail4 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p1 p2 p3 p4 q1 q2 q3 q4 t : Word}
    (h : K (tri p1 p2 (tri p3 p4 t)) (tri q1 q2 (tri q3 q4 t))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 w)) (tri q1 q2 (tri q3 q4 w)) :=
  flip4BF carry pullF pullB meet nest (flip4FB carry pullF pullB meet nest h t) w

/-- a row of six words tied in front of one word is tied in front of every word -/
theorem tail6 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    {p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 t : Word}
    (h : K (tri p1 p2 (tri p3 p4 (tri p5 p6 t))) (tri q1 q2 (tri q3 q4 (tri q5 q6 t)))) (w : Word) :
    K (tri p1 p2 (tri p3 p4 (tri p5 p6 w))) (tri q1 q2 (tri q3 q4 (tri q5 q6 w))) :=
  flip6BF carry pullF pullB meet nest (flip6FB carry pullF pullB meet nest h t) w

/-- a row of two words tied to nothing in front of one word is tied to nothing in front of every word: first behind the
one word, `[t p q] ~ t`, by the nest, the carry and the pull behind along `t t`; then at every word `w`, carried into
`[t _ w]`, regrouped and pulled in front along `t t` -/
theorem tail2_0 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q t : Word}
    (h : K (tri p q t) t) (w : Word) : K (tri p q w) w :=
  pullF t t _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest t t p q w))
    (carry _ _ t w (pullB t t _ _ (Base6.trans meet nest pullF (nest t p q t t) (carry _ _ t t h)))))

/-! ## The flip at any rows -/

/-- a nesting put in front of a regrouping: from `[B [a b t] e] ~ Z`, `[[B a b] t e] ~ Z`. A row behind is moved one
place into the pad; written once for each row, it regroups a word behind `w` into the word in front of the pad -/
theorem regstep (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {B a b t e Z : Word}
    (h : K (tri B (tri a b t) e) Z) : K (tri (tri B a b) t e) Z :=
  Spine.trans (Base6.refl meet nest pullF) meet (nest B a b t e) h

/-- the flip at any rows: if `L` and `R`, put in front of the pad `t t`, regroup to `[w FL t]` and `[w FR t]`, then a
tie `FL ~ FR` gives `L ~ R`. The tie is carried into the middle place and the pad is pulled off behind. The flips of
two, four and six words are its instances, and so is a flip whose two sides have different numbers of rows -/
theorem flip_rows (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {L R FL FR : Word} (w t : Word)
    (hl : K (tri L t t) (tri w FL t)) (hr : K (tri R t t) (tri w FR t)) (h : K FL FR) : K L R :=
  Spine.pad (Base6.refl meet nest pullF) meet carry (pullB t t) hl hr h

/-- a tie of a row of two words in front of one word, repeated three times: `A A' ~ B B'` in front of one word
gives `A A' A A' A A' ~ B B' B B' B B'` in front of every word -/
theorem rep3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {A A' B B' t1 : Word}
    (h : K (tri A A' t1) (tri B B' t1)) (V : Word) :
    K (tri A A' (tri A A' (tri A A' V))) (tri B B' (tri B B' (tri B B' V))) :=
  Spine.trans (Base6.refl meet nest pullF) meet
    (Base6.c3_of carry pullF pullB meet nest _ _ A A' (Base6.c3_of carry pullF pullB meet nest _ _ A A' (tail2 carry pullF pullB meet nest h V)))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ A A' (tail2 carry pullF pullB meet nest h (tri B B' V)))
    (tail2 carry pullF pullB meet nest h (tri B B' (tri B B' V))))

/-! ## The front laws as a monoid -/

/-- two rows, each tied in front of one word, multiply: `p q r s ~ p' q' r' s'` in front of every word -/
theorem mul2 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q r s p' q' r' s' t1 t2 : Word}
    (h1 : K (tri p q t1) (tri p' q' t1)) (h2 : K (tri r s t2) (tri r' s' t2)) (V : Word) :
    K (tri p q (tri r s V)) (tri p' q' (tri r' s' V)) :=
  Spine.trans (Base6.refl meet nest pullF) meet
    (Base6.c3_of carry pullF pullB meet nest _ _ p q (tail2 carry pullF pullB meet nest h2 V)) (tail2 carry pullF pullB meet nest h1 (tri r' s' V))

/-- three words that each carry a letter carry it as one word, the letter passing from the left: from `a X1 ~ X1 b`,
`b X2 ~ X2 c`, `c X3 ~ X3 d`, each in front of one word, `a [X1 X2 X3] ~ [X1 X2 X3] d` (`act3` the other way) -/
theorem pass3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {X1 X2 X3 a b c d t1 t2 t3 : Word}
    (h1 : K (tri a X1 t1) (tri X1 b t1)) (h2 : K (tri b X2 t2) (tri X2 c t2))
    (h3 : K (tri c X3 t3) (tri X3 d t3)) (V : Word) :
    K (tri a (tri X1 X2 X3) V) (tri (tri X1 X2 X3) d V) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest a X1 X2 X3 V)
  (Spine.trans (Base6.refl meet nest pullF) meet (tail2 carry pullF pullB meet nest h1 (tri X2 X3 V))
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest X1 b X2 X3 V))
  (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ X1 V (tail2 carry pullF pullB meet nest h2 X3))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest X1 X2 c X3 V)
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ X1 X2 (tail2 carry pullF pullB meet nest h3 V))
    (Spine.symm (Base6.refl meet nest pullF) meet (Base6.glue_of carry pullF pullB meet nest X1 X2 X3 d V)))))))

/-- a word `X` that carries each of `u`, `v`, `w` across it (`u X ~ X u'` in front of one word) carries the triple
`[u v w]` to `[u' v' w']`: `row3` at three words -/
theorem rowt (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {X u v w u' v' w' t1 t2 t3 : Word}
    (hu : K (tri u X t1) (tri X u' t1)) (hv : K (tri v X t2) (tri X v' t2))
    (hw : K (tri w X t3) (tri X w' t3)) (V : Word) :
    K (tri (tri u v w) X V) (tri X (tri u' v' w') V) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Base6.glue_of carry pullF pullB meet nest u v w X V)
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ u v (tail2 carry pullF pullB meet nest hw V))
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest u v X w' V))
  (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ u V (tail2 carry pullF pullB meet nest hv w'))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest u X v' w' V)
  (Spine.trans (Base6.refl meet nest pullF) meet (tail2 carry pullF pullB meet nest hu (tri v' w' V))
    (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest X u' v' w' V)))))))

/-- three words that each carry a letter carry it as one word: from `X3 a ~ b X3`, `X2 b ~ c X2`, `X1 c ~ d X1`, each in
front of one word, `[X1 X2 X3] a ~ d [X1 X2 X3]` in front of every word -/
theorem act3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {X1 X2 X3 a b c d t1 t2 t3 : Word}
    (h3 : K (tri X3 a t3) (tri b X3 t3)) (h2 : K (tri X2 b t2) (tri c X2 t2))
    (h1 : K (tri X1 c t1) (tri d X1 t1)) (V : Word) :
    K (tri (tri X1 X2 X3) a V) (tri d (tri X1 X2 X3) V) :=
  Spine.symm (Base6.refl meet nest pullF) meet (pass3 carry pullF pullB meet nest (Spine.symm (Base6.refl meet nest pullF) meet h1)
    (Spine.symm (Base6.refl meet nest pullF) meet h2) (Spine.symm (Base6.refl meet nest pullF) meet h3) V)

/-- the regrouping of the square of a cube of words: `[[A A A] [A A A] V] ~ [A A [A A [A A V]]]` (`Base6.front_cubes`, the same statement) -/
theorem sq3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (A V : Word) :
    K (tri (tri A A A) (tri A A A) V) (tri A A (tri A A (tri A A V))) :=
  (Base6.front_cubes carry pullF pullB meet nest A V)

/-- a tie of squares in front of one word, `A A ~ B B`, gives the tie of the squares of the cubes,
`[A A A] [A A A] ~ [B B B] [B B B]`, in front of every word -/
theorem pow3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {A B t1 : Word}
    (h : K (tri A A t1) (tri B B t1)) (V : Word) :
    K (tri (tri A A A) (tri A A A) V) (tri (tri B B B) (tri B B B) V) :=
  Spine.trans (Base6.refl meet nest pullF) meet (sq3 carry pullF pullB meet nest A V)
    (Spine.trans (Base6.refl meet nest pullF) meet (rep3 carry pullF pullB meet nest h V) (Spine.symm (Base6.refl meet nest pullF) meet (sq3 carry pullF pullB meet nest B V)))

/-- a word `X` that carries the letter `a` to `b` (`a X ~ X b` in front of one word) carries the cube:
`[a a a] X ~ X [b b b]` in front of every word -/
theorem row3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {a b X t1 : Word}
    (h : K (tri a X t1) (tri X b t1)) (V : Word) :
    K (tri (tri a a a) X V) (tri X (tri b b b) V) :=
  rowt carry pullF pullB meet nest h h h V

/-- the clause at a frame of words: if `X` carries `Y` to `Z` and `Z` to `Y` (`Y X ~ X Z`, `Z X ~ X Y`, each in front
of one word), the cube clause `Y X X X ~ X X X Z` holds at `(X; Y, Z)` in front of every word -/
theorem swap_clause (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {X Y Z t1 t2 : Word}
    (h1 : K (tri Y X t1) (tri X Z t1)) (h2 : K (tri Z X t2) (tri X Y t2)) (V : Word) :
    K (tri Y X (tri X X V)) (tri X X (tri X Z V)) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest Y X X X V))
    (Spine.trans (Base6.refl meet nest pullF) meet (pass3 carry pullF pullB meet nest h1 h2 h1 V) (Base6.glue_of carry pullF pullB meet nest X X X Z V))

/-- a clause of four words in front of every word, `b a a a ~ a a a c`, read as the act of the word `[a a a]` on `b`:
`b [a a a] ~ [a a a] c` in front of every word -/
theorem clause2 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {a b c : Word}
    (cl : ∀ w : Word, K (tri b a (tri a a w)) (tri a a (tri a c w))) (V : Word) :
    K (tri b (tri a a a) V) (tri (tri a a a) c V) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest b a a a V)
  (Spine.trans (Base6.refl meet nest pullF) meet (cl V)
    (Spine.symm (Base6.refl meet nest pullF) meet (Base6.glue_of carry pullF pullB meet nest a a a c V)))

/-! ## Conjugation by a cube, compositional; the catalyst; the middle pull -/

/-- the cube `a a a` carries `[u c w]` to `[u' c' w']` in front of every word when it carries `u` to `u'`, `c` to
`c'` and `w` to `w'`, each in front of one word: one step of the conjugation, so that at each written word it is one closed chain -/
theorem conj_tri (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {a u c w u' c' w' t1 t2 t3 : Word}
    (hu : K (tri a a (tri a u t1)) (tri u' a (tri a a t1)))
    (hc : K (tri a a (tri a c t2)) (tri c' a (tri a a t2)))
    (hw : K (tri a a (tri a w t3)) (tri w' a (tri a a t3))) (W : Word) :
    K (tri a a (tri a (tri u c w) W)) (tri (tri u' c' w') a (tri a a W)) :=
  Spine.trans (Base6.refl meet nest pullF) meet
    (Base6.c3_of carry pullF pullB meet nest _ _ a a (Base6.n23 carry pullF pullB meet nest a u c w W))
  (Spine.trans (Base6.refl meet nest pullF) meet (tail4 carry pullF pullB meet nest hu (tri c w W))
  (Spine.trans (Base6.refl meet nest pullF) meet
    (Spine.symm (Base6.refl meet nest pullF) meet
      (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest u' a a (tri a c w) W)
        (Base6.c3_of carry pullF pullB meet nest _ _ u' a (Base6.n23 carry pullF pullB meet nest a a c w W))))
  (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ u' W (tail4 carry pullF pullB meet nest hc w))
  (Spine.trans (Base6.refl meet nest pullF) meet
    (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest u' c' a (tri a a w) W)
      (Base6.c3_of carry pullF pullB meet nest _ _ u' c' (Base6.n23 carry pullF pullB meet nest a a a w W)))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ u' c' (tail4 carry pullF pullB meet nest hw W))
    (Spine.symm (Base6.refl meet nest pullF) meet
      (Base6.glue_of carry pullF pullB meet nest u' c' w' a (tri a a W))))))))

/-- the catalyst over the lines: if the cube `a a a` carries `u` to `u'` and `v` to `v'`, each in front of one word,
then `u ~ v` gives `u' ~ v'` -/
theorem catalyst (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {a u v u' v' t1 t2 : Word}
    (hu : K (tri a a (tri a u t1)) (tri u' a (tri a a t1)))
    (hv : K (tri a a (tri a v t2)) (tri v' a (tri a a t2))) (h : K u v) : K u' v' :=
  Spine.catalyst (Base6.refl meet nest pullF) meet carry
    (fun u v a b => Base6.c3_of carry pullF pullB meet nest u v a b)
    (fun p q d f => Base6.glue_of carry pullF pullB meet nest p q a d f) (pullB a a) (tail4 carry pullF pullB meet nest hu)
    (tail4 carry pullF pullB meet nest hv) h

/-- the pull through the middle place: `[a u b] ~ [a v b]` gives `u ~ v`. The tie carried into `[a _ b]`, the
nesting at `u` and at `v`, the pull behind along `b b` and the pull in front along `a a` -/
theorem midpull (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {a b u v : Word}
    (h : K (tri a u b) (tri a v b)) : K u v :=
  pullF a a _ _ (flip_rows carry pullF pullB meet nest a b (nest a a u b b) (nest a a v b b) h)

/-! ## The act of a word, composed: on a triple, along a triple, and the cube on three letters -/

/-- the cube `a a a` carries three letters in a row: from `a a a u ~ u' a a a`, `a a a c ~ c' a a a`,
`a a a w ~ w' a a a`, each in front of one word, `a a a u c w ~ u' c' w' a a a` in front of every word (`conj_tri` with
the three letters in a row, not nested) -/
theorem conj3 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {a u c w u' c' w' t1 t2 t3 : Word}
    (hu : K (tri a a (tri a u t1)) (tri u' a (tri a a t1)))
    (hc : K (tri a a (tri a c t2)) (tri c' a (tri a a t2)))
    (hw : K (tri a a (tri a w t3)) (tri w' a (tri a a t3))) (W : Word) :
    K (tri a a (tri a u (tri c w W))) (tri u' c' (tri w' a (tri a a W))) :=
  Spine.trans (Base6.refl meet nest pullF) meet (tail4 carry pullF pullB meet nest hu (tri c w W))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ u' a (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest a a c w W)))
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest u' a a (tri a c w) W))
  (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ u' W (tail4 carry pullF pullB meet nest hc w))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest u' c' a (tri a a w) W)
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ u' c' (Base6.n23 carry pullF pullB meet nest a a a w W))
    (Base6.c3_of carry pullF pullB meet nest _ _ u' c' (tail4 carry pullF pullB meet nest hw W)))))))

/-! ## A tie of letters in front of one word holds one letter further in

A tie of rows in front of one word is tied in front of every word (the tails), and so holds at an even place of a
string by the congruence (`Base6.c3_of`). At an odd place the rows straddle the rows of the string; there the tie
holds when one more word follows it, the next word taken as the word the tie stands in front of. With these two,
every such tie is a rewriting of the letters of a string at every place, and a chain of such rewritings is a chain of
these lemmas. -/

/-- a tie of four words in front of one word holds one place further in, at every word:
`a p q r s n R ~ a p' q' r' s' n R` -/
theorem shift4 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q r s p' q' r' s' t1 : Word}
    (h : K (tri p q (tri r s t1)) (tri p' q' (tri r' s' t1))) (a n R : Word) :
    K (tri a p (tri q r (tri s n R))) (tri a p' (tri q' r' (tri s' n R))) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ a p (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest q r s n R)))
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest a p q (tri r s n) R))
  (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ a R (tail4 carry pullF pullB meet nest h n))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest a p' q' (tri r' s' n) R)
    (Base6.c3_of carry pullF pullB meet nest _ _ a p' (Base6.n23 carry pullF pullB meet nest q' r' s' n R)))))

/-- a tie of six words in front of one word holds one place further in, at every word -/
theorem shift6 (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v) (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) {p q r s t u p' q' r' s' t' u' t1 : Word}
    (h : K (tri p q (tri r s (tri t u t1))) (tri p' q' (tri r' s' (tri t' u' t1)))) (a n R : Word) :
    K (tri a p (tri q r (tri s t (tri u n R)))) (tri a p' (tri q' r' (tri s' t' (tri u' n R)))) :=
  Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ a p (Base6.c3_of carry pullF pullB meet nest _ _ q r (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest s t u n R))))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ a p (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest q r s (tri t u n) R)))
  (Spine.trans (Base6.refl meet nest pullF) meet (Spine.symm (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest a p q (tri r s (tri t u n)) R))
  (Spine.trans (Base6.refl meet nest pullF) meet (carry _ _ a R (tail6 carry pullF pullB meet nest h n))
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.n23 carry pullF pullB meet nest a p' q' (tri r' s' (tri t' u' n)) R)
  (Spine.trans (Base6.refl meet nest pullF) meet (Base6.c3_of carry pullF pullB meet nest _ _ a p' (Base6.n23 carry pullF pullB meet nest q' r' s' (tri t' u' n) R))
    (Base6.c3_of carry pullF pullB meet nest _ _ a p' (Base6.c3_of carry pullF pullB meet nest _ _ q' r' (Base6.n23 carry pullF pullB meet nest s' t' u' n R))))))))

end Six
end Spine
end Tristar3
