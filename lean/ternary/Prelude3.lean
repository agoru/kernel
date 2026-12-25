module

prelude

/-!
# The cube law: the word and the law

The carrier of `ternary/` and its one law, the cube law, and nothing else. Every other file of `ternary/` is written from this one and
the T++ sources of `modules/` by `emit.py`, whose grammar has no form for a definition, a recursor, `False`, `Empty` or
`Classical`, and no hypothesis but the law's rules and the premises of its derived rules.

**The word** is the inductive type of the three letters `A`, `B`, `C` and the act `tri`: three and one. Lean builds its
recursor in the background; no file of the kernel names it.

**The law** is a block of `variable`s: a frame `(x, y, z)` of three words, a relation `R` on words (at the twin's pull
law, a relation of each twist too, below), and each rule a hypothesis over them. No relation is defined here, least or
other. Every theorem of the kernel says: for every frame and every relation `R` that holds the rules it names, `R u v`.
Its proof is a chain of those rules read at that one `R`; a premise of a derived rule is a fact of that `R` and yields
only another tie of that `R`, so no statement of the kernel reads a tie at another relation.

**The form**: the frame of three words, the law stated at every frame; the relation `R`, every
theorem stated at every `R` that holds the rules; and the relation's own rules, reflexivity (`tie_refl`), the meet
(`tie_meet`: from `s ~ a` and `s ~ c`, `a ~ c`) and the congruence of the act (`tie_cong`).

**The rules**, assumed: the nesting at a letter, `[[a b c] d e] ~ [a [b c d] e] ~ [a b [c d e]]` with `c` one of
the three letters (`tie_N12_*`, `tie_N23_*`); the side's six clauses in front of every word; and the demand. In each
clause `a` is a letter, `b` another and `c` the third.

**The side, this law: Q6**. The cube clauses (P1), `b.aaa.w ~ aaa.c.w` (`tie_F_*`). The other side the
emitter writes is the twin (T1), `a.bbb.w ~ ccc.a.w`; X, the meet of the two each with its square, is the third.

**The demand, this law: the pull-back along the contexts of a doubled letter**. The context of a doubled letter,
`[c c _]` in front and `[_ c c]` behind, is listed, and its pull-back is assumed: from `[c c u] ~ [c c v]`,
`u ~ v` (in front, undo, `tie_pbF_*`), and from `[u c c] ~ [v c c]`, `u ~ v` (behind, odnu, `tie_pbB_*`), a rule with
one premise each. The push-forward along a context is the congruence (`tie_cong`); the saturation along a context ties
a word to itself alone, so it is not written. One letter is no context of the act, since a word has an odd count of
letters: the doubled letter is the narrowest. The contexts are listed because a pull-back along a map that folds adds
ties: along `a -> a^3`, `a^3 a^3 = a^6` is tied to `b^6`, and so `[a a w]` to `[b b w]`.

At the Q6 side the six clauses behind every word (from the front clauses, N and the pull-back behind) and the square,
in front and behind (from the clauses, N and the pull-back in front, or behind), are theorems (`Q6`). The other demand
the emitter writes, `square`, has the clauses behind and the square in place of the pull-backs, every rule an identity:
a law that cannot carry the separations between scales in the kernel's form.

Its rules sorted as one 3+1:

| slot | prelude item | rule | names |
|---|---|---|---|
| +1 | the form | the nesting at a letter (N) | `tie_N12_*`, `tie_N23_*` |
| SD | self | the side's six clauses in front | `tie_F_*` |
| D | undo | the pull-back along a doubled letter in front | `tie_pbF_*` |
| D' | odnu | the pull-back along a doubled letter behind | `tie_pbB_*` |

**Self-similarity, by instantiation**. At the Q6 side no map of the frame is a rule. The law is stated at
every frame, so a theorem read at another frame is one application: its letters passed as three words and each rule it
names as that rule's image there. At a relabelling of the frame the image of each rule is a rule (`Q6`: the five
relabellings); at the frame of the fifth powers, `(x^5, y^5, z^5)`, it is a theorem (`Q6Frame5`: the frame `lv5`, with
`Q6Levels5`), so each theorem of the kernel holds at that frame by one application, and at the frame of its fifth
powers by two. The copies, the three twists and `a -> a^5`, each a relation beside `R` with its
push-forward, its pull-back and its saturation, are no rules here: at a closed tie the push-forward along one is the tie
read at a frame. A premise carried along `a -> a^5` is no theorem of these rules, and the files that carry one write the
copies after the law, as an extension (`native/`).

At the Q6 side, what follows is in `Q6` and the files over it: closed ties, each saying that its pair holds at every
`R` that holds the rules it names, and no more. What reads a tie as a premise and concludes something else about the
words (a count kept, a separation, an invariant, a cancellation, the cut) is elimination: it needs the least such
relation, and the kernel names none. Those statements are the bridge's, on a least relation the bridge names
(`bridge/Least3`), and none is proved in the kernel's form. That at the frame of the letters it ties exactly the
words equal in `Q6`, the monoid of the cube clauses and the square, is one of them (`bridge/Q6Free`).

Under `prelude`: the word is the one inductive type, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

/-! ## The word -/

inductive Word : Type
  | A : Word
  | B : Word
  | C : Word
  | tri : Word → Word → Word → Word

/-! ## The law

The frame `(x, y, z)`, the relation `R` and the law's rules, each a hypothesis over them.
Every other file of the kernel writes this block again, byte for byte, and each of its theorems names, by `include`,
the rules its chain applies. -/

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (Word.tri (Word.tri a b x) d e) (Word.tri a (Word.tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (Word.tri (Word.tri a b y) d e) (Word.tri a (Word.tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (Word.tri (Word.tri a b z) d e) (Word.tri a (Word.tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (Word.tri a (Word.tri b y d) e) (Word.tri a b (Word.tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (Word.tri a (Word.tri b z d) e) (Word.tri a b (Word.tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (Word.tri z x (Word.tri x x w)) (Word.tri x x (Word.tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (Word.tri x y (Word.tri y y w)) (Word.tri y y (Word.tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (Word.tri z y (Word.tri y y w)) (Word.tri y y (Word.tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (Word.tri x z (Word.tri z z w)) (Word.tri z z (Word.tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (Word.tri y z (Word.tri z z w)) (Word.tri z z (Word.tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (Word.tri y y u) (Word.tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (Word.tri z z u) (Word.tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (Word.tri u y y) (Word.tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (Word.tri u z z) (Word.tri v z z) → R u v)

/-! The rules, by kind:

* The relation's own rules (the form): `tie_refl`, `tie_meet`, `tie_cong`.
* The nesting at a letter (N): `tie_N12_x`, `tie_N12_y`, `tie_N12_z`, `tie_N23_x`, `tie_N23_y`, `tie_N23_z`.
* The six clauses in front of every word: `tie_F_yxxx`, `tie_F_zxxx`, `tie_F_xyyy`, `tie_F_zyyy`, `tie_F_xzzz`,
  `tie_F_yzzz`.
* The pull-back along a context, a doubled letter in front and behind: `tie_pbF_x`, `tie_pbF_y`, `tie_pbF_z`,
  `tie_pbB_x`, `tie_pbB_y`, `tie_pbB_z`.
-/
end

end Tristar3

