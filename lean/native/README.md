# native: results stated as the theorems of `ternary/` are

Theorems in the form of `ternary/`, for results otherwise reached through the least relation, an induction on the
word, a map on words or a model. Every theorem here is a statement `R u v` at terms, for every frame of term variables
and every relation that satisfies the rules it names by `include ... in`. Every file is `module` and `prelude`: no
inductive type is declared, no recursor is named, and there is no `def` (but the readings over the lines, below),
`Eq`, `Or`, `And`, `Exists`, `False` and no axiom. Every file is over a variable sort of words and a variable act,
`{Word : Type}` and `{tri : Word → Word → Word → Word}`, as `prelude/` reads the kernel: no file declares a type of
words or imports `Prelude3`, so every theorem holds for every sort of words and every act, and Lean builds the files
on the kernel's modules, over the same variables (copied by `prelude/gen_kernel.py` into the work folder). Each file
says at its head what it states, but for the files `Axioms*.lean`, which only print the axioms of the declarations they
name.

## Carried laws

A law at a frame **carries** another law at another frame when each rule of the second, at its frame, is a theorem of
the first, at the same relation. Then every theorem of the second holds there by one application. No least relation,
no induction and no map on words is involved: a frame is given by its three terms, and the images of the rules are
closed chains that the theorems at the frame cite.

- a **step**: a property at an operation `[a b c]` from the property at `a`, `b`, `c`, in place of an induction on the
  word;
- a **carried law**: the law of `M` at the merged frame, the clauses, squares and cancellations at a scaled frame, the
  law J at the frame of the cubes, in place of a map on words or a schema over chains;
- a **rule with a premise**: the cancellation of a doubled letter, a rule of the law, or a congruence added to a law, in
  place of the cancellation of a monoid or of the least relation that satisfies a law and a congruence.

A step gives one closed chain at each written word, along that word's own writing; a statement over every word would
need the recursor, and is not made here.

## Rules from a premise

Some files derive a law from another listing of it (Remark B.1), and some take a premise beyond the law: a tie of two
words, or the clauses of a gluing (Derived rule 7.6). Each rule of the listing, and each premise, is a hypothesis of the
theorem.

## The readings over the lines

A theorem here takes the rules of the law it is stated at as hypotheses (binders named `tie_*`), and its own premises
under other names, so it is a rule (a statement with premises beyond the eleven lines). The files `Lines<M>.lean` read
the theorems of `Native<M>` over the eleven lines (`../prelude/README.md`), as `prelude/SixRead.lean` reads the
kernel's: each rule of the law is passed as its derivation from the lines, each premise of the theorem is kept as a
premise of the reading (never discharged, whatever its form), and each reading is a `def` over the lines its body
uses, with the laws of `LinesLaws.lean` beside those of `prelude/Base6.lean`:

| rule | derivation |
|---|---|
| a word tied to itself; symmetry; transitivity | `Base6.refl`, `Base6.symm`, `Base6.trans` |
| `s ~ a`, `s ~ c` give `a ~ c` | `LinesLaw.tie` |
| the congruence at the three places | `LinesLaw.cong` |
| the nesting `[[a b c] d e] ~ [a [b c d] e]` at any words | the line `nest` |
| `[a [b c d] e] ~ [a b [c d e]]`; the glue | `Base6.n23`; `Base6.glue_of` |
| the pull in front, behind, in the middle; of two ties to one word | the lines `pullF`, `pullB`; `LinesLaw.mid`; `LinesLaw.pmF`, `LinesLaw.pmB` |
| the carry at each place | the line `carry`; `Base6.c1_of`, `Base6.c3_of` |
| the exchange `[p q [q q w]] ~ [q q [q r w]]` | `Base6.exch_of` of the line `e<pqr>`, at three distinct letters |

An exchange is a line only at three distinct letters, so the word variables an exchange rule names are read at
the letters `T`, `F`, `B`: at each assignment under which every such rule names three distinct letters, one for
each class up to relabelling (the first variable in the order of the binders `T`, the next with another letter `F`,
then `B`; at the frame `(x, y, z)` this is `T`, `F`, `B`, the frame of `SixRead`). Since `T`, `F`, `B` are variables
of the readings and the six lines are closed under relabelling the letters, every other member of a class is an
instance of its reading: one application of it, not written. Every other word variable stays a variable. A theorem
with a hypothesis left over that is no tie has no reading: a rule of another law (the twin, the law of `M`), or a
premise quantified over words.

A reading with no premise left is a chain, a derivation from the lines at word variables. The others keep ties as
premises and are derived rules, the collapse forms and the conditionals. A reading can be one application of a line
(the nesting at every word is the line `nest`), and up to renaming its word variables one statement can have several
readings. Every reading depends on no axiom (`AxiomsLines.lean`).

## The check

Further chains of the same families stand over the prelude in `../restated/` (`../restated/README.md`). Lean checks each
chain. What the article marks as computed rests on a program and not on the Lean.

```
bash check.sh WORK          # in the Lean folder: builds the kernel into WORK, then runs this folder's check on it
bash native/check.sh WORK   # this folder alone, on the kernel's built modules
```

`native/check.sh` requires the files to be those of its lists, reads the form of each file, builds every file on the
kernel's modules, and requires every theorem printed in `Axioms*.lean` to depend on no axiom. It requires each `def`
of the readings to be a reading of the theorem of its name, builds them on `prelude/`'s modules, requires every
constant printed in `AxiomsLines.lean` to depend on no axiom, and audits every module of the folder on Lean's
environment (no axiom, no recursor named by a theorem). Last, it compares the section variables of every file
`Lines<M>.lean` with the eleven lines (the nine of `prelude/Nine.lean`, `sym` and `trans` read as the meet, and the
three other exchanges of `prelude/Exchanges.lean`), word for word, and requires that no reading binds a type other
than `Word` written. A premise name takes the type of the theorem's premise; that each premise is a tie the whitelist
reads off Lean's types, and `../statements.tsv` pins each statement. It ends with `NATIVE: ALL GOOD`.
