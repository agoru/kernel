# The derivations of the article's other results

The results of the article that are neither theorems of the kernel nor the general lemmas, each derived over the lines
it names. The lines are the eleven: the five that name no letter (`carry`, `pullF`, `pullB`, `meet`, `nest`) and the
six exchanges, each a closed tie at its pivot; `../prelude/Prelude.lean` writes the six exchanges and six letter-free
lines, the carry (there `pushM`) and the nest among them, over which the three others are theorems
(`../prelude/Parts.lean`, `../prelude/Exchanges.lean`). Every chain that binds one of the three is stated over the
prelude and proved from it in `../restated/`. A theorem takes the lines it uses as hypotheses, and a premise of a
theorem (a tie of written words, a closing, an apartness line) is a hypothesis of that theorem alone, so that a
statement with such a premise is a rule. A chain that applies an exchange at a word other than its pivot reads it
there by `Base6.exch_of`, from the tie and the five lines that name no letter. `Readings.lean` states its readings
over hypotheses of their own, the exchanges among them in front of every word, and the clauses of its merges at 3, 5
and 7 (`merge3_*`, `merge5_*`, `merge7_*`), of the isotope act and of the bridges each in front of one word; `law9`,
which `merge9_*` reads, takes its two clauses in front of every word. Every file is `module`, then `prelude`, imports
files of this folder, of `../prelude/` and of `../lemmas/` alone; it has no definition, and no constant depends on an
axiom.

Each file says at its head what it derives, over which lines, and what it leaves to a metatheorem or to a computation.
Beside the theorems there are derived rules: from a premise of two written words (Metatheorem 6.3, items 2 and 4), two
words put in two or three places of one operation among them (`PlaceRules.lean`), between the congruences of
Metatheorem D.4, and between the congruence of Metatheorem 8.3, item 3, and the other congruences that derive it.

What the article marks as computed rests on a program and not on the Lean. Further chains of the same families stand
over the prelude in `../restated/` (`../restated/README.md`).

## The check

`check.sh` of this folder, run by `../check.sh` after `lemmas/` (`bash results/check.sh WORK` from the Lean folder):
the files those of its list; the form of every file; every file built with the modules of the prelude, of the lemmas
and of this folder alone on Lean's path, Lean printing nothing but the lines that say a constant depends on no axiom;
every binder named as a line in `Star.lean`, `Tetra.lean`, `BraidSquares.lean`, `ApartCollapse.lean` and the sources
of `RP` (`check.sh`) one of the eleven lines, the text that `prelude/eleven.py` writes from the prelude (its three
exchanges replaced by the six, `sym` and `trans` by the meet), word for word, in any bracket or after a binding word
(`lines.py`); and the audit (`../axioms/AuditResults.lean`): every constant depends on no axiom, and no theorem names
a recursor.
