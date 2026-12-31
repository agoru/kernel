# The general lemmas and their corollaries

Three files hold the spine of the article (sections 3 and 4): derived rules over the core of the prelude, its six
lines `pushM`, `pullM`, `sym`, `nest`, `tsen` and `trans`, every other letter a word variable and every exchange a
premise in the prelude's own form. `Core.lean` is about one word `t` that carries `a` to `b`, `[t a w] ~ [b t w]`.
`Frame.lean` is about words whose cubes carry one another, `Rules.lean` what the two give at a bond, a third letter
and a power. Each file says at its head what it proves.

The other files are over the eleven lines of `../ternary/`. Their general lemmas are theorems over the rules of the
eleven lines that name no letter: `carry` (compatibility), `pullF` and `pullB` (left and right cancellation), `meet`
(the Euclidean rule) and `nest` (associativity). The carry and the nest are lines of the prelude, the carry under the
name `pushM`; each of the three others is a theorem over the prelude's six letter-free lines (`../prelude/Parts.lean`,
`../prelude/Exchanges.lean`), and `../restated/` writes the chains that bind one of them again over the prelude. Their
parameters are words, their hypotheses congruences at named words or in front of every word. In `SpineSix`, `SpinePow`,
`SpineShift`, `SpineFrames` and `SpineTwin` (its exchanges the section variables, read by `Spine.Six.tail4`) a
congruence of rows that a lemma takes is stated in front of one word, a word variable of its own, and the tails (the
flip and its converse; for a row tied to nothing, `tail2_0`, the nest and the pulls) take it to every word inside the
proof. The clause of `clause2` and the exchanges of `SpineCentre` are taken in front of every word, the form
`Base6.exch_of` gives from the prelude's tie at its pivot; the catalyst of `Spine.lean`, stated rule by rule, keeps its
carryings in front of every word. No lemma names a cube clause. The corollaries apply them at the letters, each cube
clause the exchange of the prelude, a closed tie at its pivot, read at every word (`Base6.exch_of`). Every file is
`module`, then `prelude`, imports files of this folder and of `../prelude/` alone, but no file of `../prelude/` that
imports `SixRead`, itself or through the files it imports (so no lemma reaches a theorem of the kernel read over the
lines); no constant depends on an axiom.

## The check

`check.sh` of this folder, run by `../check.sh` after `prelude/` (`bash lemmas/check.sh WORK` from the Lean folder):
the files those of its list; the form of every file; every file built with the prelude's modules alone on Lean's path,
Lean printing nothing but the lines that say a constant depends on no axiom; the statement of each corollary of
`SixSpine` equal to that of the kernel's theorem it reads, binder names and kinds included
(`../axioms/SameLemmas.lean`); and the audit (`../axioms/AuditLemmas.lean`): every constant depends on no axiom, and
no theorem names a recursor.
