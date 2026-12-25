# The general lemmas and their corollaries

The general lemmas are theorems over the rules of the prelude that name no letter: `carry` (compatibility), `pullF` and
`pullB` (left and right cancellation), `meet` (the Euclidean rule) and `nest` (associativity). Their parameters are
words, their hypotheses congruences at named words or in front of every word. In `SpineSix`, `SpinePow`,
`SpineShift`, `SpineFrames` and `SpineTwin` (its exchanges the section variables, read by `Spine.Six.tail4`) a congruence of rows
that a lemma takes is stated in front of one word, a word variable of its own, and the tails (the flip and its converse; for a row tied to nothing, `tail2_0`, the nest and the pulls) take it to every word
inside the proof. The clause of `clause2` and the exchanges of
`SpineCentre` are taken in front of every word, the form `Base6.exch_of` gives from the prelude's tie at its pivot; the
catalyst of `Spine.lean`, stated rule by rule, keeps its carryings in front of every word. No lemma names a cube
clause. The corollaries apply them at the letters, each cube clause the exchange of the
prelude, a closed tie at its pivot, read at every word (`Base6.exch_of`). Every file is `module`, then `prelude`,
imports files of this folder, of `../prelude/` and the copy of `../native/NativeCubeShell.lean` over a variable sort
that `check.sh` writes into its work folder (for `ShellBonds`) alone, but no file of `../prelude/` that imports `SixRead`,
itself or through the files it imports (so no lemma reaches a theorem of the kernel read over the lines); no constant
depends on an axiom.

| file | what |
|---|---|
| `Spine.lean` | the lemmas stated rule by rule, over any ternary operation: the pad (a congruence carried into the middle place of `[w _ e]`, regrouped in front of the pad `t e`, the pad cancelled behind) and its mirror `padF`; the flips `flip2FB` to `flip6BF` (a row of two, four or six words congruent in front of one word is congruent behind every word, and back); the catalyst |
| `SpineSix.lean` | the same over the prelude's rules: the flips and `flip_rows`; rows in front composed (`mul2`, `pass3`, `rowt`, `act3`, `row3`, `sq3`, `pow3`, `rep3`); the clause at a frame of words (`swap_clause`, `clause2`); the catalyst (`conj_tri`, `conj3`, `catalyst`); the middle cancellation (`midpull`); a row one place further in (`shift4`, `shift6`) |
| `SpineCentre.lean` | the centre lemmas over words that name no letter: the turn (`turn`, `turn_cube`), the pass of a load (`pass`), the sixth powers (`lap`) |
| `SpinePow.lean` | the clause at the frames of the third, fifth and seventh powers from the act of a cube on two words (`clause3`, `clause5`, `clause7`) |
| `SpineShift.lean` | a row of eight, ten or twelve words: from one word to every word (`tail8`, `tail10`, `tail12`, through a row of two) and one place further in (`shift8`, `shift10`, `shift12`); two rows of unequal lengths `M`, `N` from one word to every word (`tailM_N`, through rows of two or of none, at the lengths `results/` uses) |
| `SpineFrames.lean` | the clause at a frame of words `(X; Y, Z)`, `Y X X X ~ X X X Z` in front of every word, moved to other frames: to `(a⁶ X; b⁶ Y, c⁶ Z)`, the lap shift, when the three laps are tied and the laps of `a` and `b` pass `X` and `Y` (`frame_shift`: the article's (M3), and over the five core lines the statement of `../native/NativeScale.lean`'s `lapstep_F`, which is over native's rules); to `([l1 l2 X]; [m1 m2 Y], [n1 n2 Z])` for rows of two words tied and passing the loads (`frame_central`, the general form of `frame_shift` up to the bracketing of the laps; no file applies it); to `([h X g]; [h Y g], [h Z g])`, the conjugation, when the row `g h` passes `X` and `Z` (`frame_conj`); a row of two words that passes three words passes their act (`central_tri`, the general form of `../results/ClosingEquiv.lean`'s `lap_step`, whose row is a lap written as a comb); the lap of a word `a` passes a load two copies of `a` longer (`selfpass_step`) |
| `SpinePad.lean` | the base cancellations of `../prelude/Base6.lean` as one application of the pad each |
| `SpineTurns.lean` | the centre lemmas at the cube clauses: the two cycles of turns, the six turns on cubes, the sixth powers of `F` and `B` against that of `T`, and products of turns |
| `SpineMirror.lean` | the mirror between words self-dual at one letter, at one pair, as one application of the catalyst |
| `SixSpine.lean` | every theorem of the kernel read over the prelude (`../prelude/SixRead.lean`) proved from the lemmas, over exactly the letters and the rules of its reading, or read from a chain written before it that carries it (`../relabel.py`); no proof names a theorem of the kernel |
| `Loops.lean` | the closing loops: at each word of three letters other than a cube, a loop of turns at a shared load that the word's square closes; the laps and the turns by the centre lemmas, or read from a chain of an earlier file that carries them, the loops read at relabelled frames, each loop that a chain written before it carries read from that chain (`../relabel.py`) |
| `FrameCubes.lean`, `FrameFifths.lean` | every corollary of `SixSpine` read at the frame of the cubes and at that of the fifth powers, each exchange there a closed tie at the frame's word of its pivot, a corollary of the lemmas or read from one, or else by `Any3` from three of them |
| `SpineTwin.lean` | the chains of the congruences of strings carried to the twin, the law `x y y y ~ c c c x`, by the exchange of strings: each a chain of the twin's rules at the same places |
| `ShellBonds.lean` | the bonds of the tetrahedral assembly behind every word, each the flip `Spine.flip4FB` of the bond in front, and the bonds at seven letters read off them |

## Generated files

`src/` holds the generators, in Python with its standard library alone. `paths.tsv` holds the chains of the congruences
of strings that `src/search_str.py` finds, breadth first from both ends, over the kernel's theorems.

| file | written by |
|---|---|
| `SpinePow.lean`, `SpineShift.lean` | `src/gen_pow.py`, `src/gen_shift.py 8 10 12 4:0 6:0 10:0 12:0 2:6 4:12 6:18` |
| `SpineFrames.lean` | `src/gen_spine_frames.py` (each proof a path of steps on the rows of words, the engine of `../results/src/shells/chainlib.py` written out) |
| `SixSpine.lean` | `src/gen_cor.py` (each theorem proved from the lemmas), `src/gen_frame3.py` and `src/gen_frame_cor.py` (the theorems read at a frame), `src/gen_orbit.py` (each orbit of the relabellings proved once), `src/gen_closure.py` (the congruences of strings as chains of earlier ones), then `src/gen_six_spine.py` (each over exactly the rules of its reading; its text then through `../relabel.py`) |
| `Loops.lean` | `src/gen_loops.py` (the chains, by a search over the words of one length, written into WORK/lemmas as `LoopsChain`) and `src/gen_loops_orb.py`, which then writes `LoopsChain` again, each chain one application of the chain that carries it (a loop of `Loops`, or the chain of an earlier file that loop is read from; `../relabel.py`), so `LoopsChain` proves no loop a second time |
| `FrameCubes.lean`, `FrameFifths.lean` | `src/gen_frames.py` (its text through `../relabel.py`) |
| `SpineTwin.lean` | `src/gen_twin.py` |
| `ShellBonds.lean` | `src/shell_over_var.py` (the assembly of `../native/NativeCubeShell.lean` over a variable sort of words) and `src/gen_shell.py` |

## The check

`check.sh` of this folder, run by `../check.sh` after `prelude/` (`bash lemmas/check.sh WORK` from the Lean folder):
every generated file byte for byte what its generators write; the form of every file; every file built with the
prelude's modules alone on Lean's path, Lean printing nothing but the lines that say a constant depends on no axiom; the
statement of each corollary of `SixSpine` equal to that of the kernel's theorem it reads, and of each loop to that of its
chain, binder names and kinds included (`../axioms/SameLemmas.lean`); and the audit (`../axioms/AuditLemmas.lean`):
every constant depends on no axiom, and no theorem names a recursor.
