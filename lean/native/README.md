# native: results in the form of the kernel

Theorems in the form of `ternary/`, for results that `bridge/` reaches through the least relation, an induction on the
word, a map on words or a model. Every theorem here is a statement `R u v` at terms, for every frame of term variables
and every relation that satisfies the rules it names by `include ... in`. Every file is `module` and `prelude`: no
inductive type is declared, no recursor is named, and there is no `def` (but the readings over the lines, below), `Eq`,
`Or`, `And`, `Exists`, `False` and no axiom. Every file is over a variable sort of words and a variable act, `{Word : Type}` and
`{tri : Word → Word → Word → Word}`, as `prelude/` reads the kernel (`oversort.py`, applied by each generator to what it
writes): no file names the kernel's inductive word or imports `Prelude3`, so every theorem holds for every sort of words
and every act, and Lean builds the files on the kernel's modules written over the same variables
(`prelude/gen_kernel.py`, into the work folder).

## Carried laws

A law at a frame **carries** another law at another frame when each rule of the second, at its frame, is a theorem of
the first, at the same relation. Then every theorem of the second holds there by one application. No least relation,
no induction and no map on words is involved: a frame is given by its three terms, and the images of the rules are
closed chains that the theorems at the frame cite.

| use | in place of | files |
|---|---|---|
| a **step**: a property at an operation `[a b c]` from the property at `a`, `b`, `c` | an induction on the word | `NativeSteps`, `NativeScale` |
| a **carried law**: the law of `M` at the merged frame; the clauses, squares and cancellations at a scaled frame; the law J at the frame of the cubes | a map on words, a schema over chains | `NativeMerge`, `NativeScale`, `NativeJ`, `NativeCubes` |
| a **rule with a premise**: the cancellation of a doubled letter, a rule of the law; a congruence added to a law | the cancellation of a monoid; the least relation that satisfies a law and a congruence | `NativeReadback`, `NativeScale`, `NativeJ`, `NativeCubes`, `NativeTwin` |
| a **premise written out**: the push-forward or the pull-back of a premise along a map (the cube map `a -> aaa`, a relabelling of the letters), written at its instance | a map on words, read as a relation | `NativeCubes`, `NativeCycle` |

A step gives one closed chain at each written word, along that word's own writing; a statement over every word would
need the recursor, and is not made here.

## The files

| file | content |
|---|---|
| `NativeSteps` | the lift of nesting (`nest12_tri`, `nest23_tri`), the lift of a clause (`clause_lift_front`, `clause_lift_back`), the lap passes an operation (`lap_passes_act`), the step of the tower (`tower_act_*`, `tower_centre_*`), two loads tied tie the third (`two_loads_tied_third_tied`) |
| `NativeMerge` | the clauses of `M` at the merged frame `(xxz, yyx, zzy)` in front of every word and behind it (`merged_F1`, `merged_F2`, `merged_B1`, `merged_B2`), two theorems of the law of `M` there by application (`braid_meet_xz_merged`, `braid_meet_xy_merged`), the merge after the level (`merge5_yx_xz`) |
| `NativeReadback` | from the cancellation of the doubled `x`, in front and behind: the cancellation at each other pair of letters, in front (`readback_<a><b>`) and behind (`readback_back_<a><b>`) |
| `NativeScale` | the lap passes each letter (`lap_passes_<a><b>`); the frame `(x^3, y^3, z^3)` (`scale3_*`); a clause, a square and a cancellation of a frame hold at that frame behind the lap (`lapstep_*`); the frame `(x^7, y^7, z^7)` by one application (`scale7_*`) |
| `NativeLoads` | two loads tied tie the third (`loads_tied_third_<a><b>`); cancellation in front at a doubled letter from cancellation behind, at words that the lap passes (`undo_of_odnu_<c>`) |
| `NativePeriod` | the lap's step both ways: the clause, the square and the cancellation at the frame `(x^6 X, y^6 Y, z^6 Z)` give the same at `(X, Y, Z)` (`lapback_*`); a rule at a parameter holds at a tied parameter (`*_of_tied`); the square of a word that exchanges two loads passes them (`square_passes_b`, `square_passes_c`); `x^9` and `x^27` are `x^3` behind one and four laps (`tower9_lap`, `tower27_lap`) |
| `NativeFrame7` | the frame `(x^7, y^7, z^7)`: each clause and cancellation there by one application of `lapstep_*` (`frame7_*`); the clause at `x^49` (`read49_F_yx`); the clause at `x^13` (`step13_F_yx`); the lap passes `x^6 X` when it passes `X` (`pass_lapped`) |
| `NativeSelfSim` | the law at the frame `(x^7, y^7, z^7)` read as self-similarity (`read7_B_yxxx`, `read7_SF_x_y`, `frame7_f5_tied_x`); `frame7_F_yxxx` at its own image (`frame49_F_yxxx`); one relation with the law at `(x, y, z)` and a clause at `(x, x, z)` ties `y` to `x` (`twoframe_ties_yx`) |
| `NativeFloor` | thirteen of the twenty-one rules carry the other eight (section `E13`) |
| `NativeOneThree` | the law as the congruence and one triplet of rules at the frames of one map of order six: each of the sections `Seven`, `Row3_x`, `Row3_z` and `Nine` carries the twenty-one; on `R` alone, three frames in a row with the centre give the fourth, and six steps return (`Step6`); the twenty-one carry each instance of the triplet (`Instances`) |
| `NativeCubeShell` | the bonds of the cube shell at its far pairs, with the nesting at the six loads and the clauses in front (`bond4F_*`, `bond4B_*`, `bond7_*`, `bondF_*`, `bondB_*`) |
| `NativeJ` | the law J at the frame `(x, y, z)`, the clauses of the cube law and of the twin with the nesting and the cancellations: J ties the hub (`J_hub_*`); either law with the hub holds the other's clauses (`hub_TF_*`, `thub_F_*`); J holds each fold congruence of two contexts (`Jheld_*`); J with a cross congruence ties two letters (`Jcross_*`) |
| `NativeCubes` | the frame of the cubes `(xxx, yyy, zzz)`: each rule of J there is a theorem of each law (`cube1_*`, `cube2_*`, `cubeF_tw_*`, `cubeTF_q6_*`, `cubeTF_tw_*`); `xxx ~ yyy` gives `x ~ y` in the cube law (`q6_c1`); each law holds the cube image of each fold congruence (`cubeheld_q6_*`, `cubeheld_tw_*`); the cube law with a cross congruence ties two letters (`q6_cubeframe_*`) |
| `NativeTwin`, `NativeTwinMirror` | the twin with one cross congruence of two contexts ties two cubes (`twin_<frame>_<F or B>_<PQ>_<RS>`; the frame of the mirror merge in the second file) |
| `NativeCycle`, `NativeCycleMirror` | with the squares tied at the letters, the hubs `bb.a ~ cc.a` as premises (those at `xy` and `xz`, six; the hub at `yz` is their meet), the twin ties each fold congruence at each letter, in front and behind (`twin_cycle_*`); each hub from the twin's `b^6.aaa ~ c^6.aaa` with the pull-back along the cube map at that one pair as premise (`twin_cycle_hub_<b><c>_<a>`) |
| `NativeOneAction` | the law read as one action of period six and one exchange (namespace `Tristar3.One`): `undo2_*`, `undo2B_*`, `odnu2_*`, `undo3_*`, `odnu3_*`; the cancellation along `[a b _]` in front and `[_ a b]` behind (`pbF2_<a><b>`, `pbB2_<a><b>`); `a^3 b a^3` is a lap followed by the image of `b` under the twist that keeps `a` (`screw3_<a><b>`) |
| `NativeSelfPlace` | inside the middle place of an operation, two letters and any word re-bracket (`mid_lift`); with cancellation through the middle place at a letter as a hypothesis, the same outside any operation (`top_lift`, `front_behind`); the nesting at two words gives that cancellation at those two (`self_pull_at`, `self_pull_of_nest`) |
| `NativeOutNest` | the nesting with `x` at the two outer places, `[[x b c] d x] ~ [x [b c d] x] ~ [x b [c d x]]`, as a hypothesis (`out12`, `out23`), with the law's rules at `x`, gives the nesting at every word (`nest12_of_out`, `nest23_of_out`) |
| `NativeNestOne` | the first nesting rule at every word, as a hypothesis, with the cancellations at `x` and the congruence, gives the second (`nest23_of_nest12`) |
| `NativeShellFold` | a shell that closes the frame's letters folds the frame, each theorem one closed chain with the closing as its premise: `x^n ~ y^n` gives `x ~ y` (`shell_letters_fold_<n>`, n = 3, 5, 7, 11, 13), `x^4 w ~ y^4 w` gives `xx w ~ yy w` (`shell_letters_fold_4`), a load closed on the lap gives a neutral word (`shell_lap_closing_4`, `_8`); and `aaa bb ~ cc aaa` at the six ordered pairs (`hub_turns_load_<a><b>`) |
| `NativeShellWalk` | the shell of `n`, the walk `xxyy` closed at `n` passing each letter (hypotheses `sh<n>_<a>`): the walk the other way and turned by a cube (`walk_rev_<n>`, `walk_cube_x_<n>`); two shells give the shell of their common divisor (`join_<n>_<m>`); a multiple (`multiple_<n>_<k>`) |
| `NativeEmerge` | (namespace `Tristar3.Emerge`) self-similarity by instantiation: each of the eighteen rules that name the frame, at the frame `(x^5, y^5, z^5)` and at `(x^25, y^25, z^25)`, a theorem of the twenty-one at `(x, y, z)` (`law5_*`, `law25_*`); the twist of a theorem as the theorem at the twisted frame (`twist_law5_F_yx`) |
| `NativeShellLaw` | (namespace `Tristar3.ShellLaw`) the shell law carried by the rules of `NativeCubeShell`: the clauses behind every word at the ordered pairs of one TriStar (`shell_B_*`) and the sixth powers in front and behind, at each pair and at the far pairs through each crossing load (`shell_SF_*`, `shell_SB_*`) |
| `NativeBraidLaw`, `NativeBraidMerge` | the congruences of the law of `M` at the frame `(x, y, z)`, with its rules as hypotheses (`Braid.<module>_<name>`), each read off `braid/`; then each carried by one application to the cube law at the merged frame `(xxz, yyx, zzy)` (`merge_<module>_<name>`), and those that need neither the nesting at every word nor the cancellations, as theorems of the cube law at the same frame (`kernel_<module>_<name>`) |
| `NativeMergeCycle` | the cube of a letter carries a merged letter to a doubled operation (`cube_moves_<a>_<m>`), the merge of `xz`, `yx`, `zy` is two cubes (`merged_pair_*`), a merged letter and a doubled operation give a doubled operation and a cube (`doubled_pair_*`), and the merge of the lap of `M` is `x^18` (`merge_lap`) |
| `NativeCollapse`, `NativeCollapseWords`, `NativeCollapseContexts` | separations in collapse form at the letters: each theorem takes the congruence of two words as its one premise and concludes a congruence of two letters from the law's own rules (`collapse_<u>_<v>`, `collapse_xyz_xxx` and the nine of `bridge/Path3` in a context of one letter; with a word behind at each written letter, `collapse_P_T_<w>`, `collapse_<a>9_<b>9_<p><w>` and their kin, the separations at a word variable, written one member at a time) |

## The readings over the lines

A theorem here takes the rules of the law it is stated at as hypotheses (binders named `tie_*`), and its own premises
under other names, so it is a rule (a statement with premises beyond the eleven lines). The files `Lines<M>.lean` read
the theorems of `Native<M>` over the prelude's eleven lines, as `prelude/SixRead.lean` reads the
kernel's: each rule of the law is passed as its derivation from the lines, each premise of the theorem is kept as a
premise of the reading (never discharged, whatever its form), and each reading is a `def` over the lines its body
uses. `gen_read.py` writes them from the
scan of the built theorems (`axioms/ScanForms.lean`, `axioms/ScanNative.lean`), with the laws of `LinesLaws.lean` beside
those of `prelude/Base6.lean`:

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
instance of its reading: one application of it, not written. Every other word variable stays a variable. A theorem is read when each hypothesis left over
(a premise, or a rule of no form above) is a tie; a reading whose conclusion ties a word to itself at the letters is
left out, and so is a theorem with a hypothesis left over that is no tie (a rule of another law: the twin, the law of
`M`; a premise quantified over words, such as a nesting or a pull-back at every word).

`native/check.sh` prints how many readings have no premise left (derivations from the lines at word variables,
chains), how many keep ties as premises (derived rules: the collapse forms and the conditionals), how many put two
variables at one letter (of `NativeShellLaw`, whose shell has five letters), and how many readings are left out and
theorems not read. A reading can be one application of a line (the nesting at every word is the line `nest`), and up
to renaming its word variables one statement can have several readings. Every reading depends on no axiom
(`AxiomsLines.lean`).

## Generated files and the check

The files are written by `gen.py`, `gencarry.py`, `gen_pairs.py`, `gen_cycle.py`, `gen_collapse.py`, `gen_floor.py`,
`gen_one.py` and, for the modules of `port/`, `gen_port.py` with the chain finder `port/eng.py`; the readings over the
lines (`LinesLaws.lean`, `Lines*.lean`, `AxiomsLines.lean`) by `gen_read.py` from the scan.
The chains are found outside Lean by a closure on strings or a search; Lean checks each one.

```
bash check.sh WORK          # in the Lean folder: builds the kernel into WORK, then runs this folder's check on it
bash native/check.sh WORK   # this folder alone, on the kernel's built modules
```

`native/check.sh` requires each file to be what its program writes, reads the form of each file, builds every file on
the kernel's modules, and requires every theorem printed in `Axioms*.lean` to depend on no axiom. Then it scans the built
theorems, requires the readings to be what `gen_read.py` writes from the scan and each `def` of them a
reading of the theorem of its name, builds them on `prelude/`'s modules, and requires every constant printed in
`AxiomsLines.lean` to depend on no axiom. Last, it compares the section variables of every file `Lines<M>.lean` with
the eleven lines of `prelude/Prelude.lean`, word for word, and requires that no reading binds a
type other than `Word` written. A premise name takes the type of the theorem's premise; that each premise is a tie is
what `gen_read.py` selects, and the comparison with its output pins it: no step reads it off Lean's types. It ends with
`NATIVE: ALL GOOD`. `floor.py` computes, in finite models, that no twelve of the twenty-one rules
carry the law; it is run by hand.
