# The prelude of eleven lines

The prelude is a block of section variables over a variable signature: a sort of words `Word`, the act `tri`, the
letters `F`, `B`, `T` and the tie `K`, with eleven lines over them (`Prelude.lean`):

- compatibility, `carry`; left and right cancellation, `pullF` and `pullB`;
- the six cube clauses, the exchanges: `eBTF`, `eFTB`, `eTFB`, `eBFT`, `eTBF`, `eFBT`, each one closed tie at its
  pivot, `[p q [q q q]] ~ [q q [q r q]]` with `p` in front, `q` the cube and `r` behind;
- the Euclidean rule, `meet`, and associativity, `nest`.

The comments of `Prelude.lean` call `carry`, `pullF` and `pullB` the carrier, the six exchanges the legs, and `meet`
and `nest` the centre. These are not the legs and the centre of the article: there the operation is the centre of a
TriStar, a leg is one of its three spokes, and the word on a leg is its load.

The exchanges carry no quantifier. Over the five letter-free lines (carry, the two pulls, meet, nest) each tie gives its
exchange at every word, `[p q [q q w]] ~ [q q [q r w]]` (`Base6.exch_of`), and each tie is that exchange at `w = q`;
so the eleven lines are equivalent, line for line, to the eleven with the exchanges at every word (`Ties`). Wherever a
reading uses an exchange at a word, it passes `Base6.exch_of carry pullF pullB meet nest e…` at that word.

No axiom is declared, and `Prelude.lean` defines no constant. Every theorem read over the lines takes as its hypotheses
the lines it uses, or rules derived from them (`Base6`, `RGRules`), and none depends on an axiom; the definitions are
the readings of `SixRead` alone. Every file is `module`, then `prelude`, and imports files of this
folder alone, besides the kernel's modules written over a variable sort (below).

## What is read over it

| file | namespace | what |
|---|---|---|
| `Prelude.lean` | `Tristar3.PreludeLines` | the signature and the eleven lines, as section variables; it declares nothing |
| `Base6.lean` | `Tristar3.Base6` | what carry, the pulls, meet and nest give: reflexivity, symmetry, transitivity, the nesting at the third place (`n23`), the glue `[[a b c] d e] ~ [a b [c d e]]` (`glue_of`), the carry at the first and the third place (`c1_of`, `c3_of`); a tie of two rows of four in front of one word moved behind and in front of every word (`back4_of`, `front4_of`), and the exchange at every word from its closed tie at the pivot (`exch_of`); the square of a cube regrouped by the glue in front of a word and behind it (`front_cubes`, `back_cubes`) |
| `RGRules.lean` | `Tristar3.RG.Rules` | the rules of the cube law that the lines give, each a theorem over the lines, or the rules of `Base6`, that it names |
| `Orb3.lean`, `TriB.lean`, `TriC.lean` | `Tristar3.RG.Orb3`, `.TriB`, `.TriC` | for one non-cyclic triple of exchanges of each of the three kinds, the other three exchanges |
| `Any3.lean` | `Tristar3.RG.Any3` | for each of the eighteen non-cyclic triples of ties, each of the three ties it gives (`of_BFT_BTF_FBT_TBF` and its kin), read off `Orb3`, `TriB` or `TriC` with the letters relabelled, the three ties passed at every word (`Base6.exch_of`) and the exchange given read at its pivot; one that another of them carries is that one applied (`../relabel.py`) |
| `SixRead.lean` | `Tristar3.RG.Six` | the theorems of `ternary/` read over the eleven lines, at the frame of the letters: one definition for each, `def N := @Tristar3.N Word tri ...`, which passes each rule of the cube law the theorem names as its derivation from the lines |
| `Places.lean` | `Tristar3.PreludePlaces` | the place sets of the act: `cancel_1`, `cancel_2`, `cancel_3`; the letters' cubes at two adjacent places, `square_12`, `square_23` |
| `Ties.lean` | `Tristar3.PreludeTies` | the six exchanges at every word, the exchanges written with a quantifier, each a theorem of its tie and the five letter-free lines (`eBTF_w` and its kin), and each tie from its exchange at every word (`eBTF_of_w` and its kin) |
| `Closing.lean` | `Tristar3.PreludeClosing` | the closings `X^{2k} w ~ L^k w` at `k = 1, 2, 3` in front of a word variable, each a tie written out at its words (no closing defined as a proposition), and each a theorem of the lines at a letter's cube (`cube_close1`, `cube_close2`, `cube_close3`) |
| `ENative.lean` | `Tristar3.ThmEN` | named ties over the eleven lines: the sixth-power tie in front of and behind a word variable (`lapF_w`, `lapB_w`, `lapCF_w`, `lapCB_w`, `lapC_F`, `lapC_B`), the lap passing a word variable, each cube clause at the frames of the cubes and of the fifth powers (`cube_eBTF`, `fifth_eBTF` and their kin), the trefoil relation (`trefoil_w`, `artin`, `artin_w`), with the steps they share |
| `ENativeSix1.lean`, `ENativeSix2.lean` | `Tristar3.ThmEN1`, `Tristar3.ThmEN2` | congruences at pairs of words equal in Q6 (`t0001` and on), each a closed chain of the eleven lines written by the normal form of its words, with the steps they share |

The lines of `SixRead` and of each file of chains are the section
variables of `Prelude.lean`, word for word.

## The kernel over a variable sort

`SixRead` reads the theorems of `ternary/`, which are stated over the kernel's inductive word. `gen_kernel.py` writes
the fourteen modules of `ternary/` other than `Prelude3` again over a variable sort: `tri` for `Word.tri`, and
`{Word : Type}` and `{tri : Word → Word → Word → Word}` as variables. The check writes these copies into its work
folder and builds them there, apart from `ternary/`, whose modules have the same names. For the same
reason this folder is not a library of `lakefile.toml`: its check builds it.

## Generated files

| file | generator | from |
|---|---|---|
| `RGRules`, `Orb3`, `TriB`, `TriC`, `Any3`, `SixRead` | `gen_six.py`, with the saturation `sat.py` | the theorems of the copies with their binders, read by Lean (`../axioms/ScanPrelude.lean`, the command of `../axioms/ScanCmd.lean`) |
| `ENative`, `ENativeSix1`, `ENativeSix2` | `gen_chains.py` | its ties written by name, and `chains.tsv`, one pair of words a row |

`gen_chains.py` passes each file through `../relabel.py`, with the files of the prelude built before `ENative` (the
`ORDER` of `check.sh`) read as written before it, and `ENative` before `ENativeSix1` and both before `ENativeSix2`; a
file cited is imported. A chain carried by a chain written before it (its statement the other's read at a relabelling
of the letters `F`, `B`, `T`, its word variables put to words, its sides possibly exchanged, over lines among its own)
is that chain applied, one application, unless its own proof is as short or shorter; so each tie that another carries
is written by the normal form once, in the first file that has it, and a tie that a file of the prelude already proves
(`Base6.refl` and the cube regroupings of `Base6`, the ties of `Ties`, the copies of `Any3`) is read from it. No chain is
read whose proof reaches a theorem of the kernel read over the lines (`SixRead`), as `Places.square_12` and `square_23`
do, and a file that does not import `SixRead`, itself or through the files it imports, reads no chain of a file that
does.

`Prelude`, `Base6`, `Places`, `Closing` and `Ties` are written by hand.

```bash
python3 -I gen_kernel.py OUT                 # the copies over a variable sort
python3 -I gen_six.py SCAN OUT               # SCAN: the lines `ROW module|name|binders` of the scan
python3 -I gen_chains.py write OUT           # the three files of chains
```

## The check

`check.sh` of this folder, run by `../check.sh` before `native/`, which imports its copies (`bash prelude/check.sh WORK` from the Lean folder, on
a work folder where `../check.sh` has built the command of the audits):

1. the copies over a variable sort, built with the work folder alone on Lean's path, each `#print axioms` line saying
   that the theorem depends on no axiom;
2. the scan of the copies: their theorems with their binders;
3. every generated file byte for byte what its generator writes, and the `.lean` files of the folder exactly those
   written by hand and those generated;
4. the form of every file: `module`, then `prelude`; its imports files of this folder or copies; no `axiom`,
   `opaque`, `unsafe`, `extern`, `implemented_by`, `partial`, inductive type, structure, class, instance, `Eq`,
   `And`, `Or`, `Exists`, `False`, `True`, `Nat`, `Classical`, recursor, `match`, tactic, `sorry`, connective or
   equation outside its comments; a definition only in `SixRead`, each the reading of the theorem of `ternary/` of its
   name;
5. the lines: `Prelude.lean` declares nothing and writes the eleven lines, its six exchanges the closed ties at the
   pivots; they are the section variables of `SixRead` and of each file of chains, word for word;
6. every file built in the order of its imports, each `#print axioms` line saying that the theorem depends on no axiom;
7. the audit (`../axioms/AuditPrelude.lean`): every constant of the copies, of the prelude and of the files read over it
   depends on no axiom, and no theorem names a recursor; the modules audited are the copies and the files of the folder;
8. the number of readings, one for each theorem of `ternary/`, and of the theorems of each file.
