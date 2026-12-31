# The prelude of twelve lines

The prelude is a block of section variables over a variable signature: a sort of words `Word`, the act `tri`, the
letters `F`, `B`, `T` and the tie `K`, with twelve lines over them (`Prelude.lean`): three with one tie as premise, the
six exchanges, and three on the nesting and the chain. The six that name no letter:

- `pushM`, a tie pushed between two words, `u ~ v` gives `[a u c] ~ [a v c]`; `pullM`, pulled out from between two
  words, `[a u b] ~ [a v b]` gives `u ~ v`; `sym`, a tie read backwards, `u ~ v` gives `v ~ u`;
- `nest`, the bracket moved from the first place to the middle one, `[[a b l] d e] ~ [a [b l d] e]`; `tsen`, from the
  middle place to the last, `[a [b l d] e] ~ [a b [l d e]]`; `trans`, two ties chained, `u ~ v` and `v ~ w` give
  `u ~ w`.

Every word read backwards, `nest` and `tsen` are each the other, the tie read backwards too; `pushM`, `pullM`, `sym`
and `trans` are themselves. A tie is pushed and pulled at the middle place alone, the one that reading backwards
fixes; at the two outer places the pushes and the pulls are theorems (below). No line is a special case that takes two
of its words as one. Premise and conclusion exchanged, `pushM` and `pullM` are each the other, and `sym` is itself.

Six are the cube clauses, the exchanges `eBTF`, `eFTB`, `eTFB`, `eBFT`, `eTBF`, `eFBT`, each one closed tie at its
pivot, `[p q [q q q]] ~ [q q [q r q]]` with `p` in front, `q` the cube and `r` behind, one for each order of the
letters. The prelude writes the six, so none is picked: every relabelling of the letters fixes the twelve lines as a
set.

None of the six letter-free lines is a theorem over the eleven other lines: each fails alone in a model of them
(`../../tests/parts.py`). The six exchanges are not independent: any three that are no cyclic triple give the other
three over the letter-free lines (`../restated/RestatedAny3.lean`, the eighteen non-cyclic triples, three theorems for
each, from the eighteen theorems of `Any3`), and a cyclic triple gives no other (shown by a model).

The nine lines of `Nine.lean` are an equivalent form: compatibility, `carry`, which is `pushM` by another name;
left and right cancellation, `pullF` and `pullB`; three of the exchanges, `eTFB`, `eTBF`, `eFBT`; symmetry, `sym`, and
transitivity, `trans`; and associativity, `nest`. The two forms derive each other, each derivation a term of Lean with
no axiom:

- `Parts.lean`, from the letter-free lines of `Prelude.lean`: `pullF_of` (from `pushM`, `pullM`, `sym`, `nest` and
  `trans`) and `pullB_of` (the same with `tsen` in the place of `nest`); with them reflexivity, `refl_of`, the outer
  associativity `[[a b l] d e] ~ [a b [l d e]]`, `glue_of` (from `nest`, `tsen` and `trans`), and the push into the
  last and into the first place, `pushF_of` and `pushB_of`;
- `Parts.lean`, from the nine: `pullM_of` and `tsen_of`;
- `Exchanges.lean`, from the nine: the three other exchanges, `eBTF`, `eFTB` and `eBFT`, each binding the nine lines in
  their order (`RG.Any3.of_FBT_TBF_TFB_BTF`, `_FTB` and `_BFT`, the meet passed as `meet_of sym trans`); and the
  meet, `K a c -> K b c -> K a b`, from `sym` and `trans` (`meet_of`).

The readings and the chains below are written over eleven lines: `carry`, `pullF`, `pullB`, `meet`, `nest` and the six
exchanges. All eleven hold over the twelve, by the theorems above; `../restated/` writes the chains again over the
twelve, each with its statement. So the twelve, the nine and the eleven lines give the same ties (a metatheorem, from
these derivations).

The comments of `Prelude.lean` call `pushM`, `pullM` and `sym` the carrier, the six exchanges the legs, and `nest`,
`tsen` and `trans` the centre. These are not the legs and the centre of the article: there the operation is the
centre of a TriStar, a leg is one of its three spokes, and the word on a leg is its load.

The exchanges carry no quantifier. Over the letter-free lines each tie gives its exchange at every word,
`[p q [q q w]] ~ [q q [q r w]]` (`Base6.exch_of` over the eleven lines, `Restated.Base6.exch_of` over the prelude),
and each tie is that exchange at `w = q`; so the eleven lines are equivalent, line for line, to the eleven with the
exchanges at every word (`Ties`). Wherever a reading uses an exchange at a word, it passes
`Base6.exch_of carry pullF pullB meet nest e…` at that word.

No axiom is declared, and `Prelude.lean` defines no constant. Every theorem read over the lines takes as its hypotheses
the lines it uses, or rules derived from them (`Base6`, `RGRules`), and none depends on an axiom; the definitions are
the readings of `SixRead` alone. Every file is `module`, then `prelude`, and imports files of this
folder alone, besides the kernel's modules written over a variable sort (below).

## What is read over it

`Prelude.lean` and `Nine.lean` declare nothing: they write the signature and the lines, as section variables. Over
them stand the lines that one prelude writes and the other derives, the rules that the lines give at the outer places
and in front of every word, the three exchanges that three others give, the theorems of `ternary/` read over the
eleven lines (`SixRead`, `def N := @Tristar3.N Word tri ...`, which passes each rule of the cube law the theorem names
as its derivation from the lines), and closed chains: the closings, the sixth powers, the cube clauses at the cubes
and at the fifth powers, the trefoil relation, and congruences at pairs of words equal in Q6. Further chains stand
over the prelude in `../restated/` (`../restated/README.md`). Each file says at its head what it holds.

The lines of `SixRead` and of each file of chains are the eleven, as `eleven.py` writes them from `Nine.lean`, word for
word.

## The kernel over a variable sort

`SixRead` reads the theorems of `ternary/`, which are stated over a variable sort of words and a variable act.
`gen_kernel.py` copies the fourteen modules of `ternary/` other than `Prelude3`, each byte for byte but for its import
of `Prelude3`, which declares nothing. The check writes these copies into its work folder and builds them there, apart
from `ternary/`, whose modules have the same names. No copy is a file of this folder. In the Lake project `SixRead`
imports the modules of `ternary/` themselves: the library `Lines` of `../lakefile.toml` holds the modules of this
folder that the theorems of `../restated/` read, and no module is in two libraries.

```bash
python3 -I gen_kernel.py OUT                 # the copies over a variable sort, which the check builds
```

## The check

`check.sh` of this folder, run by `../check.sh` before `native/`, which imports its copies
(`bash prelude/check.sh WORK` from the Lean folder, on a work folder where `../check.sh` has built the command of the
audits):

1. the copies over a variable sort, built with the work folder alone on Lean's path, each `#print axioms` line saying
   that the theorem depends on no axiom;
2. the scan of the copies: their theorems with their binders;
3. the `.lean` files of the folder exactly the sixteen of its list;
4. the form of every file: `module`, then `prelude`; its imports files of this folder or copies; no `axiom`, `opaque`,
   `unsafe`, `extern`, `implemented_by`, `partial`, inductive type, structure, class, instance, `Eq`, `And`, `Or`,
   `Exists`, `False`, `True`, `Nat`, `Classical`, recursor, `match`, tactic, `sorry`, `private`, `protected`, a
   declared name with a component that begins with `_`, a name quoted in `«»`, connective or equation outside its
   comments; a definition only in `SixRead`, each the reading of the theorem of `ternary/` of its name;
5. the lines: `Prelude.lean` declares nothing and writes the twelve lines, `Nine.lean` nothing and the nine, their
   exchanges the closed ties at their pivots; `Exchanges.lean` proves the meet from `sym` and `trans`, and the three
   other exchanges, each theorem binding the nine lines word for word and concluding its tie; each theorem of
   `Parts.lean` binds letter-free lines of one prelude, word for word, and states a line of the other (`refl_of` and
   `glue_of` reflexivity and the outer associativity); the eleven lines (the nine with the meet in place of `sym` and
   `trans`, and those three exchanges) are the section variables of `SixRead` and of each file of chains, word for
   word;
6. every file built in the order of its imports, each `#print axioms` line saying that the theorem depends on no axiom;
7. the audit (`../axioms/AuditPrelude.lean`): every constant of the copies, of the prelude and of the files read over it
   depends on no axiom, and no theorem names a recursor; the modules audited are the copies and the files of the folder;
8. the number of readings and of the theorems of each file.
