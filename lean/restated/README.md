# The chains over the prelude

The prelude writes twelve lines (`../prelude/Prelude.lean`): the six letter-free lines `pushM`, `pullM`, `sym`, `nest`,
`tsen`, `trans`, and the six exchanges. The readings and the chains of `prelude/`, `lemmas/`, `results/`
and `native/` are written over eleven lines: five that name no letter, `carry`, `pullF`, `pullB`, `nest` and the meet
`K a c → K b c → K a b`, and the six exchanges; those of `../prelude/Exchanges.lean` and some of `../prelude/Parts.lean`
over the nine lines of `../prelude/Nine.lean`, an equivalent form, which writes `sym` and `trans` and not the meet. The
carry is the line `pushM` by another name, and `nest`, `sym` and `trans` are lines of the prelude. The three others, the
two pulls `pullF` and `pullB` and the meet, are no lines of it but theorems over its six (`PreludeLines.pullF_of`,
`pullB_of` of `../prelude/Parts.lean`, `meet_of` of `../prelude/Exchanges.lean`). So a chain of theirs that binds one of
these is a chain over the eleven lines, or the nine, and a rule over the prelude; the whitelist reads it as a rule and
marks it `eleven`. A chain that binds none of them, over the carry and the nest alone, is one over the prelude as it
stands.

This folder states such chains over the prelude and proves them from it. For a module `M` with such chains, the file
`Restated` followed by the name of `M` holds, for each, a theorem of the same short name in the namespace
`Tristar3.Restated`:

- its statement is that of the chain, word for word;
- its binders are the chain's in their order, but the letter-free lines: at the place of the first stand, in the
  prelude's order, the lines of the prelude that the chain binds and those that derive the pulls and the meet it binds
  (for the pull in front all but `tsen`, for the pull behind all but `nest`, for the meet `sym` and `trans`);
- its proof is one term, or a chain of single steps written out (below).

Every chain over the eleven lines that the other folders hold has its theorem here. The laws that the whitelist
applies to a premise (`../whitelist/kernel.toml`) bind the pulls or the meet too: each stands here the same way, its
tie premises kept (`LAWS` of `same_restated.py`), so that the whitelist applies it over the prelude; those with a tie
premise are rules here.

The other theorems of this folder state chains that no other folder holds. Among them are the readings of the cube law
at the letters, at their cubes and at their fifth powers (`RestatedSixSpine`, `RestatedFrameCubes`,
`RestatedFrameFifths`). Six files hold such chains alone, and no folder has a module of their name:
`RestatedCubeTurns`, `RestatedENativeSix2`, `RestatedHelices`, `RestatedLapSplits`, `RestatedLayout` and
`RestatedLoops`.

## The proofs

A theorem of `../ternary/` holds wherever the rules of the cube law that it binds hold, and the prelude derives these
rules at three places: at the letters, at their cubes and at their fifth powers. The rules that name no letter are
`PreludeLines.refl_of`, `pullF_of`, `pullB_of`, `pushF_of`, `pushB_of` of `../prelude/Parts.lean` with the lines; the
clauses are `Core.every4` at the letters, `Frame.cubes` at the cubes and `Frame.fifths` at the fifth powers; and three
exchanges give the others (`Frame.pair_*`, `Frame.mixed_*`).

So a theorem here is proved in one of three ways:

- it applies the chain it restates, with the pulls and the meet replaced by their derivations from the prelude, or a
  theorem of `../ternary/`, `../lemmas/` or `../prelude/` at one of the three places and an order of the letters;
- it applies a tie of `TieRoots.lean`, put at its place in the two words by the lemmas of `TiePlaces.lean`;
- it is a chain of single steps, written out: a step applies an exchange or a lap (`Frame.lap6`) to a row of letters
  inside a word.

`TieRoots.lean` proves its ties, the roots, from the exchanges each needs and the general lemmas of
`../lemmas/Frame.lean`. `TiePlaces.lean` holds lemmas at word variables that name no letter: from the tie of two
strings, the tie of two words that hold them, with their common ends and their brackets. A theorem with a tie among
its premises is one lemma of the general rules.

## The check

`bash restated/check.sh WORK`, from the Lean folder, on the modules that the checks of `prelude/`, `native/`, `lemmas/`
and `results/` built in `WORK`; `../check.sh` runs it after them and before the whitelist.

1. The files are those of the library `Restated`, and no other.
2. The form of every file: `module`, then `prelude`; the roots and the places import `Frame` alone, the others modules
   of `../prelude/` (with the kernel's modules of `../ternary/`), `../lemmas/` and `../results/`, the roots and the
   places, and no other file of this folder; no `axiom`, definition, inductive type, recursor, `match`, tactic,
   `sorry`, `private`, `protected`, a declared name with a component that begins with `_`, a name quoted in `«»`,
   connective or equation outside the comments. The library `Restated` of `../lakefile.toml` lists them all.
3. Lean builds every file and prints nothing.
4. The statements, on Lean's own terms (`same_restated.py`, on scans by `../axioms/ScanRows.lean`). The theorems are
   those of the pin `statements.sha256`, no more and no fewer: each in its module, under its name, with its binders in
   their order and its statement. And every chain of the other folders that binds a pull or the meet is compared with
   its theorem here.
5. The audit: every constant depends on no axiom, and no theorem names a recursor.

After the whitelist, `../check.sh` runs `restated.py` on its report, which does not read the pin: every declaration
the whitelist marks `eleven` has its theorem here as a chain, every theorem here is a chain but the laws with a tie
premise and the places, and the two pulls and the meet are read over the prelude, as rules, since the premise of each
is a tie.
