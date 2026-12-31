# The Lean formalization

Lean 4.35.0, with no library. No theorem depends on an axiom: not `propext`, `Quot.sound` or `Classical.choice`.

## The form of the statements

Every file takes the sort of words, `Word`, and the act, `tri`, as variables: no type is declared, so no recursor
exists, and every theorem holds at every sort of words and every act. The article writes the letters `x`, `y`, `z`;
the files of `prelude/`, `lemmas/` and `results/` take them as the variables `T`, `F`, `B`, those of `ternary/` and
`native/` as the frame `(x, y, z)` of the law's block.

A theorem of `ternary/`, `native/` and `prelude/` is stated at a frame of three words `(x, y, z)` and at a relation `R`
on words that is a variable. The rules it uses are hypotheses over `R`, named by `include ... in`. So each theorem
says: at every frame, every relation that satisfies the rules it names relates its two words. Its proof is a term built
from those rules alone, with no tactic. No folder names a recursor or uses `False`, `Eq` or a connective; `ternary/`
defines nothing, `native/` defines only the readings of its files `Lines*` (each theorem of `native/` that is read, with
the rules of the cube law it takes derived from the prelude's lines), and `prelude/` defines only the readings of
`SixRead` (each theorem of `ternary/` with the rules of the prelude passed to it) and the closings of `Closing`, as
propositions.

Two names of the files differ from the article's. A frame in the files is any three words in the places of the
letters, which the article calls a substitution; its own frame is narrower, the powers `x^n`, `y^n`, `z^n` at one odd
`n` (Definition 5.6). The files named with `Shell` and the shells of `tests/cube.py` state tie premises, the gluing of
the tetrahedral layout or a closing. They are not the shells of the article's Section 9, which are finite connected
subgraphs of a quotient graph with a loop.

The formalization holds derivations alone. It has no inductive type of words, no recursor and no free model, and the
metatheorems of the article, which are proved with models or computed, are not part of it. Part of them is compiled
apart, in `../meta/`, with induction and Lean's core library; no file here reads it.

## The folders

- `prelude/`: the twelve lines of the prelude, as section variables over a variable sort of words (its six exchanges
  each one closed tie at its pivot, the exchange at every word a theorem of the tie, `Restated.Base6.exch_of`); the
  nine lines of `Nine.lean`, an equivalent form, and the theorems that derive each of the two from the other
  (`Parts.lean`, `Exchanges.lean`); and what is derived from them (`prelude/README.md`);
- `restated/`: chains stated over the twelve lines of the prelude and proved from them (`restated/README.md`);
- `lemmas/`: the spine of the article over the prelude's core (`Core.lean`, `Frame.lean`, `Rules.lean`); the general
  lemmas over the prelude's rules that name no letter, and every theorem of the kernel as their corollary
  (`lemmas/README.md`);
- `results/`: the derivations of the article's other results, each over the rules it names (`results/README.md`);
- `ternary/`: the cube law, the frame, the relation `R` and the twenty-one rules as hypotheses, and its theorems: the
  clauses behind and the sixth powers, the braid relations at the cubes, the cube tower, the merge, the law at the
  frames of the cubes and of the fifth powers, the turns, and congruences of length six to twelve;
- `native/`: further results in the same form: steps in place of an induction, laws carried to another frame, readings
  stated with Horn rules, separations in collapse form; and their readings over the prelude's lines (`Lines*`)
  (`native/README.md`);
- `axioms/`: the audits that `check.sh` runs on Lean's environment, and the scans that `prelude/check.sh` and
  `native/check.sh` read;
- `whitelist/`: the whitelist, run by `check.sh` on every module it builds: a declaration passes only if its type, its
  proof and every constant they rest on are written with the sort of words, the act, the letters, the tie, formulas as
  hypotheses (for a chain, the twelve rules alone), `∀` over words and `→`. Every declaration passes
  (`whitelist/README.md`).

Each Lean file says at its head what it states, but for the files `native/Axioms*.lean`, which state nothing and only
print the axioms of the declarations they name.

## Statements and proofs

Lean and the whitelist read every file. Each folder's check pins what its files state: the theorems and definitions of
`ternary/`, `prelude/`, `native/`, `lemmas/` and `results/` are those of `statements.tsv` (`statements.py`), and those
of `restated/` those of `restated/statements.sha256`, each under its name, with its binders and its statement. A proof
may change, if Lean and the whitelist pass it; a statement changes only with its pin.

## Checking

From this folder, with `lean` 4.35.0 on the path or in `~/.lean/lean-4.35.0-linux/bin`:

| what | command |
|---|---|
| everything below; the last line is `ALL GOOD` | `bash check.sh [WORK]` |
| the whitelist alone, on the modules `check.sh` built in `WORK` | `python3 -I whitelist/whitelist.py whitelist/kernel.toml WORK WORK/whitelist --ledger whitelist/ledger.tsv --targets whitelist/targets.tsv --collapse whitelist/collapse.tsv` |

`check.sh` reads the files of each folder against its list, and the form of every file (its header, its imports, no
`axiom`, `opaque`, `unsafe`, `extern` or `implemented_by`, no inductive type); in `ternary/` also no definition, type,
recursor, connective, equation or tactic, the law of `Prelude3` byte for byte in every file, and every rule of the law
and every theorem read as a Horn clause of `R` (word variables, premises that are ties, a tie; a word a letter, a word
variable, or `tri` of three words). It builds every file in the order of its imports, and requires each
`#print axioms` line to say that the theorem depends on no axiom. Then the audits read Lean's environment:
`axioms/Audit.lean` finds no axiom and no theorem naming a recursor in `ternary/`, and the checks of `native/`,
`prelude/`, `lemmas/` and `results/` (`native/check.sh`, `prelude/check.sh`, `lemmas/check.sh`, `results/check.sh`) do
the same for their folders. The check of `restated/` (`restated/check.sh`) does so too, and requires its theorems to
be those listed in `restated/statements.sha256`, name by name, binder by binder and statement by statement. Then the
whitelist (`whitelist/`) reads every module built, on Lean's elaborated terms: every constant gets a verdict (`CHAIN`,
`RULE`, `TARGET`, `FORMULA`, `WORD` or `FAIL`), and none may be `FAIL`. Last, `statements.py` compares the statements
of `ternary/`, `prelude/`, `native/`, `lemmas/` and `results/` with `statements.tsv`.
