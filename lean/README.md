# The Lean formalization

Lean 4.35.0, with no library. No theorem depends on an axiom: not `propext`, `Quot.sound` or `Classical.choice`.

## The form of the statements

A term is a value of `Word`, an inductive type with four constructors: the three letters `A`, `B`, `C` and the ternary
operation `tri`. The article writes the letters `x`, `y`, `z`; the files of `ternary/` spell them `A`, `C`, `B`, and
the files of `prelude/` take the sort of words, the operation and the letters `T`, `F`, `B` as variables. The files
of `native/` take the sort of words and the operation as variables too, with the letters `x`, `y`, `z` of the law's
block, and import the copies of `ternary/`'s modules that `prelude/check.sh` writes over those variables.

A theorem of `ternary/`, `native/` and `prelude/` is stated at a frame of three terms `(x, y, z)` and at a relation `R`
on terms that is a variable. The rules it uses are hypotheses over `R`, named by `include ... in`. So each theorem
says: at every frame, every relation that satisfies the rules it names relates its two terms. Its proof is a term built
from those rules alone, with no tactic. These folders name no recursor of `Word` and use no `False`, `Eq` or
connective; `ternary/` defines nothing, `native/` defines only the readings of its files `Lines*` (each theorem of
`native/` that is read, with the rules of the cube law it takes derived from the prelude's lines), and `prelude/` defines only the
readings of `SixRead` (each theorem of `ternary/` with the rules of the prelude passed to it) and the closings of
`Closing`, as propositions. `braid/` states
its relations as definitions over every relation that satisfies their rules, `def T u v := ∀ R, ... → R u v`.

Two names of the files differ from the article's. A frame of the files, three terms in the places of the letters, is
the article's substitution; the article does not use the word.
The files named with `Shell` (`NativeShellLaw`, `NativeShellFold`, `NativeShellWalk`, their readings `LinesShell*`,
`ShellBonds`) and the shells of `tests/cube.py` state tie premises, the gluing of the tetrahedral layout or a closing;
the article defines no shell.

`bridge/` reads the free models with Lean's core library and the recursor of `Word`. It defines `Least`
(`bridge/Least3`), the least relation that satisfies the rules of the cube law, and proves there the statements that
need it: separations, counts of classes, cancellations, and the identification of the classes with the elements of a
monoid. It defines `Least11` (`bridge/Least11`), the least relation that satisfies the eleven rules of the prelude, and
proves that it relates the same words, so that the eleven rules derive exactly the equalities of that monoid
(`q6_free11`).

`bridge/` also proves the article's main metatheorems, each at the items that `formalization.yaml` names: the number of
elements of `Q6` of each length (`q6_number`, Metatheorem 4.3); the embedding of the dual braid monoid of three strands
in `Q6` (`merge_embeds`, 5.17); what the eleven rules derive from finitely many premises, read in the group of `Q6`
(`group_reading`, 4.5); that group modulo the sixth power, as the amalgam of `S₃` and `ℤ/6` over `ℤ/2` (`amalgam`, 4.4),
and its endomorphisms (`endo_class`, 5.10); over any involutory quandle and at any odd exponent `k`, the invariant that
decides the ties (`Qn.psi_iff`, 4.2) and the power maps, which have one dual pair exactly at `k = 3` where some
involution moves a letter (`Qn.one_pair`, 4.2); the residually solvable models of a premise (`solvable_iff`, 6.7); the
premises of two words of three letters that tie the letters (`three_iff`, 6.3); which clauses the others give
(`cyclic_alone`, `clause_alone`, 2.6); that no rule reads a premise backwards (`mirror_fails`, 6.11); and the Coxeter
relations of the trees `D4` and `A4`, with the commuting of the nodes that are not joined as premises (`d4_apart`,
`a4_apart`, 7.4).

## The folders

| folder | content |
|---|---|
| `prelude/` | the eleven lines of the prelude, as section variables over a variable sort of words (its six exchanges each one closed tie at its pivot, the exchange at every word a theorem of the tie, `Base6.exch_of`), and what is derived from them; `prelude/README.md` lists its files |
| `lemmas/` | the general lemmas over the prelude's rules that name no letter, and every theorem of the kernel as their corollary; `lemmas/README.md` lists its files |
| `results/` | the derivations of the article's other results, each over the rules it names; `results/README.md` lists its files and those its generators write |
| `ternary/` | the cube law (`Prelude3`: the frame, the relation `R` and the twenty-one rules as hypotheses) and its theorems: the clauses behind and the sixth powers (`Q6`), the hub ties (`Q6Rows`, `Q6Hub`), the braid relations at the cubes (`Q6Braid`), the cube tower (`Q6Tower`), the merge (`Q6Merge`, `Q6Quot`), the law at the frames of the cubes and of the fifth powers (`Q6Colour`, `Q6Cubes`, `Q6Levels5`, `Q6Frame5`, `Q6Scale`), the turns (`Q6Turns`) and the congruences of length nine (`Q6Meet9`) |
| `native/` | further results in the same form: steps in place of an induction, laws carried to another frame, readings stated with Horn rules, separations in collapse form; and their readings over the prelude's lines (`Lines*`); `native/README.md` lists its files |
| `braid/` | the ternary law whose classes are the elements of odd length of the dual braid monoid `M = ⟨x, y, z | yx = xz = zy⟩⁺`, and its families: the braid relations, the turn of the centre, the central full twist, the normal form, the cubes and the closing of twelve loads |
| `steps/` | the one-step lemmas on the words of `braid/` that the bridge uses |
| `bridge/` | the free models: `M` and `Q6` as strings of generators up to the moves of their presentations, their normal forms, cancellation and counts of classes, `Least` and `Least11`; the embedding of `M` in `Q6`, the group of `Q6` and what the prelude derives from premises, its quotient by the sixth power, the same rules over any involutory quandle, the premises of three letters, and permutations of points as models |
| `meta/` | the metatheorems: statements about the eleven lines proved with models of them (no chain concludes a tie, no collapse rule takes it to two letters); read with Lean's core library, as semantic, on a tree of the whitelist of its own, so no module of derivations can import them; `meta/README.md` lists its files |
| `axioms/` | the audits that `check.sh` runs on Lean's environment, and the scans that `prelude/check.sh` and `native/check.sh` read |
| `whitelist/` | the whitelist, run by `check.sh` on every module it builds: a declaration passes only if its type, its proof and every constant they rest on are written with the sort of words, the act, the letters, the tie, formulas as hypotheses (for a chain, the eleven rules alone), `∀` over words and `→`; the bridge, the apartness (`Apart`, `AptChains`) and the metatheorems (`meta/`) are read as semantic; the declarations of the other folders that fall outside this fragment are listed with their causes in `whitelist/ledger.tsv` (`whitelist/README.md`) |
| `palomar/` | the entry for the Palomar registry, the main claims of the article that are formalized, in its letters `x`, `y`, `z`: `Challenge.lean`, which states them over its own definitions, `Solution.lean`, which translates each statement to the library's and proves it by a theorem of the library, with the derivations of `collapse_words` written out, and `comparator.json`; `formalization.yaml` describes it |

`DECLARATIONS.md` lists, file by file, what each proves.

## Generated files

Most files are written by programs from chains of rule applications, and each check compares the files with what
their program writes.

- `ternary/` is written by `emit.py` from the sources of `modules/` (one per module, read and written by `tpp.py`) and
  from its own fixed text, the prelude `Prelude3`. `modules/kernel.tpp` names the law and the order of the modules.
  `emit.py` has no form for a definition, a recursor, a tactic, `False` or a hypothesis other than the law's rules, so
  the files it writes cannot hold one. It also writes, for the build alone, the same modules at three other laws: the
  twin side `a bbb ~ ccc a`, and at each side the square law, whose rules are the cube clauses in front and behind and
  the sixth powers, in place of the cancellations.
- `native/` is written by the programs `native/gen*.py` and those of `native/port/`; its readings over the lines by
  `native/gen_read.py`, from the scan of its built theorems (`axioms/ScanForms.lean`, `axioms/ScanNative.lean`).
- `prelude/` is written in part by `prelude/gen_six.py` and `prelude/gen_chains.py`; `prelude/gen_kernel.py` writes the
  modules of `ternary/` again over a variable sort of words, for the build alone.
- `lemmas/` and `results/` are written in part by the programs of their `src/` folders; the largest derivations of
  `results/` are written by its generators into the work folder of `check.sh` and built there, not kept.
- `braid/` and `steps/` are fixed: `frozen.sha256` holds the hash of each of their files.

## Checking

From this folder, with `lean` 4.35.0 on the path or in `~/.lean/lean-4.35.0-linux/bin`:

| what | command |
|---|---|
| everything below; the last line is `ALL GOOD` | `bash check.sh [WORK]` |
| the whitelist alone, on the modules `check.sh` built in `WORK` | `python3 -I whitelist/whitelist.py whitelist/kernel.toml WORK WORK/whitelist --ledger whitelist/ledger.tsv --targets whitelist/targets.tsv --collapse whitelist/collapse.tsv` |
| compare `ternary/` with what `emit.py` writes | `python3 -I emit.py --check` |
| build the Lake project: `ternary/`, `braid/`, `steps/`, `bridge/`, and the files of `prelude/`, `lemmas/` and `results/` that the Palomar entry reads | `lake build` |
| check the Palomar entry | `lake comparator --config palomar/comparator.json` |

`check.sh` compares the files of `ternary/` with what `emit.py` writes, those of `native/` with what their programs
write, and those of `braid/` and `steps/` with the hashes of `frozen.sha256`; it builds every file and every
law in the order of its imports, and requires each `#print axioms` line to say that the theorem depends on no axiom. It
reads the form of every file outside the bridge (its header, its imports, no `axiom`, `opaque`, `unsafe`, `extern` or
`implemented_by`, no inductive type but the word). Then the audits read Lean's environment: `axioms/Audit.lean` finds no
axiom and no theorem naming a recursor in `ternary/`, `braid/` and `steps/`; `axioms/AuditBridge.lean` finds
no axiom in the bridge, and no constant declared there whose type binds a proposition, a predicate or a relation; and
the checks of `native/`, `prelude/`, `lemmas/` and `results/` (`native/check.sh`, `prelude/check.sh`,
`lemmas/check.sh`, `results/check.sh`) do the same for their folders. Last, the whitelist (`whitelist/`) reads every
module built, on Lean's elaborated terms: every constant gets a verdict (`CHAIN`, `RULE`, `FORMULA`, `WORD`, `FAIL`, or
`SEMANTIC` for the bridge and the apartness), and every `FAIL` must be listed in `whitelist/ledger.tsv`.
