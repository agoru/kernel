# The whitelist

A check on Lean's elaborated terms, not on the text: for every constant of the modules it reads, it walks the type,
the value (a theorem's proof, a definition's body) and every constant they name, through every constant those name in
turn, and gives each constant a verdict. A declaration passes only if everything it rests on, at every depth, is
written in one small fragment. `check.sh` runs it last, on every module it has built.

| file | what |
|---|---|
| `Whitelist.lean` | the command `#whitelist M1 M2 ...`, a Lean metaprogram (imports Lean; the modules it reads need not) |
| `whitelist.py` | the driver: builds the command, writes one file per tree that imports it and the modules, runs Lean, reads the verdicts, checks the ledger |
| `kernel.toml` | the kernel's manifest: the trees `check.sh` builds in its work folder, which modules are gated and which semantic |
| `ledger.tsv` | the declarations of the gated modules that fall outside the fragment, each with its causes |
| `targets.tsv` | the targets: statements in collapse form, each with the declaration that proves it |
| `collapse.tsv` | the collapse rules of the gated modules that may prove a target: each, its module and its statement; it must be what the whitelist finds |
| `Cases.lean`, `cases.tsv` | the whitelist's own cases: statements written by hand, each with the verdict and the marks it must get; read on every run |

## What a gated declaration may mention

- Among its leading binders (in the type and in the value), at most one each of: a sort of words `Word : Type`, an act
  `tri : Word -> Word -> Word -> Word`, a tie `K : Word -> Word -> Prop`; any number of words (the letters `F`, `B`, `T`
  and every word variable); any number of hypotheses, each a formula.
- A formula is `K s t` for two words, a gated named formula applied, `forall x : Word, phi`, or `phi -> psi`. A word is a
  variable, `tri` applied to three words, or a gated named word applied to words. A named word or formula has no
  hypothesis among its parameters.
- Inside, a term may only apply a variable or a gated constant, abstract a word or a hypothesis (`fun`), state a
  formula, or bind a word or a hypothesis by `let`. A `fun` over a word must have a proof as its body: a `fun` of words
  whose body is a word, a formula or a function (an act read backwards `fun a b c => tri c b a`, a lemma's tie read at
  `fun a b => K a (tri b b b)`) is a function of words, a context, and fails with the category `church` (no Church
  encoding, no induction). A variable written eta-expanded (`fun {u} => tri u`, which
  Lean writes where a binder's annotation differs) is the variable; any other abstraction that eta-reduces to no
  abstraction is read as what it reduces to, its body under its binders, so a function of words inside it, or in the type
of a binder the reduction removes, fails as written plainly. So a mirror or a
  reading at another act is written at the act, each of its words written out. A `fun` over a hypothesis whose body is
  a word (`(fun (_ : K u u) => tri u u u) h`) writes a word as a function of a proof: it beta-reduces to a word, which
  by proof irrelevance cannot depend on the proof, but no word is written so, and it fails with the category `other`.
  Both are read in the premises as in the conclusion and the proof.
- In a type, a `let` of a word written from the variables, the letters, `tri` and gated named words is notation: it is
  read unfolded, the word in its place, before the type is read (so the marks and the printed statement see the words,
  not the names). Any other `let` in a type fails. Lean keeps a statement's `let` as a `have`, so the two read alike.
  A word a `let` names is one term at each of its places and is read once, so the reading follows the written size,
  not the unfolded one: twenty nested `let`s, each word the act at three copies of the one before (`letDeep` in the
  cases), unfold to a word of 3^21 letters and are read in the time of the others.
- A constant counts as gated when its own verdict is not `FAIL`, so a gated declaration rests on earlier gated
  declarations and on nothing else.

Hence none of these can occur, at any depth: an inductive type, a constructor, a recursor or any eliminator, a quotient,
an axiom, an opaque, unsafe or partial constant, a universe variable, `Type 1`, a quantifier over `Prop` or over a type,
a predicate or a relation bound inside a formula or a term (the form of a Church encoding), a word as a
function of the act (a Church word), a function of words passed as an argument (a context), a second act or a second relation among the leading binders, a literal, a
projection. So no `Nat`, `List`, `Empty`, `False`, `Not`, `Or`, `And`, `Exists`, `Eq` or `Classical`. A sort of words
that is a constant (the inductive `Word` of `ternary/`) is read as the sort and named, so a statement over it fails by
that constant alone.

## Verdicts and categories

| verdict | meaning |
|---|---|
| `CHAIN` | passes, every leading hypothesis is one of the eleven lines of `prelude/Prelude.lean` (the exchanges at at most three letters), and it ends in a tie: a tie derived from the lines at word variables, an internal theorem. A conclusion that is a gated named formula is read unfolded, so a premise it hides is a leading hypothesis |
| `TARGET` | a `RULE` that proves a target (below) |
| `RULE` | passes, and keeps a premise beyond the lines (a derived rule or a lemma; a premise written in the conclusion, `P -> Q`, counts) |
| `FORMULA`, `WORD` | a named formula, a named word |
| `FAIL` | with its categories and reasons: its own, and the failing constants it names |
| `SEMANTIC` | a constant of a module the manifest lists as semantic, whatever the command says |

Marks on a statement that passes, each read on its leading binders after a named formula is unfolded:

| mark | meaning |
|---|---|
| `collapse` | its conclusion ties two distinct letters of its exchanges: a denial written in collapse form, which passes |
| `nested` | a premise beyond the lines is no tie (a quantified formula `forall w, ...`, or an implication), and no law derives it (below) |
| `derived-premise` | a premise beyond the lines is no tie, and one law derives it (below) |
| `letter-premise` | a premise beyond the lines ties two distinct letters of its exchanges |

The whitelist prints, per folder, the number of constants of each verdict and of each mark, then the number of `CHAIN`
and `TARGET` verdicts together (`results`) and the number of derived rules, `RULE` without `nested` (`derived rules`). A
rule marked `nested` passes and may be used by what follows, and is in neither number. A rule marked `collapse` is a
derived rule unless it proves a target.

A premise that is no tie is derived, and the rule is not `nested`, when one law gives it in one application: a line at
the signature, or a law of the manifest (`laws`: gated constants, each a `CHAIN` or a `RULE` whose premises beyond the
lines are ties; for the kernel reflexivity, symmetry, transitivity, the nest moved to the third place, the glue, the
carry at the first and the third place and at the three at once, the exchange at every word). The law's conclusion is
the premise's conclusion, and each premise of the law is a line, an exchange at three letters of the statement (not at the
premise's own variables), one of the premise's own hypotheses read either way (symmetry), or a tie of a word with
itself (reflexivity). So the structural laws of the tie and the lines at other places or instances are no nesting,
while a premise of new content (a twin's exchanges, a power of a letter that is a neutral, the closing at every word) is.
The letters of the exchanges the laws take count with those of the statement's exchanges, at most three.

Categories of a failure: `church` (a quantifier over `Prop`, over a type, or over a relation or predicate inside a
formula or a term; a word as a function of the act), `induction` (an inductive type, a constructor, an eliminator,
Lean's data such as `Nat` or `List`), `choice` (`Classical`, `Exists.choose`, `Nonempty`, `Inhabited`), `emptiness`
(`False`, `Empty`, `PEmpty`, `absurd`), `negation` (`Not`, `Ne`), `other` (a second relation or act, `Or`, `Exists`,
`Eq`, an axiom, a universe, a literal, a projection, a type that is no formula).

## Targets

`targets.tsv`, three tab-separated fields: `folder/module`, the name of the declaration that is to prove it, and its
statement as the whitelist prints it: the premises beyond the lines, each a tie, separated by commas, then `⊢` and the
conclusion, a tie of two distinct letters (`K u v ⊢ K T F`; `⊢ K T F` with no premise beyond the lines). A target is
proved, and its declaration gets the verdict `TARGET`, when all of these hold:

- the declaration is a constant of a gated module with the verdict `RULE`, marked `collapse`;
- every premise beyond the lines is a tie: it is not marked `nested`;
- no premise ties two letters: it is not marked `letter-premise`;
- its printed statement is the target's, character for character.

A target whose declaration is not there is open; one whose declaration is there and fails a condition fails the run.
The two conditions on the premises are syntactic: they do not exclude a premise that gives a tie of two letters in one
step. The premise `K (tri F u v) (tri B u v)` ties no two letters, and gives `K F B` by one pull (`pullB`).
`targets.tsv` lists no target.

`collapse.tsv` (`--collapse`, written by `--write-collapse`) holds one line per rule of a gated module marked `collapse`
and neither `nested` nor `letter-premise` (folder/module, declaration, statement), and no other line: every statement of
the gated modules that may prove a target.

## The cases

`Cases.lean` (it imports nothing) writes statements over a signature of its own, and `cases.tsv` the verdict and the
marks each must get, with the laws it reads them by: chains, rules, derived and nested premises, an exchange at a premise's
own variables, named conclusions (one a tie, one hiding a premise), collapse rules with a letter premise and with the
cube cancellation as a premise, `let`s of words in a statement (one before the end, some in a premise, twenty nested) and five `let`s that fail
(of a proposition, of a proof inside a word, of an abstraction applied, and of an abstraction over a hypothesis applied,
a word that is no written word, among the leading binders and inside a premise, each failed by that `let` alone), a
proposition bound inside a proof, an abstraction applied in a premise, and words written as functions of a proof (in a
conclusion, a premise and a proof, and a named word and a named formula over a hypothesis), which fail. `whitelist.py`
builds the file beside the command on every run and fails on any verdict or mark that is not the one written, so a
change of the command that reads one of them otherwise is caught before any module is read; the run stops there, and
reads no module with that command. It compares the verdict and the marks, not the reasons of a failure, so a case that
fails for two reasons pins neither: the abstraction applied fails also as a function of words, and each of the two
`let`s of an abstraction over a hypothesis fails by its `let` alone (both are unused, so that read unfolded they leave
no word for another rule to fail).

## Semantic results

A non-derivability result (a countermodel, a separation "apart in a model", a count of classes) is read in a model,
with the model's means: an inductive type, its recursor, `False`. It cannot pass, so it is marked by place: its module
is listed under `semantic` in the manifest, its file says "**A bridge**" in its first doc block (checked by `check.sh`
for `bridge/`; a file of `meta/` says "**A metatheorem**"), and every constant there gets the verdict `SEMANTIC`, external to the kernel. A gated declaration that
names a semantic constant that fails is a failure of its own (`names the semantic constant ...`). Here the semantic
modules are those of `bridge/` and `meta/`, and `Apart` and `AptChains` of `results/`; the finite countermodels of `results/src/places/` are exact computations in Python, not in Lean.

## The ledger

`ledger.tsv`, three tab-separated fields: `folder/module`, a declaration or `*`, and a cause. A failure of a gated
module passes when each of its causes is listed for its name or for `*` of its module. Its causes are its own reasons,
the causes of each failing constant it names from a module the tree does not read, and each semantic constant it names;
a failing constant of a gated module it names is checked on its own row. A module every constant of which fails is
listed once, by `*`, with `count: N`, its number of failures; any other failure is listed by its name with `fails`.
Every line must be met by a failure. `--write-ledger LEDGER` writes the ledger of the failures found; beside
`--ledger LEDGER` (the same file), a line it would write that is not in the given ledger (but a count) fails, and so does
a count larger than the given one.

## Running it

`bash check.sh [WORK]` runs it last; alone, after `check.sh` has built the modules in `WORK`:

```bash
python3 -I whitelist/whitelist.py whitelist/kernel.toml WORK WORK/whitelist --ledger whitelist/ledger.tsv \
  --targets whitelist/targets.tsv --collapse whitelist/collapse.tsv
```

`WORK/whitelist/report.tsv` holds one row per constant:
tree, folder, module, name, verdict, categories, marks, reasons, and the statement of a collapse rule that may prove a
target (`-` for every other).

With `--keys`, each tree's run of Lean writes the key of its inputs beside its output (Lean's version and prefix, the
file it runs, and every file under the folders of its LEAN_PATH but those check.sh writes beside its runs); with
`--reuse EARLIER`, the work folder of an earlier run made with keys, a tree whose key is unchanged takes that run's
output and Lean is not run for it. The reading of the rows, the targets, the record and the ledger runs every time.
`check.sh` passes both when it keys and reuses its own steps, so a run after a change of the ledger, the targets or
the record runs no Lean, and one after a change of a module reads again only the trees that read that module.

With a store (`KERNEL_LEAN_STORE`, and `KERNEL_LEAN_WORK` the folder the modules were built in, as `check.sh` sets
them; `../leanmemo.py`), the command and the cases are built through the store, and each tree's rows are kept there
module by module: a module's rows under the key of this driver, the command's build, the laws with their modules'
keys, the module's build (whose key covers every module it reads, at every depth) and the modules read here among
those it reads. A tree whose rows are there whole (the same driver, command, path, laws, and modules with the same
keys) runs no Lean; otherwise Lean reads the tree once for the order of its modules and the laws' modules
(`#whitelist ... only`, with no module), and once more for the rows of the modules not in the store
(`#whitelist ... only M ...`), and the rows are put together in the order the command without `only` prints them. A
change of one module so reads again the rows of that module and of those that read it.

## On another build

It reads built modules, so it also runs on a build of other Lean modules made with Lean 4.35.0 (`$K` below is the
folder that holds `lean/`):

```bash
# build the modules with Lean 4.35.0 (`lean -o BUILD/M.olean M.lean` per module, in dependency order), then:
python3 -I "$K/lean/whitelist/whitelist.py" MANIFEST BUILD WORK [--ledger LEDGER] [--targets TARGETS]
```

The manifest is TOML: one `[[tree]]` per environment of Lean, with `name`, `path` (the folders of its LEAN_PATH),
`gated` and `semantic` (globs of `.olean` files) and `exclude` (globs of files the others match that are no module to
read, a command that imports Lean), every path relative to BUILD; and an optional `[cover]`, with `source` (the source
folder, relative to the manifest) and `unbuilt` (its folders that hold Lean files and are not built as modules to read),
so that no folder and no built module escapes. Every glob must match a file. Modules may be plain files or modules of
Lean's module system: the driver's file is no module, so it reads the proofs of both. The trees are flat (a module's
name is its file's stem). The output ends with `WHITELIST ALL GOOD` (exit 0) or `WHITELIST FAILED` (exit 1); without
`--ledger`, every failure of a gated module fails the run. Names do not matter: it reads binders by their types and
matches the eleven lines by their shape at the signature bound, so a statement over other lines is a `RULE`.
