# The whitelist

A check on Lean's elaborated terms, not on the text: for every constant of the modules it reads, it walks the type,
the value (a theorem's proof, a definition's body) and every constant they name, through every constant those name in
turn, and gives each constant a verdict. A declaration passes only if everything it rests on, at every depth, is
written in one small fragment. `check.sh` runs it last, on every module it has built.

| file | what |
|---|---|
| `Whitelist.lean` | the command `#whitelist M1 M2 ...`, a Lean metaprogram (imports Lean; the modules it reads need not) |
| `whitelist.py` | the driver: builds the command, writes one file per tree that imports it and the modules, runs Lean, reads the verdicts, checks the ledger |
| `kernel.toml` | the kernel's manifest: the trees `check.sh` builds in its work folder, which modules are gated and which semantic, and the folders external to the kernel |
| `ledger.tsv` | the declarations of the gated modules that may fall outside the fragment, each with its causes; there is none, so the file has no entry |
| `targets.tsv` | the targets: statements in collapse form, each with the declaration that proves it |
| `collapse.tsv` | the collapse rules of the gated modules that may prove a target: each, its module and its statement; it must be what the whitelist finds |
| `Cases.lean`, `CasesNext.lean`, `cases.tsv` | the whitelist's own cases: statements written by hand, each with the verdict and the marks it must get; read on every run |
| `CasesClaims.lean` | the cases of the three claims: one file with one case of each, which each claim must find; read on every run |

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
  abstraction is read as what it reduces to, its body under its binders, so a function of words inside it, or in the
  type of a binder the reduction removes, fails as written plainly. So a mirror or a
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
that is a constant (an inductive `Word`, for example) is read as the sort and named, so a statement over it fails by
that constant alone.

## Verdicts and categories

| verdict | meaning |
|---|---|
| `CHAIN` | passes, every leading hypothesis is one of the twelve lines of `prelude/Prelude.lean` (the exchanges at at most three letters; the prelude writes the six, so every one of them is a line at any three word variables, whatever their names), and it ends in a tie: a tie derived from the lines at word variables, an internal theorem. A conclusion that is a gated named formula is read unfolded, so a premise it hides is a leading hypothesis |
| `TARGET` | a `RULE` that proves a target (below) |
| `RULE` | passes, and keeps a premise beyond the lines (a derived rule or a lemma; a premise written in the conclusion, `P -> Q`, counts), or binds one of the three letter-free lines of the eleven-line form, `pullF` and `pullB` of the eleven and the nine and the meet of the eleven, which are no lines of the prelude (`carry` is its line `pushM`) |
| `FORMULA`, `WORD` | a named formula, a named word |
| `FAIL` | with its categories and reasons: its own, and the failing constants it names |
| `SEMANTIC` | a constant of a module the manifest lists as semantic, whatever the command says; the kernel's manifest lists none |

Marks on a statement that passes, each read on its leading binders after a named formula is unfolded:

| mark | meaning |
|---|---|
| `collapse` | its conclusion ties two distinct letters of its exchanges: a denial written in collapse form, which passes |
| `nested` | a premise beyond the lines is no tie (a quantified formula `forall w, ...`, or an implication), and no law derives it (below) |
| `derived-premise` | a premise beyond the lines is no tie, and one law derives it (below) |
| `letter-premise` | a premise beyond the lines ties two distinct letters of its exchanges |
| `fourth-letter` | a collapse rule whose exchanges are at more than three letters: an exchange at a fourth word, a premise beyond the lines |
| `letter-context` | a collapse rule at three letters, neither `nested` nor `letter-premise`, one of whose premises beyond the lines ties two distinct letters put in a context that the pulls take off, given its other premises (below) |
| `eleven` | a statement whose premises are lines, the three letter-free lines of the eleven-line form (`pullF`, `pullB` and the meet) and exchanges at three letters, concluding a tie, that binds one of the three: a chain over the eleven lines (or the nine of `prelude/Nine.lean`), a rule over the prelude, which `restated/` restates as a chain. The three are laws (`PreludeLines.pullF_of`, `pullB_of`, `meet_of`) that take no exchange: none is a premise beyond the lines, and a printed statement leaves them out |
| `letter-names` | a collapse rule at three letters not bound as `F`, `B` and `T`: its printed statement reads its letters as words, and leaves out its exchanges at them |

The whitelist prints, per folder, the number of constants of each verdict and of each mark, then the number of `CHAIN`
and `TARGET` verdicts together (`results`) and the number of derived rules, `RULE` without `nested` (`derived rules`). A
rule marked `nested` passes and may be used by what follows, and is in neither number. A rule marked `collapse` is a
derived rule unless it proves a target.

A premise that is no tie is derived, and the rule is not `nested`, when one law gives it in one application: a line at
the signature, or a law of the manifest (`laws`: gated constants, each a `CHAIN` or a `RULE` whose premises beyond the
lines are ties; for the kernel the three letter-free lines of the eleven-line form, the outer associativity, reflexivity, symmetry, transitivity, the nest moved to the third place, the glue, the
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

## The fence

A module read as gated imports modules read as gated, in its tree or in another, and Lean's own library, and nothing
else. Lean prints the imports of every module it reads (`IMPORT`), and `whitelist.py` (`fence`) follows them at every
depth, on the path of the tree that reads the module, and fails on every other import: of a module that some tree reads
as semantic, or of one that is gated in no tree. A module is named by its folder and its name, since two folders may hold
one of the same name, and one tree may read the first where another reads the second. Since a constant can be named only
where its module is imported, no chain and no derived rule uses a declaration of a semantic module, whether that
declaration would pass or not. The manifest may name folders external to the kernel (`[fence]`, `external`: here
none), and no tree may read a module of one as gated. The other way is open: a semantic module may import a gated one.

Lean reads a module from the first folder on its path that holds one of that name, and the command's own folder comes
first. So the run stops when a module the manifest names would be read from another folder (`misplaced`): when a folder
before its own on the path holds one of its name, or when it has the name of one of the whitelist's files.

## Targets

`targets.tsv`, three tab-separated fields: `folder/module`, the name of the declaration that proves it, and its
statement as the whitelist prints it: the premises beyond the lines, each a tie, separated by commas, then `⊢` and the
conclusion, a tie of two distinct letters (`K u v ⊢ K T F`; `⊢ K T F` with no premise beyond the lines). A target is
proved, and its declaration gets the verdict `TARGET`, when all of these hold:

- the declaration is a constant of a gated module with the verdict `RULE`, marked `collapse`;
- every premise beyond the lines is a tie: it is not marked `nested`;
- no premise ties two letters: it is not marked `letter-premise`;
- its exchanges are at three letters: it is not marked `fourth-letter`. The printed statement leaves out the
  hypotheses that are exchanges at its three letters, each a line of the prelude there, and shows an exchange at a
  fourth word as a premise beyond the lines, which may give the conclusion alone (`hiddenLetter` in the cases:
  two exchanges at a fourth word `X` with one right side give `K B T` by the meet and the pull behind);
- no premise ties two letters in a context: it is not marked `letter-context`;
- its three letters are bound as `F`, `B` and `T`: it is not marked `letter-names`. A target's statement reads the
  exchanges it leaves out as the prelude's at `F`, `B` and `T`; the printed statement of a rule whose letters are bound
  under other names reads its letters as words (`renamedLetters` in the cases: `W`, `B`, `T`);
- its printed statement is the target's, character for character.

A premise ties two letters in a context when, given the other premises beyond the lines, its two words are one word
with two distinct letters of the exchanges at one place, in a context that the pulls take off: the context with one
hole that the letters fill. It is read in the closure of the other premises at the words of the statement (`inContext`
in `Whitelist.lean`). The words are those of the premises and the conclusion, every part of them and the letters, each
a word `x`; at each, the six exchanges at the three letters read at `x`, `[p q [q q x]] ~ [q q [q r x]]` (the exchange
at every word), and the same read behind, `[[x q q] q p] ~ [[x r q] q q]`, and at each word of the shape of the nest or
of its mirror image `tsen` the two, either way, are added, and the classes are closed under the congruence of the tie,
the carry at each place and the meet. So a statement and its mirror, every word read backwards, are read alike. The two words of the premise are then read class by
class (`Cl.oneHole`): their classes hold two distinct letters, or they hold two words of the act whose places are of
one class at two of the three, and at the other are again read so. The pull from between (`pullM`, a line) takes off the
first and the third place, the pull behind (`pullB_of`) the last two, the pull in front (`pullF_of`) the first two. The
conclusion is not in the
closure, and every tie of the closure follows from the other premises by the lines, so a context found there is one.

Such a premise gives a tie of two letters by the lines, the pulls last, and two letters tied give the third, so the
rule is a rule with a letter premise read through a context; and the conclusion, with the other premises, gives the
premise back by the lines.
The premise `K (tri F u v) (tri B u v)`, which gives `K F B` by `pullB_of`, ties two letters in a context, and so does
`K (tri F F F) (tri F T F)`, which gives `K F T` by `pullM` (`middlePair` in the cases). So does
`K (tri B F (tri F F F)) (tri F F (tri F B F))`, whose right word is `[T F [F F F]]` by the exchange
`[T F [F F F]] ~ [F F [F B F]]`, so that it ties `B` and `T` at the front of one word (`restated` in the cases), and a
premise that does so only given another premise (`restatedTwo`). So do their mirrors: the premise
`K (tri (tri F F F) F B) (tri (tri F B F) F F)`, by the exchange read behind (`restatedMirror`), one given a word tied
to a letter (`wordMirror`), and two read once a bracket is moved to the third place, or back from it (`nestToThird`,
`nestFromThird`). Not marked are a premise whose words, read class by class, have distinct letters at two or more
places, such as the cube cancellation `K (tri T T T) (tri F F F)` and the commutation
`K (tri T F F) (tri F T F)`: no line takes their context off, and they give a tie of two letters only by a cancellation
that the rule states, of letters against letters. A premise that ties two words of different lengths is no context unless
the other premises tie words of different lengths: the lines keep the length. The closure reads the exchanges and the
nests at the words of the statement alone, in the orientation of the lines, and the pulls only at the end. Not read, so
that the condition on the premises remains partly syntactic: a context that only a longer derivation finds, through
other words; and one found only through a pull inside (`pullInside` in the cases: the pulls give `F ~ u` and `T ~ u`,
and the rule is not marked).

A target whose declaration is not there is open; one whose declaration is there and fails a condition fails the run.
`targets.tsv` lists the targets.

`collapse.tsv` (`--collapse`, written by `--write-collapse`) holds one line per rule of a gated module marked `collapse`
and neither `nested` nor `letter-premise` (folder/module, declaration, statement), and no other line: every statement of
the gated modules printed in collapse form, those that may prove a target among them (the rules marked `fourth-letter`,
`letter-context` or `letter-names` are there too, and prove no target).

## The cases

`Cases.lean` (it imports nothing) and `CasesNext.lean` (it imports `Cases.lean`, for one chain that names a chain there)
write statements over a signature of their own, and `cases.tsv` the verdict and the
marks each must get, with the laws it reads them by: chains, rules, derived and nested premises, an exchange at a premise's
own variables, named conclusions (one a tie, one hiding a premise), collapse rules with a letter premise and with a
front pair tied as a premise, with two exchanges at a fourth word, with a premise that ties two letters in a context
(through one exchange, alone and given another premise, and taken off by one pull; the mirrors, through the exchange
read behind and through the nest at the third place), with two premises that meet only
through pulls inside, which is no context read, and the same at letters not named `F`, `B`, `T`, `let`s of words in a statement (one before the end, some in a premise, twenty nested) and five `let`s that fail
(of a proposition, of a proof inside a word, of an abstraction applied, and of an abstraction over a hypothesis applied,
a word that is no written word, among the leading binders and inside a premise, each failed by that `let` alone), a
proposition bound inside a proof, an abstraction applied in a premise, and words written as functions of a proof (in a
conclusion, a premise and a proof, and a named word and a named formula over a hypothesis), which fail. The fence
is tried on the two files: it must let the second import the first when both are gated, and refuse it when the first is
not; on four modules of three folders, two of one name, where a gated module reaches a semantic one at the second step
alone; and on a copy of `CasesNext` in a folder of its own, which Lean would not read. `whitelist.py` builds the files beside the command on every run and fails on any verdict or mark that is not the one written, so a
command that reads one of them otherwise is caught before any module is read; the run stops there, and
reads no module with that command. It compares the verdict and the marks, not the reasons of a failure, so a case that
fails for two reasons pins neither: the abstraction applied fails also as a function of words, and each of the two
`let`s of an abstraction over a hypothesis fails by its `let` alone (both are unused, so that read unfolded they leave
no word for another rule to fail).

## The three claims

The article's appendix on the formalization makes three claims of the Lean it ships, and `whitelist.py` (`claims`)
reads each on the compiled modules of every tree, gated and semantic alike, whatever the ledger says; a claim that does
not hold fails the run:

1. No theorem takes a tie as a premise and concludes anything else about the words: every constant is a `CHAIN`, a
   `RULE`, a `TARGET`, a named word or a named formula, so every declaration that proves something ends in a tie. Its
   premises are lines and ties, but for a `RULE` marked `nested`, a premise of which is a formula of ties (a quantified
   clause or an implication), itself ending in a tie. A declaration that proves something is a theorem, or a definition
   whose value is a proof (the readings of `prelude/SixRead.lean`, `lemmas/FrameCubes.lean`, `lemmas/FrameFifths.lean`
   and `native/Lines*.lean`), read by the whitelist as a theorem is.
2. No theorem uses a recursor, and nothing is an inductive type: no constant is, or names at any depth, an inductive
   type, a constructor or a recursor (the category `induction`).
3. No module uses Lean's library, not even its core: each imports, by the header Lean compiled for it (`IMPORT`), only
   modules that the trees read. A module that is not `prelude` imports `Init`.

Before any tree, the three are read on `CasesClaims.lean`, a file that is not `prelude`, declares an inductive type of
words with a theorem by its recursor, and has a theorem that takes a tie and concludes a proposition: each claim must
find its case there, and (2) must not find the case of (1). The command and the audits of `axioms/`, the audits
`native/Axioms*.lean` and the scan's command are Lean programs that import Lean (`native/check.sh` runs those of
`native/` and writes no module of them); they read the formalization and are not part of it.

## The ledger

Every constant of a gated module must pass. A failure passes only when each of its causes stands in `ledger.tsv`, by the
declaration's name, and an entry that no failure meets fails the run. The file is empty, so every constant passes.

## Running it

`bash check.sh [WORK]` runs it last; alone, after `check.sh` has built the modules in `WORK`:

```bash
python3 -I whitelist/whitelist.py whitelist/kernel.toml WORK WORK/whitelist --ledger whitelist/ledger.tsv \
  --targets whitelist/targets.tsv --collapse whitelist/collapse.tsv
```

`WORK/whitelist/report.tsv` holds one row per constant:
tree, folder, module, name, verdict, categories, marks, reasons, and the statement of a collapse rule that may prove a
target (`-` for every other).

The options `--keys` and `--reuse`, and the store of `../leanmemo.py`, let a second run take the rows of the modules that
have not changed from an earlier one. The reading of the rows, the targets, the record and the ledger runs every time.

## On another build

It reads built modules, so it also runs on a build of other Lean modules made with Lean 4.35.0 (`$K` below is the
folder that holds `lean/`):

```bash
# build the modules with Lean 4.35.0 (`lean -o BUILD/M.olean M.lean` per module, in dependency order), then:
python3 -I "$K/lean/whitelist/whitelist.py" MANIFEST BUILD WORK [--ledger LEDGER] [--targets TARGETS]
```

The manifest is TOML: one `[[tree]]` per environment of Lean, with `name`, `path` (the folders of its LEAN_PATH),
`gated` and `semantic` (globs of `.olean` files) and `exclude` (globs of files the others match that are no module to
read, a command that imports Lean), every path relative to BUILD; an optional `[cover]`, with `source` (the source
folder, relative to the manifest) and `unbuilt` (its folders that hold Lean files and are not built as modules to read),
so that no folder and no built module escapes; and an optional `[fence]`, with `external` (the folders of which no
module may be gated). Every glob must match a file. Modules may be plain files or modules of
Lean's module system: the driver's file is no module, so it reads the proofs of both. The trees are flat (a module's
name is its file's stem). The output ends with `WHITELIST ALL GOOD` (exit 0) or `WHITELIST FAILED` (exit 1); without
`--ledger`, every failure of a gated module fails the run. Names do not matter for the verdict: it reads binders by
their types, matches the six letter-free lines (and the three of the eleven-line form) by their shape at the signature bound, and
reads exchanges at any three word variables: the prelude writes the six, so every relabelling of the letters takes its
exchanges to its exchanges (the cases `sixThree` to `sixPair`). Names matter only for the printed statement of a collapse rule, which
reads the letters `F`, `B`, `T` (`letter-names`).
