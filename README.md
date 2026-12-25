# Sources of "A self-similar ternary kernel: the laws of three letters under one ternary product"

[![Checks](https://github.com/agoru/kernel/actions/workflows/checks.yml/badge.svg)](https://github.com/agoru/kernel/actions/workflows/checks.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25063756.svg)](https://doi.org/10.5281/zenodo.25063756)

This repository holds the LaTeX source and the formal sources of the article

> Agostino Russo, *A self-similar ternary kernel: the laws of three letters under one ternary product*,
> preprint, 2026, [doi:10.5281/zenodo.25063756](https://doi.org/10.5281/zenodo.25063756).

It contains the article in LaTeX, its formalization in Lean 4, in which no proof depends on an axiom, and the exact
computations that the article cites, in Python, with one program in C for the closure through seventeen letters.

The article studies a positive universal Horn theory of one ternary operation on closed terms: compatibility with the
operation, the Euclidean rule, ternary associativity, left and right cancellation, and a table of twisted commutations. Over an
involutory quandle `X`, with an involution `τ_a` for each element `a`, and at an odd number `k`, the table is that of the
monoid `M_k(X) = ⟨X | b a^k = a^k τ_a(b), a^(2k) = b^(2k)⟩⁺`, and one invariant decides what the rules derive. The *prelude* is
the case of three constants `x`, `y`, `z` and `k = 3`, with `τ_a` the exchange of the two constants other than `a`: eleven
rules, six of them the clauses `b aaa ~ aaa τ_a(b)`. They derive a congruence exactly when the two terms are equal in the
monoid `Q6 = ⟨x, y, z | b a³ = a³ τ_a(b), x⁶ = y⁶ = z⁶⟩⁺`. The theory is self-similar: its rules hold again at the cubes and
at the fifth powers of the constants. The dual braid monoid of three strands embeds in `Q6` by `x ↦ xxz`, `y ↦ yyx`,
`z ↦ zzy`.

## Layout

| path | content |
|---|---|
| `latex/` | the article: `kernel.tex`, its macros, its bibliography and its sections |
| `lean/` | the Lake project of the formalization (Lean 4.35.0, no library); `lean/README.md` describes its folders, and `lean/DECLARATIONS.md` lists what each file proves |
| `tests/` | the exact computations: each script recomputes its claims from the defining relations and ends by printing `ALL True`; `tests/README.md` lists each claim with its bound |
| `Makefile` | the commands below, each as a target of `make` |
| `.github/workflows/` | `checks.yml`, which runs the checks below on every push and every proposed change, and `palomar-preflight.yml`, which runs the Palomar pipeline on demand |

## Building the article

`make` runs `latexmk -pdf kernel.tex` in `latex/` and writes `latex/kernel.pdf`. It needs a TeX distribution with
`latexmk`, BibTeX and TikZ.

## Checking

The commands run from the repository root. `make all` builds the article, checks the Lean and runs the computations.

| what | command | target of `make` |
|---|---|---|
| build every Lean file and confirm that no theorem depends on an axiom | `bash lean/check.sh [WORK]` | `make lean` |
| build the Lake project | `cd lean && lake build` | `make build` |
| check the Palomar entry in Lean's kernel | `cd lean && lake comparator --config palomar/comparator.json` | `make palomar` |
| run every exact computation in Python | `python3 tests/run.py` | `make tests` |
| run one computation | `python3 -I tests/NAME.py` | |
| run the closure through seventeen letters, by hand | `cc -O2 -o closure tests/closure.c`, then `./closure`, `./closure sweep`, `./closure mirror`, `./closure frames`, `./closure eleven`, `./closure six` | `make closure` builds it |

The Lean needs Lean 4.35.0 (`lean/lean-toolchain`; elan installs it on first use) and no library; `lean/check.sh` and
the computations in Python need Python 3.13 and its standard library alone; `tests/closure.c` needs a C compiler, and
is run by hand, not by `tests/run.py` or `checks.yml`. `lean/check.sh` ends with `ALL GOOD` when it passes; its lines
`whitelist braid/ (kernel): FAIL n` and the like count the declarations that `lean/whitelist/ledger.tsv` lists, and are no
failure of the check. `lake comparator` runs the build it checks inside `bubblewrap`.

## The Palomar entry

The entry for [Palomar](https://palomar-registry.org) is `lean/palomar/`. `Challenge.lean` imports nothing but Lean's
core library, writes out its definitions, and states the selected theorems, the main claims of the article that are
formalized, with `sorry`:

- Metatheorem 4.2: over any involutory quandle and at any odd exponent `k`, one invariant, a homomorphism into a free product
  of cyclic groups of order `k` extended by the group of the quandle, decides with the length what the rules derive
  (`quandle_invariant`); which power maps keep the relations, with exactly one dual pair
  exactly at `k = 3`, and what they identify in `Q6` (`power_level` to `power_three`);
- Metatheorem 4.3: the eleven rules derive exactly the equalities of `Q6` between terms (`word_problem`), no two letters
  are congruent (`letters_apart`), `Q6` is cancellative (`q6_cancel`), and the number of its elements of each length
  (`q6_number`);
- Metatheorem 4.5: with finitely many premises the rules derive exactly the equalities of a quotient of the group of `Q6`
  (`premises`, `models`);
- Metatheorem 5.17: the dual braid monoid of three strands embeds in `Q6` (`merge_embeds`);
- Metatheorems 4.4 and 5.10: the group of `Q6` modulo the sixth power is the amalgam of `S₃` and `ℤ/6` over `ℤ/2`
  (`amalgam_factors`, `amalgam`), and its endomorphisms are, up to conjugation, the identity, the cube, the fifth power and
  maps constant on the letters (`endomorphisms`, `endomorphisms_apart`);
- Metatheorem 6.7: a group in which the six relations and an equation of two strings of one length whose images in `S₃`
  differ hold with the letters distinct is not residually solvable (`not_residually_solvable`, `residually_solvable_iff`);
- Metatheorem 6.3: which premises of two terms of three letters make the letters congruent (`collapse_two`,
  `collapse_three`, `collapse_count`, `exceptions`);
- Metatheorem 6.11: a premise read backwards is not derived, at any odd length from five on (`reversal_fails`);
- Metatheorem 7.4: the Coxeter relations of the trees `D4` and `A4`, with the letters apart (`coxeter_D4`, `coxeter_A4`);
- what the rules derive holds at any three elements of any type at which the rules hold (`derives_at`), and there, from the
  rules alone: Rules 2.5, 3.5 and 3.6 (`congruence`, `three_clauses`, `every_word`); Theorem 5.8 and a part of Metatheorem
  4.2, the rules at the cubes, the fifth powers and each odd power of the letters up to the 21st (`power_levels`); a part of
  Metatheorem 4.4, the products of the cubes (`cubes_S3`); Theorem 5.20, the relations of the dual braid monoid
  (`merge_relations`); and a part of Metatheorem 6.3, the 240 premises that make the letters congruent (`collapse_words`);
- Metatheorem 2.6: the clauses of a rotation of the letters give no other clause (`rotation_alone`), and two clauses give no
  third one that is not of the same rotation (`two_clauses`).

Three main claims are proved or computed in the article alone: that the Bass–Serre tree of the amalgam is the geometry of the
theory, that 13,830 of the 14,283 premises of length five make two letters congruent, and that `A1` to `A4` and `D4` are the
only trees whose Coxeter relations hold, on reflections laid out along the tree, with the letters apart.
`lean/formalization.yaml` names the items of each metatheorem that are proved, what else of the article the library
proves, and what it does not.

`Solution.lean` translates each statement to the library's and proves it by a theorem of the library, and writes out the
derivations of `collapse_words`. `lake comparator` checks in Lean's kernel that the solution
proves the statements of the challenge with no axiom outside `propext`, `Quot.sound` and `Classical.choice`; the proofs
use none of them. The workflow `checks.yml` runs the same check in the external kernels NanoDa and con-ron as well.
`lean/formalization.yaml` holds the entry's metadata.

## How to cite

Russo, A. (2026). *A self-similar ternary kernel: the laws of three letters under one ternary product*.
Zenodo. https://doi.org/10.5281/zenodo.25063756

The DOI resolves to the latest version of the article. `CITATION.cff` gives the same in the Citation File Format.

## Licence

The code (`lean/`, `tests/`, the `Makefile` and the workflows) is under the Apache License 2.0 (`LICENSE`). The article
(`latex/`) and the documentation (the Markdown files) are under the Creative Commons Attribution 4.0 International
License (`LICENSE-docs.txt`). The copyright notice is in `NOTICE`.

## Use of AI tools

The sources were written with AI agents (Claude Code, with Anthropic's Claude models) under the direction of the
article's author. The article's statement on the use of AI tools describes how.
