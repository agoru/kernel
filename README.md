# Sources of "A self-similar ternary kernel: the laws of three letters under one ternary product"

[![Checks](https://github.com/agoru/kernel/actions/workflows/checks.yml/badge.svg)](https://github.com/agoru/kernel/actions/workflows/checks.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25063756.svg)](https://doi.org/10.5281/zenodo.25063756)

This repository holds the LaTeX source and the formal sources of the article

> Agostino Russo, *A self-similar ternary kernel: the laws of three letters under one ternary product*,
> preprint, 2026, [doi:10.5281/zenodo.25063756](https://doi.org/10.5281/zenodo.25063756).

It contains the article in LaTeX, its formalization in Lean 4, in which no proof depends on an axiom or uses induction,
part of its metatheorems in Lean 4, in a folder of their own, and the exact computations that go with the article, in
Python, with one program in C for the closure through nineteen letters.

The article studies a positive universal Horn theory of one ternary operation on closed terms: compatibility and
cancellation in the middle place, symmetry, transitivity, ternary associativity, and a table of twisted commutations. Over an
involutory quandle `X`, with an involution `τ_a` for each element `a`, and at an odd number `k`, the table is that of the
monoid `M_k(X) = ⟨X | b a^k = a^k τ_a(b), a^(2k) = b^(2k)⟩⁺`, and one invariant decides what the rules derive. The *prelude* is
the case of three constants `x`, `y`, `z` and `k = 3`, with `τ_a` the exchange of the two constants other than `a`: twelve
laws, six of them the clauses `b aaa ~ aaa τ_a(b)`. They derive a congruence exactly when the two terms are equal in the
monoid `Q6 = ⟨x, y, z | b a³ = a³ τ_a(b), x⁶ = y⁶ = z⁶⟩⁺`. The theory is self-similar in one sense: its laws hold again at
every written odd power of the constants. A power map rescales the length of a word and never the tree of the group of
`Q6`. A written congruence added to the laws gives a quotient of that group, and the article gives a table of such
quotients. The dual braid monoid of three strands embeds in `Q6` by `x ↦ xxz`, `y ↦ yyx`, `z ↦ zzy`.

## Layout

| path | content |
|---|---|
| `latex/` | the article: `kernel.tex`, its macros, its bibliography and its sections |
| `lean/` | the Lake project of the formalization (Lean 4.35.0, no library); `lean/README.md` describes its folders, and each file says at its head what it states |
| `meta/` | part of the article's metatheorems in Lean, a Lake project of its own; its files use induction and Lean's core library, and `lean/` does not read them; `meta/README.md` says what is there |
| `tests/` | the exact computations: each script recomputes its claims from the defining relations and ends by printing `ALL True`, and says at its head what it computes, to what bound and how |
| `Makefile` | the commands below, each as a target of `make` |
| `.github/workflows/` | `checks.yml`, which runs the checks below on every push and every proposed change |

## Building the article

`make` runs `latexmk -pdf kernel.tex` in `latex/` and writes `latex/kernel.pdf`. It needs a TeX distribution with
`latexmk`, BibTeX and TikZ.

## Checking

The commands run from the repository root. `make all` builds the article, checks the Lean of both
folders and runs the computations.

| what | command | target of `make` |
|---|---|---|
| build every Lean file and confirm that no theorem depends on an axiom | `bash lean/check.sh [WORK]` | `make lean` |
| build the Lake project | `cd lean && lake build` | `make build` |
| build the metatheorems' Lean and confirm that no constant depends on an axiom | `python3 -I meta/check.py [WORK]` | `make meta` |
| run every exact computation in Python | `python3 tests/run.py` | `make tests` |
| run one computation | `python3 -I tests/NAME.py` | |
| run the closure through nineteen letters, by hand | `cc -O2 -o closure tests/closure.c`, then `./closure sweep`, `./closure mirror`, `./closure frames`, `./closure wider`, `./closure eleven`, `./closure six` | `make closure` builds it |

The Lean needs Lean 4.35.0 (`lean/lean-toolchain`; elan installs it on first use) and no library; `lean/check.sh`,
`meta/check.py` and the computations in Python need Python 3.13 and its standard library alone; `tests/closure.c` needs a C compiler, and
is run by hand, not by `tests/run.py` or `checks.yml`. `lean/check.sh` and `meta/check.py` end with
`ALL GOOD` when they pass.

## The Palomar entries

[Palomar](https://palomar-registry.org) is a registry of formalizations, and the files here are laid out as it reads
them. An entry has a `Challenge.lean`, which states the selected theorems with `sorry`, a `Solution.lean`, which proves
each of them, a `comparator.json`, which names them, and a `formalization.yaml`, its metadata. There are five entries,
three of the derivations and two of the metatheorems, since Palomar allows a `Challenge.lean` at most 1,000 lines.

| entry | metadata | what its theorems state |
|---|---|---|
| `lean/palomar/` | `lean/formalization.yaml` | the parts of the prelude, the general rules, the turn rules, the clauses in front of every word and behind it, at the cubes and at the fifth powers, the merge, and the odd powers up to the ninth |
| `lean/palomar/Second/` | `lean/palomar/Second/formalization.yaml` | the turns at the letters, the odd powers from the eleventh to the 21st, the cubes against the turn, and the cube clause at two depths |
| `lean/palomar/Third/` | `lean/palomar/Third/formalization.yaml` | the short strings at two letters, the folds at a letter congruent to its cube, and the far clauses |
| `meta/palomar/` | `meta/formalization.yaml` | what the laws derive exactly, over the three letters, over an involutory quandle and with premises; the amalgam and its endomorphisms; the power maps; the embedding of the dual braid monoid; what one premise gives; the Coxeter relations of `D4` and `A4`; and, at any three words, the congruence, the presentations by nine laws, the clauses and the sixth powers at every word, the laws at every odd power, the products of the cubes and the merge |
| `meta/palomar/Second/` | `meta/palomar/Second/formalization.yaml` | what a closing, the nine pairs of length five or a congruence of the layers does not give; the crossing map; no cancellation from identities, and each power of one letter alone; the cube law read through 27 states |

The theorems of `lean/` are derivations and use no induction; the proofs of `meta/` use it. No proof depends on an
axiom. Each `Challenge.lean` names the statements of the article that its theorems formalize, and `fidelity` in the
metadata says where a theorem states less than the article. The entries do not hold every theorem of the two folders,
and the metatheorems that the article proves without Lean, those of Part III among them, are in no entry.

`lake build Palomar`, run in `lean/` and in `meta/`, builds the entries of that folder. In the same folder,
`lake comparator --config palomar/comparator.json`, and the same with `palomar/Second/` and, in `lean/`,
`palomar/Third/`, checks that a solution proves the statements of its challenge; it runs the build inside `bubblewrap`.
Both commands are run by hand: `lean/check.sh` and `meta/check.py` read the entries as text and do not build them, and
`checks.yml` does not build them either.

## How to cite

Russo, A. (2026). *A self-similar ternary kernel: the laws of three letters under one ternary product*.
Zenodo. https://doi.org/10.5281/zenodo.25063756

The DOI resolves to the latest version of the article. This repository is archived at Zenodo under a DOI of its own,
[10.5281/zenodo.25635441](https://doi.org/10.5281/zenodo.25635441), which resolves to the latest version of the code;
add it where you use the code itself. `CITATION.cff` gives both in the Citation File Format, the article as the
preferred citation.

## Licence

The code (`lean/`, `meta/`, `tests/`, the `Makefile` and the workflows) is under the Apache License 2.0 (`LICENSE`). The article
(`latex/`) and the documentation (the Markdown files) are under the Creative Commons Attribution 4.0 International
License (`LICENSE-docs.txt`). The copyright notice is in `NOTICE`.

## Use of AI tools

The sources were written with AI agents (Claude Code, with Anthropic's Claude models) under the direction of the
article's author. The article's statement on the use of AI tools describes how.
