# tests: the exact checks of the kernel

The computations the article cites, and further computations in models of the rules. Each check recomputes its claims
from the relations alone, and none reads another check's output. The checks are Python, read by no Lean file, but for
one program in C, `closure.c`, which reaches words of nineteen letters. Each script says at its head what it computes, to
what bound and with which data, and prints one line for each claim. A claim is established in one of five ways:

- exact: computed whole, in a free model or a finite model, to the bound given;
- model: read in one named model (the screw model, the integer matrices, a coset table, the six-point model);
- arithmetic: a computation on the numbers named;
- argument: an argument by hand that a computation illustrates;
- known: a published result, not computed here (the source is named under Sources).

A separation ("two classes", "not tied") is a fact about the model it is read in, never a step of the kernel.

Every script needs Python 3.13 and its standard library, nothing else; `closure.c` needs a C compiler.

## How to run

From the folder above this one:

| what | command |
|---|---|
| every check | `python3 tests/run.py` |
| some checks | `python3 tests/run.py cube.py closing.py` |
| every check but `frames3.py` and `collapse.py` (run.py's `SLOW`) | `python3 tests/run.py --fast` |
| one check by hand | `python3 -I tests/<check>.py` |
| `exchange.py` to longer strings (run by hand) | `python3 -I tests/exchange.py --full` |
| `apart.py` with the count at length seven (run by hand) | `python3 -I tests/apart.py --full` |
| `closure.c` (run by hand) | `cc -O2 -o closure tests/closure.c`, then `./closure sweep`, `./closure mirror`, `./closure frames`, `./closure wider`, `./closure eleven`, `./closure six`; `./closure 17 xyxyz zyzyx` runs it from one premise |

`run.py` runs each check as `python3 -I <check>` from this folder. A check passes only when it exits with 0 and its
last line is exactly `ALL True`. Every `.py` file here must be a check, a library or a tool; a `.py` file that is
none of these fails the run. `closure.c` prints its lines the same way, its last line `ALL True` or `ALL False`.

## Conventions

- M is the monoid of x, y, z with the ties yx ~ xz ~ zy.
- A layout is a quotient graph of the tree of G0, T/Gamma in the article, or a place of a diagram on hosts of the tree,
  which the article calls a realization; the head of each script says which.
- d = yx is the centre.
- The lap is d d d.
- The count of a row is its number of letters. Every tie here keeps the count. So the classes of a set of ties at count
  k are the components of single substitutions among the 3^k rows of k letters. A union-find over all of them computes
  them exactly, with no cancellation and no normal form unless a line says so.
- A word of the act is a letter or a triplet [u c w]. The positive tie is [[a b c] d e] ~ [a b [c d e]] and
  the centre rule [c [d e f] g] ~ [c f [e d g]].
- A frame is the three powers x^n, y^n, z^n of the letters at one odd n, as in the article (Definition 5.6): the letters,
  their cubes, their fifth powers. Three words in the places of the letters are a substitution, and a level when the six
  clauses hold at them.
- The bond of two reflections is the order of their product modulo L, which the article calls their label.
- The centre tie at an order (a, b, c) of the letters adds the front [b c w] ~ [a a w] ~ [c b w] and the back
  [w a b] ~ [w c c] ~ [w b a]. The order is (x, y, z) unless a line names another.
- A word is read in M through its string: u, then c read backwards, then w. The letters at even places are exchanged
  (x and z).
- B3 = <s, t | sts = tst> is the group of fractions of M, with x = s, y = t, z = s^-1 t s.
- The eleven rules are the eleven laws of the article (Definition 2.4): left and right cancellation and the Euclidean
  rule, which the prelude derives, with compatibility, associativity and the six cube clauses. The article shows that
  they derive the same congruences as the twelve laws of the prelude and hold in the same models, so what a check finds
  over the eleven holds for the prelude.
- **Group orders.** An order computed by coset enumeration (`cosets.py`) has two parts. The enumeration's upper
  bound is the standard property of HLT with coincidence handling. The certificate's lower bound comes from a checked
  table: complete, each entry's inverse the entry back, every relator returning at every row, the subgroup's
  generators fixing the first row, and every row reached from the first. The certificate alone gives only the lower
  bound.
- **Witnesses.** Where a line states that a model, a layout or a word exists, the check takes the first it meets in a
  stated order (the first letter of y, z, x in the layouts of `reflections.py`, the first conjugator in `closure.c`
  frames); any other would do as well.
- **Classes of pairs.** Where a check decides one pair or one substitution per class under symmetries that carry the rules
  (the relabellings of the letters, reading backwards, the exchange of the two words), it decides the least of the
  class and counts the class whole.
- **The identity.** In the group of Q6 modulo L, in its quotients and in the permutation models, which all hold
  x^6 = y^6 = z^6 = 1, the identity is written as the empty word (`''` or `()` in the code): it is the value of
  L = x^6, and a relator w ~ '' reads w ~ L.

## Sources

The known results the checks name:

- Deligne, Les immeubles des groupes de tresses generalises, Invent. Math. 17 (1972) 273-302,
  https://doi.org/10.1007/BF01406236, and Saito, Growth functions for Artin monoids, Proc. Japan Acad. Ser. A 85
  (2009) 84-88, https://doi.org/10.3792/pjaa.85.84: the growth series of `classes.py` K8.
- Kassel and Turaev, Braid groups, Graduate Texts in Mathematics 247 (2008),
  https://doi.org/10.1007/978-0-387-68548-9: the kernel of B3 -> SL2(Z), which makes the matrices of `classes.py` K9
  faithful at one length.
- Artin, Theorie der Zöpfe, Abh. Math. Sem. Univ. Hamburg 4 (1925) 47-72, https://doi.org/10.1007/BF02950718, with
  Kassel and Turaev above, Chapter 1: Artin's representation of the braid group by automorphisms of a free group is
  faithful, in `sheets.py`; Birman, Ko and Lee, A new approach to the word and conjugacy problems in the braid groups,
  Adv. Math. 139 (1998) 322-353, https://doi.org/10.1006/aima.1998.1761: the dual braid monoid embeds in the braid
  group, in `sheets.py`.
- Heffter (1891) and Edmonds (1960), as in Mohar and Thomassen, Graphs on surfaces (2001), Section 3.2: the faces of a
  rotation system, in `layout.py`.
- Holt, Eick and O'Brien, Handbook of computational group theory (2005), https://doi.org/10.1201/9781420035216: the
  coset enumeration of `cosets.py`.
- Magnus, Karrass and Solitar, Combinatorial group theory (1966), Theorem 4.6: two cyclically reduced elements of an
  amalgamated free product, of length at least two, are conjugate exactly when one is a cyclic permutation of the other
  conjugated by the amalgamated subgroup, in `reversal.py` and `apart.py`.
- Serre, Trees (1980), https://doi.org/10.1007/978-3-642-61856-7: an element of a free product has finite order exactly
  when it is conjugate into a factor, in `initial.py` and `reflections.py`; the tree of an amalgam (Chapter I,
  Section 4), in `layout.py` and `apart.py`.
- Magnus, Karrass and Solitar, Combinatorial group theory (1966), Chapters 2 and 5: the Reidemeister-Schreier
  rewriting, the Magnus expansion and the lower central series of a free group, whose quotient gamma_2/gamma_3 is free
  abelian on the commutators of a basis, in `twelvecubes.py`, `psl.py` and `counts.py`.
- Bilu, Hanrot and Voutier, Existence of primitive divisors of Lucas and Lehmer numbers, J. reine angew. Math. 539
  (2001) 75-122, https://doi.org/10.1515/crll.2001.080: the Lehmer numbers and their primitive divisors, in `psl.py`.
- The finite subgroups of the unit quaternions are cyclic, binary dihedral, 2T, 2O or 2I (classical), in `initial.py`.

## The library and the runner

`cosets.py` is the one library: coset enumeration on any number of generators (Todd-Coxeter in the HLT order,
coincidences by union-find), optionally stopped at a number of cosets with the entries it has defined kept; the
certificate of a complete table; and the group of Q6, (Z3 * Z3 * Z3) x| S3 beside the count, a letter a sent to
(g_a, s_a). The head of each check names what it reads: the standard library alone, or `cosets.py` or another check
beside it. `run.py` is the runner and lists the checks.
