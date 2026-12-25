# tests: the exact checks of the kernel

The computations the article cites, and further computations in models of the rules. Each check recomputes its claims from the relations alone, and none reads another
check's output. The checks are Python, read by no Lean file, but for one program in C, `closure.c`, which reaches
words of seventeen letters. Each claim below says how it is established:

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
| some checks | `python3 tests/run.py cube.py join.py` |
| every check but `frames3.py` and `collapse.py` (run.py's `SLOW`) | `python3 tests/run.py --fast` |
| one check by hand | `python3 -I tests/<check>.py` |
| `join.py` at 6 points (run by hand) | `python3 -I tests/join.py --full` |
| `exchange.py` to longer strings (run by hand) | `python3 -I tests/exchange.py --full` |
| `apart.py` with the count at length seven (run by hand) | `python3 -I tests/apart.py --full` |
| `closure.c` (run by hand) | `cc -O2 -o closure tests/closure.c`, then `./closure`, `./closure sweep`, `./closure mirror`, `./closure frames`, `./closure eleven`, `./closure six` |

`run.py` runs each check as `python3 -I <check>` from this folder. A check passes only when it exits with 0 and its
last line is exactly `ALL True`. Every `.py` file here must be a check, a library or a tool; a `.py` file that is
none of these fails the run. `closure.c` prints its lines the same way, its last line `ALL True` or `ALL False`.

## Conventions

- M is the monoid of x, y, z with the ties yx ~ xz ~ zy.
- d = yx is the centre.
- The lap is d d d.
- The count of a row is its number of letters. Every tie here keeps the count. So the classes of a set of ties at count
  k are the components of single substitutions among the 3^k rows of k letters. A union-find over all of them computes
  them exactly, with no cancellation and no normal form unless a line says so.
- A word of the act is a letter or a triplet [u c w]. The positive tie is the lift [[a b c] d e] ~ [a b [c d e]] and
  the centre rule [c [d e f] g] ~ [c f [e d g]].
- The centre tie at a frame (a, b, c) adds the front [b c w] ~ [a a w] ~ [c b w] and the back
  [w a b] ~ [w c c] ~ [w b a]. The frame is (x, y, z) unless a line names another.
- A word is read in M through its string: u, then c read backwards, then w. The letters at even places are exchanged
  (x and z).
- B3 = <s, t | sts = tst> is the group of fractions of M, with x = s, y = t, z = s^-1 t s.
- The join: [u a u] ~ [v b v] and [a a a] ~ [b b b] give u ~ v, at every pair of words a, b. It is no rule of the
  prelude and no statement of the article uses it; its two halves are the palindrome cancellation (a = b) and the cube
  cancellation. The checks that name it read it in their models, beside the eleven rules.
- **Group orders.** An order computed by coset enumeration (`cosets.py`) has two parts. The enumeration's upper
  bound is the standard property of HLT with coincidence handling. The certificate's lower bound comes from a checked
  table: complete, each entry's inverse the entry back, every relator returning at every row, the subgroup's
  generators fixing the first row, and every row reached from the first. The certificate alone gives only the lower
  bound.
- **Witnesses.** Where a line states that a model, a layout or a word exists, the check takes the first it meets in a
  stated order (the first model in the order of the elements in `joinmodels.py` J2 and J3, the first letter of y, z, x
  in the layouts of `reflections.py`, the first conjugator in `closure.c` frames); any other would do as well. Where a
  check credits an instance to one of several models (`halves.py`), it credits the first of its list that refutes it,
  so the number refuted does not depend on the list's order and the tally of each model does.
- **Classes of pairs.** Where a check decides one pair or one frame per class under symmetries that carry the rules
  (the relabellings of the letters, reading backwards, the exchange of the two words), it decides the least of the
  class and counts the class whole.
- **The identity.** In the group of Q6 modulo L, in its quotients and in the permutation models, which all hold
  x^6 = y^6 = z^6 = 1, the identity is written as the empty word (`''` or `()` in the code): it is the value of
  L = x^6, and a relator w ~ '' reads w ~ L.

## The checks

### classes.py: the claims with no other script

Terms are encoded as shape and leaf code; a union-find runs over every term of a count. Strings of M are handled the
same way.

| label | claim | bound | how |
|---|---|---|---|
| K1 | The positive tie's classes are the fibres of the string. | terms, 1, 3, 5, 7 letters | exact |
| K2 | The centre tie's classes are the fibres of the reading into M: 3, 15, 63, 255, 1023. | terms, 1, 3, 5, 7, 9 letters | exact |
| K2s | At the centre tie, the classes on the terms are those of the strings with front pairs at places (2i-1, 2i) and back pairs at (2i, 2i+1). | terms, 1, 3, 5, 7 letters | exact |
| K2s | On the strings alone: 2^(n+1)-1 classes, the fibres of M. | strings of odd count, 1, 3, ..., 13 letters | exact |
| K3 | 15 classes: three of five (the meet classes) and twelve of one. The class of [x x x] is self-dual; those of [x y x] and [y x y] are dual. | 3 letters | exact |
| K3 | One frame keeps [x y z] alone in its class. Both orientations at once tie it to [x x x]. | 3 letters | exact |
| K4 | Of the six relabellings with every triplet read backwards, only the exchange of x and z keeps the classes. | terms, 3, 5, 7 letters | exact |
| K5 | With the middle letter turned once or twice (x -> z -> y -> x), the tie is the centre tie at (y,z,x) or (z,x,y). The kept loads are z, then x. | terms, 3, 5, 7 letters | exact |
| K6 | s d^k ~ d^k s at k = 3, and at no load at k = 1, 2. | M, 3, 5, 7 letters | exact |
| K7 | [a b a] ~ [b a b], with the middle read plainly, holds at no two loads. Added at the dual pair it gives 3, 14, 42, 112 classes; at every pair, 3, 13, 33, 102. | terms, 1, 3, 5, 7 letters | exact |
| K8 | 3, 24, 162, 1053 classes: the odd coefficients of 1/(1-3t+3t^3). | terms, 1, 3, 5, 7 letters | exact; known (the series as the growth series) |
| K11 | The central classes of length at most 15 are d^3 and d^6. | union-find to 12 letters; to 15 by the normal form of `insert3.py` and the matrices, which agree | exact; model (the matrices, faithful at one length, known) |
| K11 | Of the steps of 2, 4, 6, 8 letters, those that commute with every load are the 87 writings of the lap. | M, 9 letters | exact |
| K12 | All nine lines, each tie read as the script's docstring states it. | terms, 1, 3, 5, 7 letters, and 9 letters at the centre tie (1023 classes) and at the centre tie with an exchange of the self-dual load and a dual load (51) | exact |
| K15 | The six-point model keeps the rules, the clauses and the cancellation, and [x x x] = y in it. The act closes on the three exchanges, so every word is one of them, and the return [x x [c z z]] ~ c holds at each and at no other element. | all elements | model |
| K16 | x^6 and z^6 are apart in M. | M, 6 letters | exact |

The readings of K12, stated:
- "Two orientations" is the frames (x,y,z) and (z,y,x).
- "A rotation of the loads" is (x,y,z) with (y,z,x), or with (z,x,y).
- "An exchange of the self-dual load and a dual load" is (x,y,z) with (y,x,z), or with (x,z,y).
- "The three choices of the self-dual load" is (x,y,z), (y,z,x), (z,x,y).
- "The middle place read plainly" is the front [y x w] ~ [x z w] ~ [z y w] with the back [w y x] ~ [w x z] ~ [w z y].

Needs the standard library.

### insert3.py: inserting a load into the normal form of M

| claim | bound | how |
|---|---|---|
| Inserting a load into a normal form of M (the centre in front): all moves agree, every string has its normal form, there are 2^(n+1)-1 values, and the insertion is injective. | strings of 1 to 11 generators (the argument sets the bound; 11 by default) | exact |

Needs the standard library.

### braid.py: the braid and the trefoil in the cube law

Q6 is the monoid of x, y, z with the six cube clauses aaa b ~ c aaa and the shared square x^6 ~ y^6 ~ z^6: the cube
law with the square of `lean/ternary/Prelude3.lean` (the square two of its rules, the other pairs in
`lean/ternary/Q6.lean`) read on strings at the frame of the letters. Its classes at a count by union-find over every row, or the class of one row by a search of
its clause steps. `lean/ternary/Q6Braid.lean` states the braid and the trefoil ties of the first two rows as closed
ties of `Tie`; the cubes crossing follow from `lean/ternary/Q6Rows.lean` (its ties among the words of the hub at count 6).

| claim | bound | how |
|---|---|---|
| The cubes cross, aaa bbb ~ ccc aaa, and the braid relation aaa bbb aaa ~ bbb aaa bbb holds for the three pairs. | counts 6, 9 | exact |
| With d = xxx yyy xxx, T = xxx yyy and T' = yyy xxx: d d, T T T, T' T' T' and x^18 are one class, of 63399 rows. | count 18 | exact |
| The braid monoid maps onto a proper quotient: in <a, b \| aba = bab> no relation applies to aa or bb, so each is alone in its class, while xxx xxx ~ yyy yyy in Q6. In the braid group a^2 and b^2 are apart (two matrices of SL(2, Z)). | count 2; the group | exact (separations in the model) |
| A reading of the rows of three, its levels: the 27 rows are 27 classes, and fall into the cubes, the nine, the nine' and the palindromes in two lines (3 + 3'). The turn keeps each set, and each cube exchanges the nine and the nine' and the two lines of the palindromes. | count 3, ties at counts 6 and 9 | exact; the sets are a reading, not classes |

Needs the standard library.

### cube.py: the cube law, its scale maps, the twin law and the meet, the shell of four

The cube law of `lean/ternary/Prelude3.lean`, with either form of its demand, read on strings at the frame of the letters: P1 the cube clauses
b aaa ~ aaa c (c = tau_a(b)), SQ the shared square, T1 the twin clauses a bbb ~ ccc a, E the cubes crossing, FAM the
twelve ties of count 9. Q6 is P1 with SQ, Tw is T1 with SQ, X their meet. Each relation keeps the count, so the classes
at a count are a union-find over every row. The model of Q6 is (Z3 * Z3 * Z3) x| S3 with the count,
a -> (s_a^-1, tau_a); it holds every relation of Q6, so a separation read in it is a separation in Q6. The shell of four
has six loads, the transpositions of S4, its TriStars abe, afd, ecd, bcf: the gluing of the tetrahedral layout, its
clauses tie premises, unlike the layout of the article, which is incidence data. `python3 -I tests/cube.py --full` adds the
two largest counts (S2 at 7, M4 at 12). Every exactness statement here is about the model or the strings, not a
statement of the kernel.

| claim | bound | how |
|---|---|---|
| L1: Q6 has 3, 9, 27, 75, 207, 567, 1551, 4239, 11583 classes; the model holds P1 and SQ and parts the classes exactly. The fold fails at the letters: b a and a tau_a(b) are apart in Q6, and the twin's a b and tau_a(b) a in Tw. | counts 1 to 9 | exact |
| L2: P1 alone leaves x^6, y^6, z^6 three classes, each central. | count 7 | exact |
| L3: P1 in front of a word (a letter at least behind it) with the read-back behind (D') alone, or in front and behind, under the act's congruence, has the partition of Q6; with (D) alone it keeps the last letter, 3, 27, 225, 1701, 12717 classes, each inside a class of Q6. | odd counts to 9, window 11 | exact |
| L4: the merge x -> xxz, y -> yyx, z -> zzy carries each move of the dual braid monoid to three cube steps and no fewer. | the three moves | exact |
| L5: the merge in the model: its images (s_x s_z^-1, tau_z) and its kin, the three sides of the moves with one image (1, r); the classes of the dual braid monoid, 2^(n+1) - 1, go to distinct values; U = (Delta delta)^2 and U^-1 V go to W1 and W2, whose reduced words of 0 to 6 letters are 1457 distinct elements; at each chain c (no factor a rho(a), rho the cycle x -> z -> y -> x), the merge's image of c has no run of three and its letters at the places 1, 4, 7, ... are c. The classes of Q6 are f(n) + 3 (f(n-3) + ...) and ((1+r3)^(n+1) + (1-r3)^(n+1))/2 - 1. | counts 1 to 8 (765 chains); 1 to 9 | exact |
| S1: the scale maps: s_m one to one at m = 5, 7, 11, 13; s_3 folds 9 to 3 and 27 to 3, and s_9 too; s_2 breaks a tie. | counts 1 to 8 | exact (in the model) |
| S2: the frames of three words of count 5 at which P1 and SQ hold: 213, of them 207 constant and six a -> pi(a)^5; at count 7 (--full): 1593. | counts 5 and 7 | exact |
| S3: the family Q_2k at k = 3, 5, 7: its model holds it and parts its classes, it cancels, and the scale maps as stated. | counts to 7 | exact |
| M1: chi is an involution carrying the partition of Q6 onto that of Tw; xxxy ~ zxxx in Q6 and not in Tw. | counts to 9 | exact |
| M2: X has 3, 9, 27, 81, 243, 723, 2151, 6399, 18999 classes; E, SQ and FAM hold in both laws and give 19035 at count 9; each tie of FAM is three P1 and six T1 steps. | counts 1 to 9 | exact |
| M3: in K x| S3 the twelve ties are the relators (F1) and (F2), 18 up to rotation and inversion. | the relators | exact |
| M4 (--full): the gluing of P1 and T1 with the square has 496779 classes, X 496755. | count 12 | exact |
| M5: the gluing of P1 and T1 with the read-back of a doubled letter in front and behind, no square, has the partition of X and ties the square. | counts 1 to 9, window 11 | exact |
| H1: in the glued shell law, k^3 m l^3 ~ k^3 l^3 m for each far pair, nine steps at (a, c, b) and no fewer; no bond at a seventh letter. | seven letters | exact |
| H2: the S4 law with the square has 6, 36, 216, 1266, 7416, 43422 classes, glued with the square 6, 36, 216, 1272, 7488, 44067; the S4 law cancels and its model parts its classes. | counts 1 to 6 | exact |
| H3: on tuples of k transpositions, the Hurwitz moves and the square leave one orbit per product. | k = 2, 3, 4 | exact |
| H4: in the model of H2 the loads of each TriStar read as the letters of Q6, so their words hold the join; on the words of each of the 16 other triples of loads the join fails, by a witness. | lengths 1 to 7 | exact |

Needs the standard library.

### models.py: the named models and what each holds

Each model is a set with a ternary operation and the letters' images, two words tied when their values are equal, or
a relation on words. A rule holds when it holds at every element (Z/9) or at every word of the pool (the words of 1, 3
and 5 letters). What holds in a model and is no theorem of the kernel is a fact of that model alone.

| check | bound | how |
|---|---|---|
| Z9a: Z/9, letters 0, 3, 6, act u + 2c + w, holds the 21 rules, the reading backwards and the four copies; the one-load statement fails at c = 1, 1 against 4. | every element | exact |
| Z9b: Z/9, letters 1, 4, 7, act u + 2c + w: every part but the nesting at the letters. | every element | exact |
| STR: plain strings: every part but the clauses. | the pool | exact |
| PT: every act one value: every part but the pull-backs. | the pool | exact |
| CNT: the relation of counts at most: every part but the meet, the plain pull-backs among them. | the pool | exact |
| CON: the strings equal in Q6, in its faithful model, with the letters x and y tied besides: every part but compatibility. | the pool | exact |
| FRB: {0, 1}, the act the largest of its places, x = z = 1, y = 0: of the twelve lines of the centre and the load triplet, all but the read-back in front along xx hold, which fails. | every element | exact |
| FCL: S5, the first letter applied first: each of the three clauses in front, z xxx ~ xxx y, z yyy ~ yyy x, y zzz ~ zzz x, fails at a triple that holds the other two. | the three triples | exact |
| TWL: the cube clauses and the letters: the relabellings act simply transitively on the six clauses; a set fixed by a rotation is a union of the two cyclic triples, one fixed by a transposition a union of its three pairs, one of each kind; every four clauses hold a non-cyclic triple; in S5, the first letter applied first, a pair of each kind held exactly, x = (2 4 3 5), y = (1 4 3 2), z = (1 5 4 2 3) holding no clause, and x = (1 2 5 3 4), y = (1 3 4)(2 5), z = (1 5 2 3 4) the two clauses at y^3 with y^6 = 1 and x^6 not. | the 64 sets of clauses; the five triples | exact |
| CYC: the group of order 150 on fifteen points beside the length: the cyclic triple z xxx ~ xxx y, x yyy ~ yyy z, y zzz ~ zzz x holds and the other three clauses fail; the values of the words of each odd length are those of length 9 from length 9 on, and at each odd length the cube and u -> u a u, at every value a, are one to one on them, so the join holds. | every odd length | exact |
| APX: the 27 words of three letters: at each letter a, [a a a] alone is kept letter by letter by the twist at a, and alone kept by the four maps at the load. | the 27 words | exact |
| NST: a word read as its count, odd, and a transposition of S3, the act adding the counts and composing, x, y, z at count three and a, b, c at count one with their loads: with the act moved to c at (a, b, X) the nesting from the left at X fails alone among the twelve lines, at (X, a, b) the nesting from the right. | count seven, the whole check | exact |
| ELV: the eleven rules: the nesting models of NST hold the lap rule and the pull-back behind along yy; in S3 with x the identity and y a transposition, z the identity breaks z xxx alone of the two clauses and z = y breaks x yyy alone, x^6 = y^6 in both. | count seven; every element | exact |
| TWN: the twin in S5 with three distinct letters: 8160 models, each with x^6 = y^6 = z^6; each twist fails to keep a premise in 7280, some twist in 7920, a -> a^5 in 5280. | words to five letters | exact |
| LST: one last letter: every rule but the pull-back behind. | the pool | exact |
| SL3: SL(3, F19): the law and the mirror hold, the tie (xy)^4 x ~ x holds and its copy along a -> a^5 fails; the copies of yyyyy and xyxyxyx are tied, the two not. | words to 5 letters | exact |
| S3: S3 with the transpositions as letters and the product as the act: the 21 rules hold, [x x x] ~ x, every word tied to one letter, a doubled letter a neutral, the letters apart, and the nine pairs x^6, xxxyyy, yyyxxx; x^9, y^9, z^9; x^12, (xxxyyy)^2, (yyyxxx)^2 apart; xyxxx and xxxxz both z; at every numbering of the letters by Z/3 the act is u - c + w. | every element; words to 5 letters | exact |
| S5: S5 with x = (1 2 3)(4 5), y = (1 2 4)(3 5), z = (1 2 5)(3 4) and the product as the act: the 21 rules hold, each letter of order six, the letters apart, the cubes the transpositions (4 5), (3 5), (3 4), the group of order 120; [x x x] ~ [y z [y z y]], which S3 keeps apart. | every element; the named words | exact |
| S13: permutations of 13 points, each letter of order six: the 21 rules hold, the tie (xxyxyz)^13 x ~ x^79 of one count holds with its twists, and its mirror and its copy along a -> a^5 fail; the copies of x (zyxyxx)^13 and x^79 are tied, the two not. | the named words | exact |
| F17: dimension 8 over F17, the lap of order four: the law and the copy hold, the tie w^(2K) x ~ x^7 holds and read backwards fails. | the named words | exact |
| S7: x = (2 3 4 5 6 7), y = (1 2 3 7 5 6), z = (1 5 6 4 2 3) on seven points: the law with x^6 = 1, letters and cubes three apiece, the ties XX ~ YZ and its kin at the merged frame held and none at the cubes; the group S7. | the named words | exact |
| S5b: S5 read further: the nine pairs apart; x^5 ~ yyzyy, apart in S3; xxx ~ yzyzy and x ~ xxxyxxz, whose images under a -> a^3 and a -> a^9 are apart; xyx and zyz, xyz and xxx, xyzyx and yxzxy apart; every string of three letters tied to one of five, no neutral string of two or four letters and 21 of six; the 240 triples of S5 that hold the six clauses with the letters apart give the relations on words of S3 and of S5 alone. | every triple of S5; strings to 6 letters | exact |
| PGL7: PGL(2,7) on the projective line over F7, x: t -> t/(2t + 3), y: t -> (t + 2)/3, z: t -> (t + 3)/(3t): the six clauses, the letters apart and of order six, the group of order 336; xyx ~ zyz and its two relabellings, which S3 and S5 keep apart. | the named words | exact |
| REV: S4 with x, y, z = 1230, 1302, 3201: one clause at each cube holds, its reverse fails, x^6 and y^6 apart; S3 with x = (2 3), y = (1 2 3), z = (1 3 2): the clauses at the cube of x alone. | the named words | exact |
| MIR: the words read backwards as an exchange of the letters: 39 palindromes, 13 kept by D_a at each letter, none read backwards as a turn. | words to 5 letters | exact |

### sheets.py: the cube law read back into the law of M on 27 sheets

A reading with 27 sheets: at each sheet and letter a next sheet and a label, a positive word of M. The table is written
in the script. M is the dual braid monoid of three strands, its ties computed in B3 through Artin's representation on the free group of rank three,
which is faithful, M embedding in B3.

| claim | bound | how |
|---|---|---|
| T1: each letter moves the 27 sheets one to one; the 81 labels are positive words of odd count, 30 of one letter, 48 of three, 3 of five. | the table | exact |
| T2: each cube clause and each tie of sixth powers, read from each sheet, ends at one sheet on both sides with labels tied in M: 243 of 243. | the table | exact |
| T3: the merge of a letter, read from the sheet 0, returns there and reads the letter followed by one lap. | the three letters | exact |
| T4: x^6 moves the sheets in nine cycles of three; x^18 from the sheet 0 returns and reads the lap seven times. | the table | exact |
| T5: zzyyxx, xxzzyy, yyxxzz are the lap in M: each doubled letter completes to the lap in front and behind. | the three words | exact |
| T6: the permutations of the letters generate a group of order 1458, transitive on the 27 sheets, graded by the count modulo three, the stabilizer of the sheet 0 of order 54; by T2 it is a quotient of Q6's group of fractions. | the table | exact |

Needs the standard library.

### stabilizer.py: the group of the sheets and the stabilizer of a sheet

The group G that the three permutations of the letters generate on the 27 sheets of `sheets.py`, whose table it
reads from that file's text. G is a group, with inverses: a model, and its statements are facts of that model.

| claim | bound | how |
|---|---|---|
| G1: G has order 1458; A, the words of count 0 mod 6 whose letters read as their exchanges compose to the identity, is a normal subgroup, F3^4; G/A is S3 x Z3; x has order 18; the centre is the powers of the lap x^6; (x y^-1)^3 = 1. | the group | exact |
| G2: no element of count prime to 3 has order 3, so the extension does not split. | the group | exact |
| G3: at the three sheets of one lap orbit the stabilizer is D x| C, D = <x^2 y^-2, y^2 z^-2> (F3^2), C = <x^9, y^9, z^9> (S3), of order 54. | the group | exact |
| G4: at the base sheet the stabilizer is the conjugate by zx, generated by xxz, yyx and xxxzxx; the merge's image is S3 x Z3, of order 18 and index 3 in it. | the group | exact |
| G5: the only groups between the stabilizer and G are the stabilizer with the lap (162) and the count 0 mod 3 (486): the only blocks are the lap's nine orbits and the three grades. | the group | exact |
| G6: the sheets 0.(x^6)^i E^j x^k, E = xxyyzz x^12, i, j, k in 0..2, are the 27 sheets, each once. | the 27 cells | exact |

Needs the standard library.

### join.py: the join in groups of permutations

A triple of permutations read as the letters, a word as the product of its letters, the tie as equality. Every group
holds carry, meet, nest and the pulls; the join holds on the products of words exactly when the cube map and each map
u -> u a u are one to one there. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| J1: S3 at its three transpositions holds the six clauses and the join; so it holds the eleven lines and the join. | the group | exact |
| J2: S5 at (1 2 3)(4 5), (1 2 4)(3 5), (1 2 5)(3 4) holds the six clauses and fails the join: [xyy x xyy] = [xzz x xzz] with xyy, xzz apart, and x, xxx apart with equal cubes. | the group | exact |
| J3: Z/2, the act the sum and the letters one element, holds the other lines and fails the join. | the group | exact |
| J4: every group of permutations of 4 or 5 points (6 with `--full`) whose letters hold one rotation orbit of clauses and fail another clause fails the join: 24, 240 (and 2880) such triples. | 4, 5 (6) points | exact |

Needs the standard library. J4 at 6 points takes some minutes and runs by hand only.

### closing.py: the closings at the words of three letters, in the group of counts and permutations

A letter c is (e_c, t_c, 1) in (Z3^3 x| S3) x Z, the group (Z3 * Z3 * Z3) x| S3 beside the count with its free product
made abelian; a word is the product of its letters. The closings X X w ~ L w at the 27 words of three letters, and at
k = 2, 3, are read as a quotient of the vector part. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| C1: the closings and their images under S3 span 3 vectors of Z3^3. | the group | exact |
| C2: the six cube clauses and the closings at the 27 words, k = 1, 2, 3, hold; with the group's carry, meet, nest and pulls, the model holds the eleven lines. | the group | exact |
| C3: xx and yy are apart, and the three letters are apart: the closings do not give the tie of squares. | the group | exact |
| C4: on the values of the words of odd count to nine (3, 9, 9, 9, 9 at the counts 1 to 9), the cube map and each map u -> u a u are one to one: the join holds on those words. With a middle of even count, which no word has, the cancellation of palindromes fails. | odd counts to 9 | exact |

Needs the standard library.

### lengths.py: small models beside the length or with the letters tied

A model is a set of values with the three letters as constants; in a group a word takes the product of its letters,
and a group holds the eleven rules. The join is checked on the values: [u a u] = [v b v] and
[a a a] = [b b b] give u = v. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| P1: Z11 x\| Z5 with the three letters all (0, 1) holds the eleven rules and the join at every value; L = x^6 commutes with each letter and not with (1, 0), and the centre is trivial. | the group | exact |
| P2: the six cube clauses with x = y^3 added give a group of order 2, with x = y^5 one of order 4; the three letters are one element in each. The certificate refuses the table of order 4 for the relators of x = y^3. | coset enumeration, certified | exact |
| P3: the length modulo M, the letters one value, holds the eleven rules at every M: a sum is associative, and a translation modulo M is one to one. | every M | arithmetic |
| P3: the join holds there exactly when neither 3 nor 4 divides M. | M = 1 to 36 | exact |
| P4: the heap beside the length modulo m: the cube cancellation holds exactly when 3 does not divide m, the cancellation of palindromes exactly when 4 does not; at one length both hold at every m. | m = 1 to 24 | exact |
| P5: at m = 4 the heap holds the cube cancellation and fails the cancellation of palindromes and the rule of one square under a common tail. | the group | exact |

Needs the standard library.

### layers.py: the closings, the group of the closings, and the quotients of G0 by layers

G0 = (Z3 * Z3 * Z3) x| S3 is the group of Q6 modulo L (`cosets.py`). F4, the kernel of G0 onto Z3 x S3, is free of
rank 4; a layer is F4/N with N normal in G0, and an abelian layer is a quotient of A = F4/[F4, F4] = Z^4 by a lattice
stable under the action of Z3 x S3. The quotient G0/N beside the length holds the eleven rules;
the two halves of the join are read on the values, and on an abelian layer by the operators 1 + c + c^2 (odd length)
and 1 + c (even length) of the conjugations c. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| C1: the closing X^(2k) w ~ L^k w holds in the group of Q6 at the cubes aaa at k = 1, 2, 3, and at the other 24 words of three letters at none. | k = 1, 2, 3 | exact |
| C2: G0 with X X = 1 at the 27 words of three letters (the group of the closings) has order 162, and so has G0 with commutators in G0'' added; the group of the closings is G0/G0''. | coset enumeration, certified | exact |
| L1: the 18 matrices of Z3 x S3 on A form a homomorphism into GL(4, Z); each letter has characteristic polynomial t^4 + t^2 + 1. | the 18 matrices | exact |
| L2: among the stable lattices containing qA the join holds exactly at the layers of order 1, 3 and 9; the cube half fails wherever the palindrome half fails; the palindrome half holds on every layer of odd order. | q = 2, 3, 4, 5, 7, 8, 9, 11, 13 | exact |
| L3: the operators agree with the halves read on the elements, and the words of one length reach every element of their length modulo 6 from some length on. | layers with \|G0/N\| <= 1500 | exact |
| L4: the quotients that hold the join have orders 18, 54, 162; at 54 and 162 the letters match those of the affine group of F3[t]/(t+1)^j (j = 2, 3); at 162 the part of length 0 modulo 6 is abelian of order 27. | the three quotients | exact |
| M1: the kernel of G0 onto each of the three is free, of rank 4, 10, 28; on its first homology over Q the kernel of 1 + c + c^2 at the letter x spans the whole module under the three letters. | the three kernels | exact |
| H1: the layers of exponent 2 and 5 give quotients of orders 288 and 11250 that hold every congruence of Q6 beside the length; each fails a half of the join on its cosets. | exponents 2 and 5 | exact |

Needs the standard library.

### reflections.py: reflections, bonds and layouts

A reflection is a word whose square is a power of L; the bond of two reflections is the order of their product modulo L,
and no finite bond means an infinite order: a finite order in G0 divides 18, since g^6 lies in Z3 * Z3 * Z3, where an
element of finite order lies in a conjugate of a factor (Serre, below), so powers to the 18th decide it. The frames of a
reflection are the three cosets g S3 of G0 it fixes. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| R1: each cube has six neighbours of bond 3, two in each of its frames; the two of one frame have bond 3, the others no finite bond. | powers to 18 | exact; known (finite order in a free product) |
| R2: the reflections of odd count are 159 elements modulo L; two have bond 3 exactly when they share a frame: 189 pairs. The bond-3 graph has no induced cycle of 4, 5 or 6 reflections. | count to 9 | exact |
| R3: every tree with at most three neighbours at a node among A1..A8, D4..D8, E6, E7, E8, their affine forms and T(2,3,7), T(3,3,4), T(2,4,5) is laid out from x^3 with bond 3 on its edges and no finite bond off them. | the listed trees | exact |
| R4: the layout of D4 at two letters, centre x^3, loads y^3, x^2 y^3 x^4, x^4 y^3 x^2; conjugation by x^2 keeps the centre and turns the loads. | the layout | exact |
| R5: a model in S7 holds the six cube clauses, generates S7, and holds three words with the relations of B3, generating a group of order 48. | the group | exact |
| R6: the simplex gluing on n indices holds the cube clause at every ordered pair of loads; the cubes generate a group of order n! modulo L, bond 3 at loads sharing an index and 2 at a far pair; k^3 m l^3 ~ k^3 l^3 m in nine steps and no fewer; tying the cubes of one far pair leaves 3 classes of loads at n = 4 and one at n = 5, 6. | n = 4, 5, 6 | exact |

Needs the standard library.

### joinmodels.py: finite models of the eleven rules against the join

The letters are three elements of a finite group holding the six cube clauses; a word is read as the product of its
letters beside its length. Such a model holds the eleven rules. Models: their statements are facts
of those models.

| claim | bound | how |
|---|---|---|
| J1: the models on nine, 24 and seven points (orders 162, 1008, 5040) keep the letters apart and fail the join. | lengths to 9 | exact |
| J2: PSL(2, p) holds the clauses with the letters apart, and the cube map is not one to one on a fibre of odd length. | p = 11, 13, 23, 37, 47; lengths to 9 | exact |
| J3: SL(2, 11) at letters of order 12 holds the clauses with the letters apart and fails the join. | lengths to 9 | exact |
| J4: PGammaL(2, 8) on nine points: twelve models generate the group; in each, reading backwards does not reflect congruences, the cancellation at s_k fails at k = 3, 5 modulo 6 and holds at k = 1 modulo 6, and the join fails. | k to 23; lengths 1, 3, 5 | exact |
| J5: in the group of Q6 the cancellation at s_k holds at k = 1, 5 modulo 6 and fails at k = 3 modulo 6; s_3(xxz) = s_3(xyx) with xxz, xyx apart in the model of 162 elements. | k = 1 to 23; lengths 1, 3, 5 | exact |
| J6: the models of 18, 54 and 162 elements hold the join, and two words are congruent there exactly when their reversals are. | lengths to 9; to 7 | exact |
| J7: the heap beside the length modulo 5 holds the eleven rules and the join with the letters apart; s_5(x) ~ s_5(xxx) while x and xxx are apart. | the group | exact |

Needs the standard library.

### exchange.py: the exchange chi and the join on both sides of it

For letters Q with turns tau_a, M_k(Q) has the relations b a^k = a^k tau_a(b) and a^(2k) = b^(2k), Tw_k(Q) the
relations a b^k = tau_a^-1(b)^k a and the same squares. Their classes at a length are computed by union-find over
every relation at every place. `python3 -I tests/exchange.py --full` runs X2 to the longer bounds.

| claim | bound | how |
|---|---|---|
| X1: the frame, the transpositions of S4 and of S5, and the dihedral quandle of order five are quandles with turns of order two, and chi sends the relations of M_k onto those of Tw_k. | the four quandles | exact |
| X2: chi carries the partition of M_k onto that of Tw_k, at k = 3 and k = 5. | the frame 9 and 12 letters, S4 7 and 10, S5 6 and 9, the dihedral 7 and 10 (with --full 11 and 13, 8 and 10, 7 and 10, 8 and 11) | exact |
| X3: at k = 2 and k = 4 on the frame there is no exchange: 45 and 46 classes at length 4 (k = 2), 5913 and 5914 at length 8 (k = 4). | those lengths | exact |
| X4: the twin of Q6 fails the join: (xxx yy)^3 ~ x^15 by an explicit chain, while x^5 and xxx yy are apart. | the chain | exact |
| X5: the six-load law and its twin fail the join at every far pair (l, m): l^3 l l^3 ~ m^3 l m^3 while l^3 and m^3 are apart. | lengths 3 and 7 | exact |
| X6: the map Psi of M_k(X) (each letter a read as (s_a^-1, t_a, 1)) holds the relations and is one to one on the classes; on the frame the classes number the strings with no run of k times the products of blocks; the monoid of the blocks is one to one into Pi x Z. | the frame k = 3, 5, 7 to length 8; S4 and the dihedral quandle of order five, k = 3, to 6; the blocks at the frame, S4, S5, S6 to 6, 6, 5, 4 | exact |
| X7: the failures: at type B2, t^3 and (sts)^3 apart with one inner image; with Pi = W(B2) one to one to length 5, s^3 (tst)^3 and t^3 (sts)^3 apart with one image, and equal after s^3 on either side; at the dihedral quandle of order nine, 000666 and 111777 apart with one image, and 13 classes of two blocks over 9 products. | lengths 3, 5, 6, 9; two blocks | exact |
| X8: the scale maps at the frame: at odd m, s_m ties exactly the pairs equal in Q_2k/d, d = gcd(m, k), the letters kept (Q_2, the heap, at d = k). | (k, m) = (3, 3), (3, 5), (5, 3), (5, 5), (7, 3), (9, 3), to lengths 4, 2, 3, 2, 3, 4 | exact |

Needs the standard library.

### twoctx.py: a congruence of two contexts added to the cube law or the twin's

A law is closed on the words of 1 to 9 letters: its relations at every place, the congruence of contexts, the
cancellation of a doubled letter at either end, and the relabellings of the letters. A congruence of two contexts ties
two pairs of loads of a frame in front of every word or behind: 432 at the letters, the merge and the mirror merge, in
front and behind, for the two laws; a fold congruence ties pairs of one class (the hub, M's pairs, the mirror's), a
cross congruence pairs of two.

| claim | bound | how |
|---|---|---|
| T1: of the 432, the law holds 12 (the cube law's at the merge frames), 258 tie two loads or two letters, and 162 are open, tying neither within 9 letters: the cube law's 42 fold and 12 cross congruences, the twin's 54 and 54. | words to 9 letters | exact |
| T2: with each of the twin's 54 open cross congruences the twin ties xxx ~ yyy, so the join ties two letters. | words to 9 letters | exact |
| T3: the cube law in (Z3 * Z3 * Z3) x\| S3 and the twin in (Z3 * Z3 * Z3) x S3, beside the length, part the words exactly as the closure does, and hold the images under the cube map of the fold congruences. | words to 9 letters | exact |
| T4: the twin with the hub holds each of its 54 open fold congruences and has three classes at each count; the length with the colour a_1 - a_2 + a_3 - ... modulo 3 holds each law, the hub and every fold congruence. | words to 9 letters | exact |
| T5: the cube law's 12 open cross congruences, read at the frame of the cubes, tie two letters; at the merge frames a model in S7 holds them with the letters apart and the loads of each merge frame apart. | words to 9 letters; the group | exact; model |

Needs the standard library.

### collapse.py: the eleven rules, and the join, at a premise of three and five letters

A pair is two words of one length apart in Q6. The group reading: H, the group of Q6 with L tied to 1, modulo the
premise and closed under the join, enumerated over the cosets of <x>; the order of the end model names it (6 the
letters tied, 18 the heap, 54, 162 lengths and vectors). The words reading: the words of odd length to a bound, closed
under the rules with the premise; every tie it finds is a derivation. Pairs are taken one per class under the
relabellings, the exchange of the two words and reading backwards, and counted with their classes.

| claim | bound | how |
|---|---|---|
| C1: 351 pairs of three letters are apart in Q6; the heap separates 243 and identifies 108, the pairs with equal images at the frame of the cubes. | three letters | exact |
| C2: over the eleven rules 240 of the 243 collapse in the group reading, and xyx ~ zyz with its relabellings forces a group of order 2016; with the join all 243 collapse. Over the eleven rules the 108 force the heap at 78, the group of order 54 at 18, that of order 162 at 9, and at 3 (xyz ~ zyx and its relabellings) the enumeration does not close; with the join they force the heap at 81 and the group of order 54 at 27. | the group reading | exact |
| C3: the words reading derives the 240 over the eleven rules and the 3 with the join, and rev(u) ~ rev(v) gives u ~ v at each of the 351. | words to 7 letters | exact |
| C4: 21,321 pairs of five letters are apart in Q6; the heap separates 14,283 and identifies 7,038. Over the eleven rules, within 60,000 cosets of <x>, 13,812 of the 14,283 close on order 6, the letters tied (each derived within 11 letters by `closure.c` sweep); of the other 471, 351 force a finite group of order 360 to 41,040, the letters apart, and at 120 the enumeration does not close within 60,000 cosets of <x>. With the join all 14,283 collapse. Over the eleven rules, within 400,000 cosets of <x>, the 7,038 force the heap at 4,143, the group of order 54 at 948, one of order 162 at 966 (lengths and vectors at 456, G0/H' at 510), eighteen other finite groups at 702, and at 279 the enumeration does not close. With the join the 7,038 force the heap at 4,761, the group of order 54 at 1,581, lengths and vectors at 687; at 9 the closing does not end within 12 rounds of enumeration (stopped at 60,000, then 180,000, cosets of <x>), each of them tied in lengths and vectors. | the group reading | exact |
| C5: Q6 has 1,551 elements of seven letters; of their 1,202,025 pairs the heap separates 801,867. | seven letters | exact |
| C6: of the 120 left at 60,000 cosets, 75 hold in a permutation model with the letters apart, the action of the group of Q6 modulo the pair on the cosets of a subgroup (9 to 15,000 points), certified; 12 more, the classes of xxyxz ~ zyxyy and xyzxy ~ yzxyz, hold in one model in A7 on seven points; each model is checked at every pair of its class. At 12, the class of xyxzy ~ yzyxz, the group closes on order 6; 21 in four classes are left. A model keeps the letters apart at 438 of the 14,283 over the eleven rules. With `closure.c` eleven, which derives the 12 within 13 letters and the 6 of xyxxy ~ yxyyx within 17: 13,830 collapse over the eleven rules, 438 do not, 15 are open (xyxyz ~ zyzyx, xyxzx ~ yxyzy, xyzyx ~ yxzxy). | 2,000,000 cosets of <x>; the models | exact; model |

Needs the standard library.

### initial.py: the initial model modulo L

Modulo L the group of Q6 is G0 = (Z3 * Z3 * Z3) x| S3. An element of a free product has finite order exactly when its
cyclically reduced form has at most one letter (Serre, below).

| claim | bound | how |
|---|---|---|
| I1: each of the 24 words of three letters other than the cubes has infinite order modulo L; each cube has order two. | the 27 words | exact; known (the free product) |
| I2: the turns at the host x, E0 = x^3 y^3, E1, E2, have order three, x E2 x^-1 = E0^-1, no two commute, and no reduced product of one to eight of them is 1. | products to 8 | exact |
| I3: the group of Q6 maps onto none of Q8, 2T, 2O, 2I, nor onto Dic_n at n = 2, 4, ..., 12, and onto Dic_3; at every n onto Dic_3 alone. | every pair of images; every n | exact; known (the finite subgroups of the unit quaternions); argument (every n) |

Needs the standard library.

### halves.py: the two halves of the join at their small instances

The palindrome cancellation at two letters u, v and a a letter or a word of three letters (90 instances), and the cube
cancellation at two letters or two words of three letters (354 instances), over the eleven rules. An instance is
derived by the words reading of `collapse.py` to 7, 9 or 11 letters, or refuted by a model: three permutations holding
the six cube clauses, the letters apart, where the hypothesis holds and u, v are apart. Six models, each at the six
relabellings of its letters. Every instance is counted; the derivation is computed once per class under the
relabellings, reading backwards and the exchange of the two sides. A refuted instance is credited to the first model of
the list that refutes it, so the tally of each model, not the number refuted, follows the order of the list.

| claim | bound | how |
|---|---|---|
| H1: each of the six models holds the six cube clauses and x^6 = y^6 = z^6, with the letters apart. | the groups | exact |
| H2: the palindrome cancellation is derived at 81 of the 90 instances and refuted by a model at the other 9. | words to 11 letters | exact; model |
| H3: the cube cancellation is derived at 78 of the 354, refuted by a model at 192, and decided neither way here at 84. | words to 11 letters | exact; model |

Needs the standard library.

### cubehalf.py: the cube cancellation does not give the palindrome cancellation at equal length

The finite facts of a model X' = G / N' in which the two halves of the join part at equal length (an argument by hand),
G the group of Q6 read as G0 beside the length, r0 = (xyz)^2 x^-6, N' the normal closure of r0^2 and of the commutators
of r0 with x^2, y^2, z^2. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| P1: in G, z^-5 yxzyx = x^2 r0 x^-2 and z^-5 xyzxy = z r0 z^-1; r0 has length 0 and trivial image in S3; z zzzzz = L. | the words | exact |
| P2: three permutations of sixteen points hold the six cube clauses and x^6 = 1; they generate 1152 elements. | the group | exact |
| P3: there (xyz)^2 is an involution other than 1 that commutes with x^2, y^2, z^2, so the map of G kills N' and not r0. | the group | exact; model |
| P4: there zzzzz differs from yxzyx and from xyzxy, so they are apart in X'. | the group | model |

Needs the standard library.

### lengthtwo.py: a congruence that changes the length by two, h^10 w ~ L^8 w, h = xxyyz

The finite facts of the model G / << h^10 L^-8 >> of the question of the two splits, item (2): the relator and the
hypotheses of the cited small cancellation theorems, read in G0 = (Z3 * Z3 * Z3) x| S3. A piece is a common head of two
distinct members of the symmetrized set, its last syllable only in the same factor (Bogley and Pride).

| claim | bound | how |
|---|---|---|
| T1: h^10 has length 50 and trivial image in S3; L^8 has length 48. | the words | exact |
| T2: in the part of even length, Z3 * Z3 = <s> * <t>, h^2 = s t s t s2 t2 s t2 s t2 s2 t, 12 syllables, no proper power. | the word | exact |
| T3: its fifth power is no cyclic permutation of its inverse; a piece has at most 4 of the 60 syllables, and at most 5 with a syllable split between the ends. | the symmetrized set | exact |
| T4: the subgroup of index 3 over <x^3>, Z6 * Z3 modulo the conjugates of h^10, has the two relators (x5 g x3 g2 x3 g x5 g2)^5 and (x4 g x3 g)^10, neither a cyclic permutation of an inverse, with pieces of at most 4 of 40 syllables. | the symmetrized set | exact |

Needs the standard library.

### frames3.py: frames of three words of three letters

A frame is three words u_x, u_y, u_z of three letters with its six clauses u_p u_q^3 = u_q^3 u_r; one frame is taken
in each orbit of the relabellings and the permutations of the places. Q_u, the group of Q6 with L tied to 1 modulo the
frame's clauses, is enumerated over the cosets of <x> to 67,000 cosets, certified when it closes, and each closed frame
is put in the first of: a collapse, one word, conjugate to the cubes, or neither.

| claim | bound | how |
|---|---|---|
| F1: 619 frames; 6 are solutions, none of which closes; 122 have two equal words. | the orbits | exact |
| F2: of the 496 other frames, 271 collapse, 19 are one word, 83 are conjugate to the cubes, 33 are neither (orders 54, 162, 2016, 4374), and 90 do not close below the limit. | 67,000 cosets | exact |
| F3: at 21 of the 33 a model of the eleven rules and the join (162 or 54 elements) has the frame's clauses with the letters apart, the frame neither one word nor conjugate to the cubes. | the two groups | exact |

Needs the standard library.

### finality.py: the eleven rules and the join at a premise of length five, in the model H

K = <a, b, c | a^3, b^3, c^3, (ab)^3, (bc)^3, (ca)^3> and H = K x| S3, a quotient of G0. Models: their statements are
facts of those models.

| claim | bound | how |
|---|---|---|
| N1: (xyz)^2 is (ac)^3 L in the group of Q6, and its images under S3 are conjugates of the relators of K, so G0 modulo (xyz)^2 is H. | the relators | exact |
| N2: in the vertex group of K's triangle of groups, read as affine maps over the Eisenstein integers (its relations hold there, so its 6-cycles are among those found there), the 6-cycles of the link are the two constant ones, and no triangle has its three vertices flat: no flat disk of radius two. | the vertex group | exact |
| N3: at length five, 696 pairs of distinct elements of Q6 are identified by lengths and vectors; each difference lies in Z3 * Z3 * Z3. | five letters | exact |
| N4: H identifies 9 of them, the pairs within {zzzzz, yxzyx, xyzxy} and its relabellings: 6 differences are conjugates of a relator of K whose images under S3 reach the three relators, so G0 modulo the difference is H; 3 are a relator times such a conjugate, so G0 modulo the difference maps onto H. | the 696 | exact |
| N5: the other 687 act nontrivially on the projective line over F7 under one of 166 maps of K into PSL(2, 7), so H keeps them apart. | the 687 | exact |

Needs the standard library.

### reversal.py: the reversal of a premise carried by a written context

A context at a pair u, v of one length is a written context [a . b] and a written word c with [a u b] ~ rev(u) c and
[a v b] ~ rev(v) c, or the same with rev(u) and rev(v) exchanged; in G0 it exists exactly when rev(u) rev(v)^-1 is
conjugate to u v^-1 or to its inverse. G0 is read as the amalgam of <x> (order six) and S3 (the cubes) over <x^3>, and
conjugacy is decided by cyclic reduction (Magnus, Karrass and Solitar, below); every conjugator found is checked. Pairs
are decided once per class under the relabellings, reading backwards and the exchange of the two words, at the least
pair of the class, and counted with their classes; at three letters they are counted again at every pair.

| claim | bound | how |
|---|---|---|
| R1: the amalgam holds the six cube clauses and x^6 = 1, and the words of 1 to 7 letters take 3, 9, 27, 75, 207, 567, 1551 values. | 1 to 7 letters | exact |
| R2: the test finds a conjugator wherever one of the ball of radius four conjugates. | 103 pairs of five letters (the classes in order, two by two) | exact |
| R3: of the pairs of three letters the heap identifies, a context exists at 96 of 108; of those it separates, at 189 of 243; the same counted at every pair. | three letters | exact; known (the conjugacy theorem) |
| R4: at five letters, a context at 3,294 of the 7,038 the heap identifies and 4,719 of the 14,283 it separates; at none of the six pairs of xyxyz ~ zyzyx. | five letters | exact; known (the conjugacy theorem) |
| R5: at seven letters, a context at 64,704 of the 400,158 pairs the heap identifies. | seven letters | exact; known (the conjugacy theorem) |

Needs the standard library.

### nocollapse.py: the eleven rules and the join at a premise of 15 letters, with no collapse

The pair u = xyxyzzyzxxyzzxz, v = yzxzxxyzyyzxzyx: apart in Q6, separated by the heap. G0 is read as
P x| <tau>, P = <a> * <s> = Z3 * Z3, tau fixing a and inverting s (tau = x^3, a = x^4, s = x^3 y^3), x = a tau,
y = s a s tau, z = s^2 a s^2 tau; the difference r = u^-1 v lies in P and Q = G0 / <<r>> beside the length is the model
the eleven rules force from the pair (the group reading). The model is infinite, and no finite one can serve: in a
model finite modulo L that ties a pair of one length the heap separates, the normal closure D of s in the image of P is perfect and
holds x y^-1, so over the eleven rules a model with the letters apart modulo L has a nonabelian simple section, and with
the join (L of infinite order: the model keeps the length, by the transfer to <L>; L of finite order: a heap or the
letters tied) D has no involution, so it has odd order, is solvable (Feit and Thompson) and is trivial. The checks are
the hypotheses of the small cancellation argument over the free product; the argument itself, that Q holds the join and
keeps the letters apart, is by hand.

| claim | bound | how |
|---|---|---|
| S1: the map from (Z3 * Z3 * Z3) x\| S3 (`cosets.py`) to P x\| <tau> agrees with the letters read in P x\| <tau>, and the clauses and x^6 = 1 hold there. | words of 1 to 7 letters | exact |
| S2: u and v have 15 letters, are apart in Q6 and separated by the heap; r lies in P, exponent sums 0 (a) and 2 (s) modulo three; cyclically reduced it has rho = 50 syllables. | the pair | exact |
| S3: r is no proper power; r, r^-1, tau(r), tau(r)^-1 are four distinct cyclic words. | the pair | exact |
| S4: the longest common run of whole syllables at two distinct places of the four is L = 6, read off the runs of each length. The longest piece over the 400 members of the symmetrized set R* of r and tau(r) (each cyclic permutation, and each with one syllable split between its ends) is mu = 8, and L <= mu. rho = 50 > 6 mu = 48: R* is C'*(lambda) over the free product for every lambda > mu / rho, below 1/6. | the pair | exact; argument (the bound the proof needs) |
| S5: x y^-1 = a s^2 a^2 s^2 has 4 syllables, fewer than rho - 3 mu = 26, which a nontrivial element of <<r, tau(r)>> reaches by Greendlinger's lemma: x and y apart in Q. | the pair | exact; known (Greendlinger's lemma over free products) |
| S6: putting a string c of 2 or 4 letters in front of both words or behind them gives a relator among the same four cyclic words, so the same model, at every odd length from 15 on. | 180 pairs | exact |
| S7: pairs that collapse fail the hypotheses, and the bound is read strictly. The relators of the six pairs of length five that collapse have 20 syllables, are two cyclic words, not four, and fail rho > 6 mu; zzyzzxy ~ xzyxxzx, seven letters, at which the eleven rules derive a collapse, meets the conditions of S2 and S3 and fails the bound alone (rho = 22, mu = 9); the pair xyxzxzxyyxzxyzzxy ~ xzzxzxxzyxyyxyxzx of 17 letters meets them and has rho = 54 = 6 mu, so it fails the bound. | four pairs | exact; computed (the collapse at seven letters) |
| Q holds the join: unique square roots in the part of even length, unique cube roots at one odd length; Q_P hyperbolic, its torsion conjugate into <a> and <s>, the centralizer of an element of infinite order infinite cyclic; the elements tau fixes are the powers of a (a shortest word over the double coset of a, read against the faces of a reduced diagram), every involution is conjugate to tau (two faces with disjoint exterior arcs); both read Greendlinger's lemma in its curvature form, the faces with one exterior arc having a sum of 4 - i at least 6 (Euler's formula over a (3, 7)-diagram), and need rho > 6 mu alone. | the model | argument; known (Lyndon and Schupp, Coulon and Gruber, Bridson and Haefliger) |

Needs the standard library.

### layout.py: the tetrahedral assembly as a layout of the tree of the amalgam

G0 = S3 *_{Z2} Z6 (the group of Q6 modulo L) acts on the tree of the amalgam: the cosets of S3, the TriStars, and of
<x>, the hosts, joined by the cosets of <x^3>; a TriStar stands on three hosts and three TriStars meet at each host. A
subgroup acting freely on the tree is the stabilizer of a point of a G0-set on which S3 and <x> act freely, and it is
normal exactly when that G0-set is regular. Premises act through a normal subgroup (the group reading), so a layout
whose subgroup is not normal is data and not ties. The letters act on the 24 points as x, y = Z x Z and z = Y x Y,
with Y, Z the transpositions that fix y and z; the six clauses and x^6 = 1 are checked there.

| claim | bound | how |
|---|---|---|
| T1: of the G0-sets on which S3 and <x> act freely with the incidence of the tetrahedral assembly (four TriStars, four hosts, TriStar t on the hosts other than t), every one is transitive and none is regular: no subgroup acting freely on the tree with this quotient is normal. The 4096 cases are every such G0-set up to isomorphism (right multiplication inside a TriStar orders its edges; then a cyclic order and two points at each host fix x). | 4096 actions on 24 points | exact |
| T2: the same test on a regular action, the regular action of S3 x Z3 on itself (x read as (X, 1)) passes the test. | one action | exact |
| T3: the words [a b e], [a d f], [c d e], [c b f], read with the order of the places as the cyclic order of the loads at each centre, each load an edge joining the two centres it is written at (a line of Fig. 2, no leg), have four faces of three such edges each (Euler characteristic 2, a sphere), and the loads around the faces are those of the pairs on the hosts 1 to 4 of Fig. 2. | the four words | exact |
| T4: the other orientation, the listing (a, b, e), (a, f, d), (e, c, d), (b, c, f) read the same way has faces of 4 and 8 darts (a torus); 2 of its 16 reversals give the sphere. | 16 orientations | exact |
| T5: the layout written as ties. A tie writes u v^-1 of even length (the group reading), so ties can write the elements of even length of the layout's subgroup; with them as relators beside those of G0, every one of the 4096 gives a group of order 2 modulo L with x = y = z: the letters tied. With the elements of length 0 mod 6 alone, order 6 with the letters equal at 4088 and order 18 with the letters apart at 8. | 4096 coset enumerations, each certified | exact |

Needs the standard library.

### apart.py: the apartness beside the congruence, and a word passing x that is no power of x

The lines of `lean/results/Apart.lean` read in the group of Q6: the seed x # y and the duals of the pulls in front and
behind, of the carry and of the meet (u # v gives [a b u] # [a b v] and [u a b] # [v a b]; [a u c] # [a v c] gives
u # v; a # b and a ~ c give b # c). A pair is two classes of Q6 of one length, unordered. G is the group of Q6,
(H x| S3) x Z with H = Z3 * Z3 * Z3 (as in `cosets.py`), and G0 = G/<L> the amalgam S3 *_C Z6, C = <x^3>, where
conjugacy is decided on cyclically reduced forms. That each line keeps the conjugacy class of u v^-1 or of its inverse,
and that every pair in the class of x y^-1 is reached, are by hand; the checks test both at every pair they reach.
`lean/results/ApartCollapse.lean` compiles each derivation of `Apart.lean` taken back into a collapse derivation.

| claim | bound | how |
|---|---|---|
| A1: in G the cube clauses b a^3 = a^3 tau_a(b) hold and L = a^6 is one element, central; Q6 has 3, 27, 207, 1551 classes at the lengths 1, 3, 5, 7. Two words of one length have one value in G exactly when they have one image in the amalgam. | words to 7 letters; pairs to 5 | exact |
| A2: the closure of the lines from x # y, every pair on the way of at most 9 letters, reaches 3, 81, 1,092 and 11,808 pairs at the lengths 1, 3, 5, 7: a lower bound for what the lines derive. | 9 letters | exact |
| A3: the six ratios a b^-1 of two letters are conjugate to x y^-1 in G0, and every pair reached in A2 of at most 7 letters has its ratio in that class. The pairs of one length in the class number 3, 81, 1,092 at the lengths 1, 3, 5 (11,808 at 7 with `--full`): the reach of A2, so A2 is exact there. | lengths 1 to 5 (7 by hand) | exact; known (Magnus, Karrass and Solitar, Thm 4.6) |
| A4: the six closed theorems of `Apart.lean` (the five other ordered pairs of letters, and x z^4 # z^3 x z) are in the class. (xxx, yyy), which has a collapse form over the eleven rules (`collapse.py` C1, C2), is not: x^3 y^-3 is elliptic in G0 and of order three in G. | the six and one pair | exact |
| A5: the model P = G *_<x> (<x> x <s>), s of length 0; its words are its elements of odd length, the product of three their product. A = x s has length 1, A x = x A, and y A^3, A^3 z are apart; in G the positive words to 9 letters that commute with x are 5 classes, each an odd power of x, where y A^3 ~ A^3 z holds. The join in P, read as the two cancellations: the cube map is one to one on the 10,276 values of odd length, the square map on the 2,853 of even length, of the positive words over x, y, z, A to 7 and 6 letters. That the join holds at every length is by hand (unique roots in P, by the tree of the amalgam). | words to 7 and 9 letters | exact; argument (the join at every length) |
| A6: the 24 words of three letters other than a cube, in the amalgam G0: their normal forms have 4 to 7 syllables, 12 of them cyclically reduced as written, and each is conjugate to a cyclically reduced one of 4 or 6 syllables, so it acts on the tree of the amalgam as a translation and has infinite order. | the 24 words | exact; known (Serre, Trees, I.6.4) |

Needs the standard library.

### cycle.py: the cycle, the residues, the rotation, the half twists, the shadows and the rotation systems of a layout

The article's statements on the cycle, the residues and the shadows, and on what a layout carries, read in (H x| S3) x Z, the letter a read as (s_a^-1, tau_a, 1), in
which the group of Q6 embeds, as in `apart.py`; two strings are equal in Q6 exactly when they have one value there. The
heap reads a string as its length and the product of the tau_a. s_m is a -> a^m, the rotation r is x -> y -> z -> x,
realized by the turn R' = x^3 z^3, and by R = x^3 y^3 in the other sense. The layouts of Y7 are those of `layout.py`
T1.

| claim | bound | how |
|---|---|---|
| Y1: b x^3 z^3 = x^3 z^3 r(b) at each letter b, (x^3 z^3)^3 = x^18 = L^3, and x^3 z^3 is no power of L: conjugation by x^3 z^3 is r, of order three modulo L. | the three letters | exact |
| Y2: s_5 is one to one, s_3 ties exactly the pairs the heap identifies, and the rotation keeps the view of Q6 and that of the heap. | pairs of one length to 5 letters | exact |
| Y3: s_(m+6)(w) = s_m(w) L^\|w\| at m = 1, 3, 5. | strings to 4 letters | exact |
| Y4: the shadows, pairs of classes of Q6 that s_3 ties, number 108 at the length 3 and 7,038 at 5 (of 351 and 21,321 pairs); (xx, yy), the six folds (b a, a tau_a(b)) and the braid relation (xyx, yxy) are shadows. | lengths 3 and 5 | exact |
| Y5: the half twists: (a^3 L^j)^2 = L^(2j+1), (R L^j)^3 = (R' L^j)^3 = L^(3j+3); a^(9n) = a^3 L^((3n-1)/2) and s_n(R) = R L^(n-1) at odd n; d = x^3 y^3 x^3 = z^9; R a^9 = r(a)^9 R; R x^3 = z^9, R y^3 = x^9, R z^3 = y^9. | j to 4, n to 7 | exact |
| Y6: every power of a letter maps to 1 or tau_a in S3, R and R' to 3-cycles; no power (x R)^k is a power of L. | k to 36 | exact |
| Y7: on the 4096 tetrahedral layouts the host orders read along x are one at each host; 128 actions have Gamma in G0+, and there the TriStar orders read along X Y are one per colour of the points; their Petrie pairs have genera {0, 1} 2 times, {1, 1} 6, {1, 2} 40, {2, 2} 80, and are the 256 rotation systems of the cube graph, each once. | the 4096 actions | exact |
| Y8: the genus over all rotation systems: cube graph 0 to 2 (2, 54, 200), hexagonal prism 0 to 3, Heawood 1 to 4, Pappus 1 to 5; the Gray graph cubic, bipartite, of girth 8, with a rotation system of one face (genus 14, a written certificate); the graphs of the tetrahedron and of the dodecahedron not bipartite. | all 2^V rotation systems, V to 18 | exact |

Needs the standard library.

### m882.py: the models of 882 elements, and mirror cancellation at length five

G0 = (Z3 * Z3 * Z3) x| S3 is the group of Q6 modulo L (`cosets.py`); F4, the kernel of G0 onto Z3 x S3, is free with
the basis u1..u4 of `layers.py`, and M = F4/[F4, F4] = Z^4 is read by Reidemeister-Schreier. E(7) = G0/[F4, F4]F4^7
has the layer M/7M = F7^4. c = x^2 is the host step, phi the automorphism a -> a^-1. A model of 882 elements is
G0/N, N the preimage of an eigenspace of c, read beside the length. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| N1: 1 + c + c^2 = 0 on M; over F7 the eigenspaces of c for 2 and 4 have 49 elements each. | the matrices | exact |
| N2: of the 2850 planes of M/7M exactly two are kept by the conjugations by x, y and z (the normal subgroups of order 49 of E(7) in its layer), the two eigenspaces; phi exchanges them. | every plane | exact |
| N3: for each eigenspace, G0 modulo its preimage has order 882 = 18 * 49, its layer abelian of order 49 and exponent 7; the three letters have three values, so they are apart beside the length. | coset enumeration, certified | exact |
| N4: in the model of 2, xxxxy and yzxxz are apart and their mirrors yxxxx and zxxzy equal; in the model of 4 the reverse. In each model s_5 ties the apart pair and separates the equal one. | the two pairs | exact |
| N5: for every string r of length 2 and 4, in each model r u ~ r v holds where u ~ v does, and the mirrors with rev(r) behind are apart where the mirrors of u, v are. | 90 strings | exact |

Needs the standard library.

### w343.py: the Coxeter diagram at a leg, its closings, and W[3,4,3]

G0 is presented by the six cube clauses and x^6, and G0 x| <phi> by these, f^2 and (f a)^2 at each letter, f standing
for phi. At the host of x, b = x^3, the arms a_j = x^(2j) y^3 x^(-2j), c = x^2; r1 = x^3, r2 = y^3, r3 = x^4 f,
r4 = f. G0[m] is G0 modulo (a0 a1)^m, and W[3,m,3] the Coxeter group r1 -3- r2 -m- r3 -3- r4. Models: their statements
are facts of those models.

| claim | bound | how |
|---|---|---|
| W1: in G0, b has bond 3 with each arm, two arms no finite bond; c fixes b and turns the arms; (r2 r3)^2 = z^-2 x^2. | powers to 18 | exact |
| W2: G0 x| <phi> modulo (r2 r3)^m has order 36, 120, 1152 at m = 2, 3, 4, the orders of W[3,m,3], and the image of G0 has order 18, 120, 576; xx w ~ zz w and xx zzzz xx w ~ zz xxxxxx w give the images at m = 2 and 4; at m = 3 the image of G0 in S5 x Z6 has 360 elements, so the kernel has elements of length 2 modulo 6 and no congruence of one length gives S5. | coset enumeration, certified | exact |
| W3: G0[2] has order 576, the letters apart; b and the arms generate W(D4), of order 192, b the centre node; G0[2] = W(D4) x| <c>, c an outer automorphism of W(D4) (the triality); the centre of G0[2] has order 2. | coset enumeration, certified | exact |
| W4: G0[2] x| <phi> has order 1152; b, a0, c phi, phi hold the relations of [3,4,3], (a0 c phi)^4 = 1 among them, and generate it; W[3,4,3] has order 1152, so they are its Coxeter generators. | coset enumeration, certified | exact |

Needs the standard library.

### bondtwo.py: the closings of the layouts of small trees, and the bond 2 in G0[2] at distance six

A layout of a tree puts a reflection g q^3 g* at each node, bond 3 on the edges and no finite bond off them (as in
`reflections.py` R3); up to G0 its first two nodes are x^3 and y^3, which no element of G0 but 1 fixes together. The
closing of a layout is G0 modulo (r s)^2 at the nodes not joined; the colour of a reflection is its image in S3.
G0[2] is that of `w343.py`. Models: their statements are facts of those models.

| claim | bound | how |
|---|---|---|
| B1: A3, A4, D4, A5, D5 have 4, 16, 8, 64, 32 layouts up to G0. | the five trees | exact |
| B2: A3: the closing is G0[2], of order 576, at the 2 layouts whose ends have one colour, and Z3 x S5, of order 360, at the 2 of two colours, which (yyy xx zzz xxxx)^2 w ~ L^4 w alone gives; in G0[2] the ends of a layout of two colours have bond 3, and in Z3 x S5 those of a layout of one colour do. | coset enumeration, certified | exact |
| B3: A4: the closing is Z3 x S5 at exactly 2 of the 16 layouts, one layout in its two directions, exchanged by reversal and by phi, its ends of one colour; at the other 14 it is Z6, the letters identified. In G0[2] the two ends of each of the 2 have bond 2. | coset enumeration, certified | exact |
| B4: D4: the closing is G0[2] at the layouts whose outer nodes have one colour, Z6 at the others; A5 and D5: Z6 at every layout. | coset enumeration, certified | exact |

Z3 x S5 is recognized by its order 360, a centre of order 3, a quotient by the centre with no centre and a perfect
derived subgroup of order 60. Needs the standard library.

### levels.py: the levels at the load lengths 1 to 9, the endomorphisms modulo L, and the merge

G is the group of Q6 and G0 = G/<L> (`cosets.py`). A level is a substitution of strings at which the six cube clauses
hold, here read in G with X^6 = Y^6 = Z^6, counted as a map (its loads read as elements of G); iota_h is the conjugation
by h, s_m the scale map, phi the automorphism g_a -> g_a^-1 and s3 the endomorphism g_a -> g_a^3 of G0.

| claim | bound | how |
|---|---|---|
| L1: 6, 6, 6, 42, 186 non-constant levels at the load lengths 1, 3, 5, 7, 9, none at 2, 4, 6, 8; the constant ones are the values of the strings of the length. | every pair of values with one sixth power | exact |
| L2: each non-constant level is iota_h s_m at its load length m, h read off the frames of its three cubes; the reduction is iota_h, iota_h phi or iota_h s3 by m modulo 6. | the levels of L1 | exact |
| L3: modulo L every endomorphism of G0 is the reduction of a level of odd load length, except the constants at a w with lambda(w) even, which come from constant levels of even load length (xx, xxxxxx) alone: a -> p a^r q (p, q strings for h and h^-1) is a level reducing to iota_h psi_r, and the constant level at a string of frame w reduces to the constant at w. | h and w in the ball of radius 3 | exact |
| L4: the merge (xxz, yyx, zzy) is not an endomorphism, even modulo L: all six clauses fail in G0, and xxz has infinite order there. | the six clauses | exact |

Needs the standard library.

### endballs.py: the endomorphisms of G0 and of G, by exhaustion on balls

Every triple (X, Y, Z) with X and Y in a ball
at which the relators hold (Z forced by the clause at the pivot x) is a constant or is identified, with h read off its
cubes. Notation as in `levels.py`.

| claim | bound | how |
|---|---|---|
| B1: in G0 (ball of radius 7, 60,858 elements, 906 with X^6 = 1): 3,000 homomorphisms, the 906 constant ones and 2,094 others, 762 iota_h, 762 iota_h phi, 570 iota_h s3. | the ball | exact |
| B2: in G (ball of radius 5, 4,087 elements): 4,651 homomorphisms, the 4,087 constant ones and 564 others, each iota_h s_m, by m: 6 at -5, 90 at -3, 186 at -1, 186 at 1, 90 at 3, 6 at 5. | the ball | exact |

Needs the standard library.

### twelvecubes.py: the cover E, the twelve cubes, the congruence of five letters, and the cube congruence along the host step

F4 and its basis u1..u4 as in `m882.py`, an element of F4 written in the basis by Reidemeister-Schreier and checked by
evaluating it back; the 18 elements (a_x^k, s) are a transversal of F4 in G0. t = xxxyyy, c = xx. Lambda^2 M =
[F4, F4]/gamma_3(F4) = Z^6, read by the Magnus coefficients. The commutation closure: a relator, cyclically permuted and
with a letter cancelled against its inverse across letters that commute with it by commutators already derived, that
ends as the commutator of two basis letters derives it, with its 18 conjugates; the six pairs give [F4, F4].

| claim | bound | how |
|---|---|---|
| T1: the cyclically reduced words of at most six syllables in t and c with image in <t> or <c> are 22 classes up to cyclic permutation; without the four of one syllable (cube 1) and the six of image 0 they are the twelve, four of four syllables and eight of six. | the words | exact |
| T2: the twelve cubes and their conjugates lie in [F4, F4]. | 18 conjugates each | exact |
| T3: their normal closure in G0 is [F4, F4]: the commutation closure derives the six commutators of the basis. | the closure | exact |
| T4: (zxxxz)^-1 yzxzy lies in [F4, F4] and its normal closure is [F4, F4]. | the closure | exact |
| T5: modulo gamma_3 the twelve cubes span Lambda^2 M = Z^6, of rank six. | determinant 1 | exact |
| T6: (c v)^3 lies in [F4, F4] for v in F4, so the rule holds on every G0/N between [F4, F4] and F4; at v = u1, (xxyyyyxx)^3 and x^24 differ in G0 and agree modulo [F4, F4]; so do (xxyy)^3 x and x^13 (the cube of xxyy, off the diagonals), though yy is not in F4. | v of length at most 2 | exact |
| T7: modulo gamma_3 the normal closure of the instances is the part of Lambda^2 M fixed by c, of rank four: each image is fixed, and they span a saturated lattice of rank four. | v of length at most 2, 18 conjugates | exact |
| T8: the cubes of all of G0^+ give N54: G0 modulo (tc)^3 has order 54, and its elements of even length have cube 1. | coset enumeration, certified | exact |

Needs the standard library.

### psl.py: the quotients G0^+/N_m: PSL(2, 7), the infinite one at 5, PSL(2, 13), and the Lehmer numbers to 113

G0^+/N_m = <t, c | t^3, c^3, (tc)^m, (t^-1 c)^m> (g_x^3 inverts t and fixes c). A pair of matrices of SL(2, F_q) with
traces -1, -1, a, 1 - a is checked on the four relators projectively. u_n are the Lehmer numbers of
(sqrt 5 +- sqrt -3)/2, computed in Q(sqrt 5, sqrt -3); a primitive divisor of u_p divides none of -15, u_1, ..., u_(p-1).

| claim | bound | how |
|---|---|---|
| Q1: g_x^3 t g_x^-3 = t^-1 and g_x^3 c g_x^-3 = c in G0. | the two words | exact |
| Q2: 4 \| m: a pair over F_7 (traces 4, 4) holds the relators at 4 and generates PSL(2, 7), of order 168. | the group | exact |
| Q3: m = 5 is infinite: a pair over F_5 acts on the six points of the projective line; the stabilizer of a point has 7 Schreier generators and relators of rank 6, so a free abelian quotient. | Reidemeister-Schreier | exact |
| Q4: m = 7: u_7 = -13, and a pair over F_13 (traces 1/2, 1/2) holds the relators and generates PSL(2, 13), of order 1092. | the group | exact |
| Q5: every prime 11 <= p <= 113: u_p has primitive divisors, each 1 or -1 modulo p, and at each q a pair over F_q with traces 1/2, 1/2 holds t^3, c^3, (tc)^p, (t^-1 c)^p and does not commute modulo +-1. | 26 primes, 42 divisors | exact |

Factoring by trial division, Pollard's rho and the Miller-Rabin test at the first twelve primes (exact below
3.3 * 10^24; u_113 is below 10^17). Needs the standard library.

### closure.c: the closure through seventeen letters, the pairs of five letters, the frames of three

The words reading of `collapse.py` in C, which reaches seventeen letters: the eleven rules and the join on the words of odd length,
from a premise, applied until nothing new is tied or the goal is; without the join, the eleven rules. It is run by
hand, not by `run.py`: build it with `cc -O2 -o closure tests/closure.c`, then run `./closure` (about 1.5 GB of memory
and two minutes), `./closure sweep` or `./closure mirror` (two minutes each), `./closure frames` (fifteen minutes; `./closure frames join` adds the join at the 64 left, under a minute more),
`./closure eleven` (seven minutes), `./closure six` (twenty seconds), or `./closure LMAX U V` for another bound or premise. The pairs of five letters are decided one per class under the
relabellings, the exchange of the two words and reading backwards, which leave the rules unchanged, at the least pair
of the class, and counted with their classes; the six pairs of xyxyz ~ zyzyx and its reverse are one class there, and
two premises under the relabellings alone.

| claim | bound | how |
|---|---|---|
| From xyxyz ~ zyzyx and from zyxyx ~ xyzyz the closure ends with x and y apart, its classes at the lengths 1, 3, ..., 17 numbering 3, 27, 204, 1446, 10098, 69885, 481911, 3317457, 22826403. | words to 17 letters | exact |
| sweep: of the 21,321 pairs of distinct elements of Q6 of five letters the heap separates 14,283; the collapse x ~ y is derived from 14,277 of them, from 13,812 over the eleven rules within 11 letters, and not from six, the class of xyxyz ~ zyzyx. | words to 11 letters over the eleven rules, to 17 with the join | exact |
| mirror: the step that rev(u) ~ rev(v) gives u ~ v is derived at 21,315 of the 21,321 pairs, at 21,135 over the eleven rules, and not at the six of the class of xyxyz ~ zyzyx. | the same | exact |
| eleven: at the seven classes of pairs of five letters where the coset enumerations of `collapse.py` find no model (C6), the eleven rules alone derive x ~ y from xyxzy ~ yzyxz (12 pairs) within 13 letters and from xyxxy ~ yxyyx (6) within 17, and not from the other five classes (27 pairs) within 17 letters, two of which hold in the model in A7 of C6: with the sweep, 13,830 pairs collapse over the eleven rules, and 15 are open. | words to 17 letters | exact |
| six: the second stage of the collapse at the six pairs. From zyzyx ~ xyxyz with U ~ W, U = x^6 yyzzxxzzx and W = xzzxxzzxzzxxzzz, and from zyxyx ~ xyzyz with U = x^6 yxzzxxzzy and W = xxyxxyyxxyzzxxx (the palindrome pair that the join gives from [U y U] ~ [W y W]), the eleven rules derive x ~ y; from the premise alone they do not, with the join either. The first stage, [U y U] ~ [W y W] from the premise by two conjugates in the group, is not read here; lean/results/Collapse5.lean compiles it. | words to 15 letters | exact |
| frames: of the 619 frames of three words of three letters (as in `frames3.py`), 6 are solutions and 122 have two equal words, five of them the solutions (u, u, u); at the other 496, over the eleven rules with the six exchanges in front of every word, the letters are tied at 309, the three words at 26, the frame is conjugate to the cubes (p u_a ~ a^3 p, with a letter behind when p has odd length) at 97, and none of these at 64. frames join: at those 64, the eleven rules and the join tie the letters at 3, the three words at 1 (xxy, xyz, yzz) and make the frame conjugate to the cubes at 9, within 13 letters at 11 of the 13. | words to 15 letters | exact |

A derivation found is a chain of the rules; a pair not derived within the bound is not refuted. Needs a C compiler.

## Sources

The known results the checks name:

- Deligne, Les immeubles des groupes de tresses generalises, Invent. Math. 17 (1972) 273-302,
  https://doi.org/10.1007/BF01406236, and Saito, Growth functions for Artin monoids, Proc. Japan Acad. Ser. A 85
  (2009) 84-88, https://doi.org/10.3792/pjaa.85.84: the growth series of `classes.py` K8.
- Kassel and Turaev, Braid groups, Graduate Texts in Mathematics 247 (2008),
  https://doi.org/10.1007/978-0-387-68548-9: the kernel of B3 -> SL2(Z), which makes the matrices of `classes.py` K11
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
- Lyndon and Schupp, Combinatorial group theory (1977; reprinted 2001), https://doi.org/10.1007/978-3-642-61896-3,
  Chapter V, Theorem 9.3: Greendlinger's lemma over free products, and the curvature formula of Chapter V, in
  `nocollapse.py`.
- Gruber, Infinitely presented C(6)-groups are SQ-universal, J. London Math. Soc. 92 (2015) 178-201,
  https://doi.org/10.1112/jlms/jdv022, Lemma 3.8: a reduced diagram for every closed path over a C'*(1/6) presentation
  over a free product, its faces of one factor with no interior edge, in `nocollapse.py`.
- Coulon and Gruber, Small cancellation theory over Burnside groups, Adv. Math. 353 (2019) 722-775,
  https://doi.org/10.1016/j.aim.2019.05.029, numbered as in arXiv:1705.09651v3: section 5.2.1 (reduced diagrams over
  C'*(1/6) are (3, 7)-diagrams, and their arcs), Theorem 5.9 (hyperbolicity), Proposition
  5.32 (the elliptic elements), Corollary 5.33 (torsion), Corollary 5.35 (virtually cyclic subgroups), for C'*(1/6)
  presentations over free products, cylinder-free by their Remark 5.5 when no factor has even torsion, in
  `nocollapse.py`.
- Bridson and Haefliger, Metric spaces of non-positive curvature (1999), https://doi.org/10.1007/978-3-662-12494-9,
  III.Gamma Corollary 3.10: in a hyperbolic group the centralizer of an element of infinite order is virtually cyclic, in
  `nocollapse.py`.
- Feit and Thompson, Solvability of groups of odd order, Pacific J. Math. 13 (1963) 775-1029,
  https://doi.org/10.2140/pjm.1963.13.775: the perfect kernel of `nocollapse.py`.
- Serre, Trees (1980), https://doi.org/10.1007/978-3-642-61856-7: an element of a free product has finite order exactly
  when it is conjugate into a factor, in `initial.py` and `reflections.py`; the tree of an amalgam (Chapter I,
  Section 4), in `layout.py` and `apart.py`.
- Magnus, Karrass and Solitar, Combinatorial group theory (1966), Chapters 2 and 5: the Reidemeister-Schreier
  rewriting, the Magnus expansion and the lower central series of a free group, whose quotient gamma_2/gamma_3 is free
  abelian on the commutators of a basis, in `twelvecubes.py` and `psl.py`.
- Bilu, Hanrot and Voutier, Existence of primitive divisors of Lucas and Lehmer numbers, J. reine angew. Math. 539
  (2001) 75-122, https://doi.org/10.1515/crll.2001.080: the Lehmer numbers and their primitive divisors, in `psl.py`.
- The finite subgroups of the unit quaternions are cyclic, binary dihedral, 2T, 2O or 2I (classical), in `initial.py`.

## The tools

| file | what |
|---|---|
| `cosets.py` | Coset enumeration on any number of generators (Todd-Coxeter in the HLT order, coincidences by union-find), optionally stopped at a number of cosets with the entries it has defined kept; the certificate of a complete table; and the group of Q6, (Z3 * Z3 * Z3) x\| S3 beside the count, a letter a sent to (g_a, s_a). Used by `lengths.py`, `layers.py`, `reflections.py`, `joinmodels.py`, `collapse.py`, `initial.py`, `frames3.py`, `finality.py`, `nocollapse.py`, `m882.py`, `w343.py`, `bondtwo.py`, `levels.py`, `endballs.py`, `twelvecubes.py` and `psl.py`; `halves.py`, `frames3.py` and `finality.py` also read the two readings of the check `collapse.py`. |
| `run.py` | The runner. |
