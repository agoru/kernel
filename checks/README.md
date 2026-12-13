# checks: the exact checks of the kernel

The test suite the article cites. Each check recomputes its claims from the relations alone. None reads another check's
output. The checks are fixtures: Python, read by no Lean file. A statement that rests on a check is marked as the check
marks it:

- [exact]: computed whole in a free model or a finite model, to the bound given;
- [model]: read in one named model (the screw model, the integer matrices, a coset table, the six-point model);
- [arithmetic]: a computation on the numbers named;
- [argument]: an argument by hand that a computation illustrates;
- [classical]: recalled, not computed here (the source named).

A separation ("two classes", "not tied") is a fact about the model it is read in, never a step of the kernel.

The checks name the statements of the article by their labels; the last table of `lean/DECLARATIONS.md` gives the
number of each in the article.

Every script needs Python 3.13 and its standard library, nothing else.

## How to run

From the folder above this one:

| what | command |
|---|---|
| every check | `python3 checks/run.py` |
| some checks | `python3 checks/run.py hyper.py tn.py` |
| one check by hand | `python3 -I checks/<check>.py` |
| `shell.py` to count 13 (run by hand) | `python3 -I checks/shell.py --full` |
| the mutants | `python3 checks/mutants.py` |

`run.py` runs each check as `python3 -I <check>` from this folder. A check passes only when it exits with 0 and its
last line is exactly `ALL True`. Every `.py` file here must be a check, the library or a tool; a `.py` file that is
none of these fails the run.

`mutants.py` holds 46 mutants, at least one for each check and one for the library. Each mutant changes one expected
value or one relation, runs the check on a copy of the folder, and requires the check to end with `ALL False` and a
nonzero exit: the check's own comparison must fail, not an exception. `mutants.py` ends with `ALL True` when every
mutant is caught.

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
- **Shadows.** Every closing to the neutral is a shadow: x^n = 1, the lap or its square tied to 1, b = 0 in
  x^a ~ lap^b, and the unit form. Each is a model in which a row is tied to nothing, and it is read here only as a
  model. The rows below that use one are marked "shadow".
- **Group orders.** An order computed by coset enumeration (`toddcoxeter.py`) has two parts. The enumeration's upper
  bound is the standard property of HLT with coincidence handling. The certificate's lower bound comes from a checked
  table with a regular action. The certificate alone gives only the lower bound.

## The checks

### flat.py: the flat shell (n = 6)

| claim | bound | mark |
|---|---|---|
| (A) The screw model has its centres stated: x about (0,0), y about (-2,0), z about (-2,2). The centre tie holds as one screw. The lap and x^6, y^6, z^6 are one vertical translation by 6. | - | model |
| The screw model's images at each count are 3m(m+1)+1 at count 2m and 3m^2 at count 2m-1 (a cone). | counts 1 to 11 | model |
| The integer matrices of the words number 2^(n+1)-1 at each count. Distinct matrices bound the classes of M from below; the exact counts of M are in `classes.py` K2s and `hyper.py` H1. | counts 1 to 11 | model |
| (B) The closing by a neutral, in the Heisenberg group over Z[w] extended by the sixth turns: the lap is a nonzero central translation, of infinite order. | - | model; shadow |
| (C) M with sss ~ bsa (xxx ~ zxy, yyy ~ xyz, zzz ~ yzx) has as many classes as the screw model has images. | counts 1 to 11 | exact |
| The sixth powers tied to the lap alone give 124 classes at count 6, against 37. | count 6 | exact |

Needs the standard library.

### meet.py: the spherical shells closed two ways, n = 2..5

| claim | bound | mark |
|---|---|---|
| x^n ~ lap gives orders 12, 24, 48, 120. The lap has order 2 and is the one involution. | whole groups | exact |
| Their element-order profiles are those of the binary dihedral, tetrahedral, octahedral and icosahedral groups. The order and one involution alone do not name these groups; the profiles do, up to the identification. | whole groups | exact; classical (the identification) |
| x^n = 1 gives orders 6, 24, 96, 600, the lap of order 1, 2, 4, 10, and 3, 1, 7, 1 involutions. | whole groups | exact; shadow |
| At n = 3 this is the binary tetrahedral profile. At n = 5 no element has order above 30. | whole groups | exact; shadow |
| So the group of order 600 with one involution is no finite subgroup of SU(2). Binary at n = 3 alone rests on these counts, not on the order. | - | classical (the finite subgroups of SU(2)) |
| Modulo the square of the lap: 6, 24, 48, 120, with 3, 1, 7, 1 involutions, and the binary profiles at n = 3, 5. | whole groups | exact; shadow |
| Modulo the lap, both closings give one profile: 6, 12, 24, 60, that of D3, A4, S4, A5. | whole groups | exact; shadow; classical (the identification) |

Needs `toddcoxeter.py`.

### sl23.py: <a, b | aba = bab, a^3>

| claim | bound | mark |
|---|---|---|
| The group has 24 elements. | whole group | exact (its own coset enumeration); shadow (a^3 = 1) |
| In SL2(F3), every pair A != B with ABA = BAB and A^3 = 1 generates all 24. The same holds in the 24 Hurwitz units. | all pairs | exact; shadow |
| The controls at a^4 and a^5: 96 and 600. | whole groups | exact; shadow |

Needs the standard library.

### actdual.py: prop:actdual

| claim | bound | mark |
|---|---|---|
| On the words of the act, the centre tie has 2^(n+1)-1 classes. | 1, 3, 5, 7 letters, every word | exact |
| The frame's duality D, and D after the turn once or twice, are involutions and send every class onto a class. | 1, 3, 5, 7 letters, every word | exact |

Needs the standard library.

### insert3.py: lem:insert

| claim | bound | mark |
|---|---|---|
| Inserting a leg into a normal form of M (the centre in front): all moves agree, every string has its normal form, there are 2^(n+1)-1 values, and the insertion is injective. | strings of 1 to 11 generators (the argument sets the bound; 11 by default) | exact |

Needs the standard library.

### hyper.py: the closings x^(6m) ~ lap^m

| claim | bound | mark |
|---|---|---|
| In M, y^6 (xyz)^2 ~ lap^2, with its two turns. M has 8191 = 2^13-1 classes at count 12, and the lap^2 class has 23823 writings (both compared). | count 12, every row | exact |
| y^6 and (xyz)^2 lie in two classes. The flat shape s^3 (b s a) ~ lap holds. | count 6 | exact |
| x^(6m) ~ lap^m keeps the count, against x^n ~ lap. | m = 1..6 | arithmetic |
| With x^6 ~ lap, x^12 ~ lap^2. | count 12 | exact |
| With (xyz)^2 ~ y^6, y^12 ~ lap^2 by an explicit chain: the closing at the seventh place, then a chain of 26 moves of M (found breadth first, compared). With its two turns, x^12 ~ y^12 ~ z^12 ~ lap^2. | count 12 | exact |
| F6 (s^3 ~ b s a) gives F12 ((b s a)^2 ~ s^6) at each leg. F12 does not give F6: 3, 7, 15, 31, 63, 124 classes against 3, 7, 12, 19, 27, 37. | counts 1 to 6 | exact |
| The family F6m, s^(3m) ~ (b s a)^m, gives s^(6m) ~ lap^m at each leg. The chain is written out and checked move by move: the closing once, then s^3 (b s a) ~ lap and s lap ~ lap s in place. Nothing is read back and no normal form is used. | m = 1..6 (counts 6 to 36) | exact |
| The chain has the same form at every m. | every m | argument |

Needs the standard library.

### slopes.py: every closing x^a ~ lap^b, a = 2..5, b = 0..3

| claim | bound | mark |
|---|---|---|
| The group order is 24a\|a-6b\|/(6-a)^2. | the 16 groups whole | exact (coset enumeration) |
| The lap's order is 2\|a-6b\|/(6-a). | the 16 groups whole | exact |
| The base is 12a/(6-a), enumerated on its own, and the order is the base times the lap's order. | the 16 groups whole | exact; shadow (the lap tied to 1); classical (the base is a triangle group) |
| The slope relator mu^(a-6b) lambda^-b, with mu = x and lambda = lap x^-6, gives the same normal closure. Where (a-6b, -b) is not primitive (gcd(a, b) > 1) the filling is an orbifold filling. | the 16 groups whole | exact |
| The same values read as 4\|e\|/chi^2, 2\|e\|/chi and 2/chi, with chi = (6-a)/(6a) and \|e\| = \|a-6b\|/(6a). | the 16 groups | arithmetic |

The orders, rows a = 2..5 and columns b = 0..3 (the column b = 0 is a shadow):

| a | b = 0 | b = 1 | b = 2 | b = 3 |
|---|---|---|---|---|
| 2 | 6 | 12 | 30 | 48 |
| 3 | 24 | 24 | 72 | 120 |
| 4 | 96 | 48 | 192 | 336 |
| 5 | 600 | 120 | 840 | 1560 |

Needs `toddcoxeter.py`.

### trefoil.py: the trefoil with its boundary

| claim | bound | mark |
|---|---|---|
| T1. In the screw model, with y about Q and z about (1-w)Q (and, with x about 0 and y, z about points of coordinates in -3..3, only then): one leg conjugates each translation of count 0 to its sixth turn, and w L = L. Six legs give L back. The turn's characteristic polynomial is t^2 - t + 1. | every Q != 0 with coordinates in -3..3 (48 models) | model |
| That no fewer than six turns give L back. | - | arithmetic |
| T2. The Alexander polynomial is t^2 - t + 1, by Fox calculus on <x, y \| xyx = yxy> and on <x, y, z \| yx = xz, xz = zy>. | - | exact |
| Delta(1) = 1; Delta is symmetric and divides t^6 - 1 and no t^k - 1 with k < 6. | - | arithmetic |
| T3. The abelian invariant of x^a ~ lap^b is Z/\|a-6b\|, by the Smith form in both presentations. | a = 1..12, b = 0..3 | exact; shadow at b = 0 |
| T4. lambda = lap x^-6 has count 0. | - | arithmetic |
| The lap commutes with each leg in M. | count 7 | exact |
| In the model x = (1,1;0,1), the lap is -I, and lambda = -T^-6 = (-1,6;0,-1) commutes with x. | - | model |
| T5. The signs of chi and e: the meet at n <= 5 (S3), x^6 ~ lap (E3), x^6 = 1 (Nil; a shadow), x^(6m) ~ lap^m (H2 x R), the meet at n >= 7 (SL2~). | the rows named | arithmetic; classical (the geometries, Scott 1983) |
| At the meet \|e\| = \|chi\|. | b = 1, n = 2..12 | arithmetic |
| The count survives iff e = 0 iff a = 6b. | a = 1..24, b = 0..4 | exact (the Smith form); shadow at b = 0 |

Needs the standard library.

### tn.py: the ties T_n inside a shell

The kept form is M with x^n ~ y^n ~ z^n. The unit form is B3/<<x^n>> with the count, a shadow (x^n tied to 1), read as a model.

| claim | bound | mark |
|---|---|---|
| The kept form refines the unit form. | the bounds below | exact; shadow (the unit form) |
| With the count kept, a closed leg alone does not give cancellation. At n = 3: 13, 22, 34, 50 classes at counts 3 to 6, against 8. At n = 2: 5 classes against 3. | counts 3 to 6; count 2 | exact |
| lap xy ~ lap zx (n = 2); lap xxy ~ lap zxx and lap xyz ~ lap yzx ~ lap zxy (n = 3). The rows without the lap stay apart. | counts 8, 9 | exact |
| By rows alone, lap ~ x^6 (n = 2) and lap lap ~ x^12 (n = 3). | counts 6, 12 | exact |
| The groups of T_n, found count by count with nothing picked: 1 at 2 legs (n = 2); 4 at 3 (n = 3); 7 at 4 and 3 at 5 (n = 4); 10 at 5, 6 at 6, 6 at 7 and 3 at 9 (n = 5). None is below n legs and none is at another count to the bound, and with T_n the two forms agree at every count. | rows of 9 legs (n = 2, 3), 8 (n = 4), 10 (n = 5) | exact; shadow (the unit form) |
| T1 (x^(n-1) y ~ z x^(n-1) and its turns) and T2 (the three cyclic rows of n legs) hold in the unit form and not in the kept form. | n = 2..5, to the bounds above | exact |
| T1 is all of T at n = 2. T1 and T2 together, and neither alone, are all of T at n = 3. They are not all of T at n = 4, 5. | the bounds above | exact |

Needs `toddcoxeter.py`.

### classes.py: the claims with no other script

Terms are encoded as shape and leaf code; a union-find runs over every term of a count. Strings of M are handled the
same way.

| label | claim | bound | mark |
|---|---|---|---|
| K1 `comp:etie-free` | The positive tie's classes are the fibres of the string. | terms, 1, 3, 5, 7 letters | exact |
| K2 `comp:free` | The centre tie's classes are the fibres of the reading into M: 3, 15, 63, 255, 1023. | terms, 1, 3, 5, 7, 9 letters | exact |
| K2s `lem:strings` | At the centre tie, the classes on the terms are those of the strings with front pairs at places (2i-1, 2i) and back pairs at (2i, 2i+1). | terms, 1, 3, 5, 7 letters | exact |
| K2s | On the strings alone: 2^(n+1)-1 classes, the fibres of M. | strings of odd count, 1, 3, ..., 13 letters | exact |
| K3 `comp:count3` | 15 classes: three of five (the meet classes) and twelve of one. The class of [x x x] is self-dual; those of [x y x] and [y x y] are dual. | 3 letters | exact |
| K3 `sec:neighbours` | One frame keeps [x y z] alone in its class. Both orientations at once tie it to [x x x]. | 3 letters | exact |
| K4 `thm:sdleg`(2) | Of the six relabellings with every triplet read backwards, only the exchange of x and z keeps the classes. | terms, 3, 5, 7 letters | exact |
| K5 after `thm:sdleg` | With the middle letter turned once or twice (x -> z -> y -> x), the tie is the centre tie at (y,z,x) or (z,x,y). The kept legs are z, then x. | terms, 3, 5, 7 letters | exact |
| K6 after `thm:lap` | s d^k ~ d^k s at k = 3, and at no leg at k = 1, 2. | M, 3, 5, 7 letters | exact |
| K7 `comp:twoletter` | [a b a] ~ [b a b], with the middle read plainly, holds at no two legs. Added at the dual pair it gives 3, 14, 42, 112 classes; at every pair, 3, 13, 33, 102. | terms, 1, 3, 5, 7 letters | exact |
| K8 `rem:atilde` | 3, 24, 162, 1053 classes: the odd coefficients of 1/(1-3t+3t^3). | terms, 1, 3, 5, 7 letters | exact; classical (the series as the growth series) |
| K11 after `lem:central` | The central classes of length at most 15 are d^3 and d^6. | union-find to 12 letters; to 15 by the normal form of `lem:insert` and the matrices, which agree | exact; model (the matrices, faithful at one length, classical) |
| K11 | Of the steps of 2, 4, 6, 8 letters, those that commute with every leg are the 87 writings of the lap. | M, 9 letters | exact |
| K12 `tab:neighbours` | All nine lines, each tie read as the script's docstring states it. | terms, 1, 3, 5, 7 letters, and 9 where the table gives a value (1023, 51) | exact |
| K15 `prop:cancel`(4) | The six-point model keeps the rules, the clauses and the cancellation, and [x x x] = y in it. The act closes on the three exchanges, so every word is one of them, and the return [x x [c z z]] ~ c holds at each and at no other element. | all elements | model |

The readings of K12, stated:
- "Two orientations" is the frames (x,y,z) and (z,y,x).
- "A rotation of the legs" is (x,y,z) with (y,z,x), or with (z,x,y).
- "An exchange of the self-dual leg and a dual leg" is (x,y,z) with (y,x,z), or with (x,z,y).
- "The three choices of the self-dual leg" is (x,y,z), (y,z,x), (z,x,y).
- "The middle place read plainly" is the front [y x w] ~ [x z w] ~ [z y w] with the back [w y x] ~ [w x z] ~ [w z y].

Each reading gives the table's counts.

Needs the standard library.

### line.py: the tie on the words of the line

A word of the line is a letter or [u c v], with c a letter. The words number 3, 27, 486, 10935, 275562.

| claim | bound | mark |
|---|---|---|
| The tie is M's both ways: 3, 15, 63, 255, 1023 classes, the fibres of the reading in M. | 1, 3, 5, 7, 9 letters | exact |
| With no lift: 3, 15, 210, 3615, 69510 classes, each inside one class of M. | 1, 3, 5, 7, 9 letters | exact |
| With the lift only where a, c, e are letters: 3, 15, 63, 1557, 27468. | 1, 3, 5, 7, 9 letters | exact |
| The lift alone: 3^n classes, exactly the words with one string. | 1, 3, 5, 7, 9 letters | exact |

Needs the standard library.

### nest.py: the plain 3+1 writing against the act's writing

The plain writing is the nesting tie [[a b c] d e] ~ [a [b c d] e] ~ [a b [c d e]], read on the plain string of a
term, with the plain centre: the front [y x w] ~ [x z w] ~ [z y w] and the back [w y x] ~ [w x z] ~ [w z y]. The act's
writing is the lift, the centre rule and the clauses of the centre tie. rho is the map nest.py defines: rho a = a at
a letter and rho [u c w] = [rho u, (rho c)*, rho w], with * the frame's duality (x and z exchanged, every triplet read
backwards). It applies the duality to the content of every middle place.

| claim | bound | mark |
|---|---|---|
| One sort: the nesting tie alone has 3^n classes, exactly the terms with one plain string, every place read alike. | terms, 1, 3, 5, 7 letters | exact (the count, that no other terms are tied, a separation in the term model) |
| With the plain centre its classes are those of M, 2^(n+1)-1. | terms, 1, 3, 5, 7 letters | exact (likewise) |
| rho is injective on the terms of each count, so a bijection of them (it keeps the count by construction), and it carries the plain writing's classes onto the act's. | terms, 1, 3, 5, 7 letters | exact |
| rho is an involution and commutes with the duality. | terms, 1, 3, 5, 7 letters | exact |
| rho of each rule, at the root: the lift goes to N1 ~ N3, the centre rule to N2 ~ N3, and the front and back of the centre tie to the plain front and back. The instances checked are printed; the lift and the centre rule have none below 5 letters. | terms, 1, 3, 5, 7 letters | exact |
| The same on the schema, with the variables as symbols: rho takes [c [d e f] g] ~ [c f [e d g]] to [c [f* e d*] g] ~ [c f* [e d* g]], N2 ~ N3, and the lift to [[a b* c] d* e] ~ [a b* [c d* e]], N1 ~ N3; both images compared with these forms. | the schema | exact |
| N1 ~ N2 ~ N3 holds in M: the three nestings have one plain string. | terms, 1, 3, 5, 7 letters | a string identity (printed, not counted) |

Needs the standard library.

### step.py: the step tables at k mod 3

The level map at k sends a letter a to E(a) = s(a) d^k, with s one of the six orders of the legs; at k = 0 it is s
alone. E keeps a writing's tie when its four clauses at the frame (E x, E y, E z) hold in the tie at (x, y, z), read in
M through the string (the act's writing reads its middle place through phi, backwards with x and z exchanged). The
clauses hold exactly when their pairs are tied in M: "if" by congruence, "only if" by the cancellation in M
(cor:cancel), on which every "not kept" entry rests.

| claim | bound | mark |
|---|---|---|
| The plain writing is kept exactly by the three rotations at k = 0 mod 3, the three transpositions at k = 2 mod 3, and no order at k = 1 mod 3. | k = 0..9 | exact (that the others do not keep it rests on cor:cancel and is a separation in the free model) |
| The act's writing is kept exactly by the identity at k = 0 mod 3, the transposition (y x z) at k = 2 mod 3, and no order at k = 1 mod 3. | k = 0..9 | exact (likewise) |
| The act's front alone is kept by two orders at every k: xyz, xzy at k = 0; zxy, zyx at k = 1; yxz, yzx at k = 2 (mod 3). | k = 0..9 | exact (likewise) |
| Equality in M: union-find at k = 0, 1, 2; at every k, the insertion normal form of lem:insert and the integer matrices, which agree at every comparison. | k = 0..9 | exact; model (the matrices, faithful at one length, classical) |

Needs the standard library.

### laws.py: the clauses of the act, compared on terms

Terms are the ground terms of one ternary act [u m w] over x, y, z. The duality D exchanges x and z and reads every
triplet backwards: D[u m w] = [Dw Dm Du]. A clause is a family of instances, every variable ranging over every term.
The tie of a set of clauses is generated from the instances of the clauses and of their D-images by the congruence and
the Euclidean rule (s ~ a and s ~ c give a ~ c). The clauses: C, the centre written along the word, [y x w] ~ [x z w] ~ [z y w]; the lift
[[a b c] d e] ~ [a b [c d e]]; N_s, [[a b c] d e] ~ [a s(b c d) e] for each order s of the middle triad, N the
identity order and the heap law the reversal (d c b); N', N at the instances whose c is a letter. The classes are
computed two ways: by union-find over the explicit terms, an instance applied at every place, and by levels, a term
[u m w] read through the classes of u, m, w at fewer leaves.

| claim | bound | mark |
|---|---|---|
| The two computations give one partition for every row below. | 1, 3, 5, 7 leaves | exact |
| No clause: 3, 27, 729, 26244. C alone: 3, 15, 345, 9960. C + lift: 3, 15, 198, 3387. C + N: 3, 15, 63, 255. C + the heap law: 3, 15, 15, 15. | 1, 3, 5, 7 leaves | exact |
| C + N_s for the four other orders: (b d c) 3, 15, 25, 25; (c b d) 3, 15, 13, 13; (c d b) 3, 15, 16, 13; (d b c) 3, 15, 28, 13. | 1, 3, 5, 7 leaves | exact |
| N alone, and the heap law alone: 3, 27, 243, 2187. N's classes are the terms with one string of leaves; the heap law's are the terms with one string read with every middle place reversed. From 5 leaves they are two partitions. | 1, 3, 5, 7 leaves | exact (that they are two partitions, and the counts, separations in the term model) |
| C + N, and C + N': 3, 15, 63, 255, and two terms are tied exactly when their strings are one class of M. | 1, 3, 5, 7 leaves | exact |
| Among the six orders of the middle triad, C + N_s grows as M (255 classes at 7 leaves) for the identity alone; for the five others it has at most 28 classes at 5 and 7 leaves. | 1, 3, 5, 7 leaves | exact at 5 and 7 leaves (the identity's 255 classes a separation in the term model; that the others stay bounded beyond 7 leaves is open) |
| The two sides of N at five x's are two classes under C alone and under C + lift. | 5 leaves | separation, in the term model (printed, not counted) |

Needs the standard library.

### shell.py: the flat shell as a clause of M

Strings of one odd count n. The partitions are computed by union-find over the 3^n strings, a move replacing a
substring by a tied one at any place:

- M: yx ~ xz ~ zy.
- M6: M with x^6 ~ lap, y^6 ~ lap, z^6 ~ lap, the lap being (yx)^3.
- M6x and M6xz, for comparison: M with x^6 ~ lap at the leg x alone, and M6x with its image under the duality (the
  string read backwards, x and z exchanged), z^6 ~ lap.
- M with F_6: xxx ~ zxy, yyy ~ xyz, zzz ~ yzx.
- The screw model of thm:flat(3), the model of `flat.py` [model]: a word acts on the triangular lattice times the line
  of heights, each letter a sixth turn about a point of its own followed by one step up. Two strings are tied when
  they are one screw.

| claim | bound | mark |
|---|---|---|
| M: 15, 63, 255, 1023, 4095, 16383. M6: 15, 63, 243, 927, 3519, 13389. M with F_6: 12, 27, 48, 75, 108, 147. The screw model: the same. | n = 3..13 odd, to 9 by default | exact (the counts, that no other strings are tied, separations in the model computed); the screw model a model |
| M6x: 15, 63, 250, 975, 3791, 14772. M6xz: 15, 63, 246, 947, 3631, 13955. | n = 3..13 odd, to 9 by default | exact (the counts separations, likewise) |
| M with F_6 and the screw model are one partition, class for class, with 3 m^2 classes at n = 2m - 1. | n = 3..13 odd, to 9 by default | exact; model |
| M is finer than M6x, M6x than M6xz, M6xz than M6, and M6 than M with F_6, at the odd counts and at count 6, the count of x^6. So x^6 ~ lap at every leg follows from F_6, as thm:flat(2) proves. | n = 3..13 odd, to 9 by default; count 6 | exact |
| xxx and zxy are two classes of M, so F_6 is not a consequence of M. | count 3 | separation, in M (printed, not counted) |

Needs the standard library.

### select36.py: the 36 ties with one centre on the words of the line

A word of the line is a letter or [u c v], with c a letter. A tie with one centre ties [s pi(s) w] for the three legs
s on the left and [w pj(m) m] for the three legs m on the right, pi and pj two orders of the legs (the left and the
right return maps): 36 ties. On the line each is generated by the congruence at the side places, the lift and its six
pairs. It reads back in a place when its free model cancels there. Its crossing, read in the free model at 3 letters,
is the order rho of the legs with [p0 p1 a] ~ [rho(a) q0 q1] for one leg rho(a) at every leg a. A mirror is an order g
of the legs with g g the identity that keeps the tie when its sides are exchanged, every pair read backwards and the
legs renamed by g.

| claim | bound | mark |
|---|---|---|
| All 36 read back in the first, the middle and the last place. | 3, 5, 7 letters | exact (reading back is a statement about the free model, a separation read in it) |
| Every one of the 36 has 3, 15, 63, 255 classes. | 1, 3, 5, 7 letters | exact (the count, that no other words are tied, a separation in the free model) |
| The crossing is one order at every tie, a -> pi^-1(pj(a)), the right return map and then the left one read backwards. It keeps every leg at 6 ties, exchanges two legs at 18, and moves the three legs in one cycle at 12. | 3 letters | exact ("one order", "one leg rho(a)": that the other legs are not tied is a separation in the free model) |
| The composite pi then pj has the same counts, but another kind at the 4 ties whose two return maps are both cycles of the three legs, so its 12 are not the same 12. | the 36 ties | arithmetic (on permutations) |
| Among the 12 whose crossing is one cycle, read either way, those kept by exactly one exchange of two legs (as a mirror, and by no other mirror) and those with a leg doubled on each side are the same 6: the centre tie at the six orders of its legs. The mirrors of the 4 ties whose return maps are both cycles: the identity alone at (yzx, yzx) and (zxy, zxy), the three exchanges at (yzx, zxy) and (zxy, yzx). | the 36 ties | arithmetic (on the sets of pairs) |

Needs the standard library.

## Sources

The classical results the checks name:

- Milnor, On the 3-dimensional Brieskorn manifolds M(p,q,r), Ann. of Math. Studies 84 (1975) 175-225, in the volume
  https://doi.org/10.1515/9781400881512: the groups Gamma(2,3,n) of `meet.py`.
- Coxeter, Factor groups of the braid group, Proc. Fourth Canadian Math. Congress (1959) 95-122, with no DOI: the
  orders of the closings by a neutral in `meet.py`.
- Scott, The geometries of 3-manifolds, Bull. London Math. Soc. 15 (1983) 401-487,
  https://doi.org/10.1112/blms/15.5.401: the geometries of `trefoil.py` T5.
- Deligne, Les immeubles des groupes de tresses generalises, Invent. Math. 17 (1972) 273-302,
  https://doi.org/10.1007/BF01406236, and Saito, Growth functions for Artin monoids, Proc. Japan Acad. Ser. A 85
  (2009) 84-88, https://doi.org/10.3792/pjaa.85.84: the growth series of `classes.py` K8.
- Kassel and Turaev, Braid groups, Graduate Texts in Mathematics 247 (2008),
  https://doi.org/10.1007/978-0-387-68548-9: the kernel of B3 -> SL2(Z), which makes the matrices of `classes.py` K11
  and `trefoil.py` T4 faithful at one length.
- Holt, Eick and O'Brien, Handbook of computational group theory (2005), https://doi.org/10.1201/9781420035216: the
  coset enumeration of `toddcoxeter.py`.

## The library and the tools

| file | what |
|---|---|
| `toddcoxeter.py` | Coset enumeration on two generators: Todd-Coxeter in the HLT order, coincidences by union-find. Used by `meet.py`, `slopes.py` and `tn.py`. The enumeration gives the upper bound on the order. The certificate checks each table: it is complete, each entry's inverse is the entry back, every relator returns at every element, and the two permutations generate exactly as many permutations as the table has elements (the action is regular). That gives the lower bound only, since a table of a proper quotient also passes. Products of permutations start from the first letter's. |
| `run.py` | The runner. |
| `mutants.py` | The mutants. |
