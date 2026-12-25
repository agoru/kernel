# The derivations of the article's other results

The results of the article that are neither theorems of the kernel nor the general lemmas, each derived over the lines
it names. The lines are those of `../prelude/Prelude.lean`: the five that name no letter (`carry`, `pullF`, `pullB`,
`meet`, `nest`) and the six exchanges, each a closed tie at its pivot; a theorem takes the lines it uses as
hypotheses, and a premise of a theorem (a tie of written words, a closing, an apartness line) is a hypothesis of that
theorem alone, so that a statement with such a premise is a rule. A chain that applies an exchange at a word other than its
pivot reads it there by `Base6.exch_of`, from the tie and the five lines that name no letter (`src/common/closed.py`
writes the generated files so). `Readings.lean` states its readings over hypotheses of their own, the exchanges among them
in front of every word, and the clauses of its merges at 3, 5 and 7 (`merge3_*`, `merge5_*`, `merge7_*`), of the
isotope act and of the bridges each in front of one word; `law9`, which `merge9_*` reads, takes its two clauses in front
of every word. Every file is `module`, then `prelude`, imports files of this folder, of `../prelude/` and of
`../lemmas/`, and the files `check.sh` writes into its work folder (`CollapseL1` for `CollapseForms`, the chains of
the collapse at length five for `Collapse5`), alone; it has no definition, and no constant depends on an axiom.

| file | what |
|---|---|
| `CollapseForms.lean` | over the eleven lines: the collapse forms at length three, each pair of words of three letters whose tie collapses the letters (`col3_*`, `K u v → K T F`); two frames as a renaming (`tf_open_*`); the antipode identity and mirror cancellation against the reversal per pair (`zig_*`, `mir_rev_*`, `rev_mir_*`) |
| `CollapseFrames.lean` | each collapse form read at the frame of the cubes and at that of the fifth powers, and taken back to the letters |
| `CubeCancel.lean` | the cancellation of Q6 at the ties, over the cube law's rules at the frame of the letters as quantified premises (beyond the eleven lines: external to the kernel, not a derived rule) |
| `CubeClosings.lean` | the lap crossing every letter and shared; every closing at the frame of the cubes; Artin's relation at `(B^4 T^3, T^3 B^4)`; the dual law at words of three letters; the braid at the pairs of words of three letters that braid in the least model |
| `CubeTurns.lean` | over the eleven lines, the cube against the turn: the cube of `r` reverses the turn, `r^3 p^3 q^3 a w ~ q^3 p^3 r^3 a w` (`rev_rpq`), and so does the half twist `r^9` (`revd_rpq`); the cubing keeps the turn up to two laps, `p^9 q^9 w ~ p^3 q^3 p^12 w` (`keep_pq`), and takes the tie of the turn and the step to a chain, `p^9 q^9 r^6 w ~ r^6 p^9 q^9 w` (`comm_pq_r`); the scalings `q^15 a w ~ q^3 r^12 a w` and `q^25 a w ~ q r^24 a w` at each ordered pair of two letters (`sc35_qr`, `sc55_qr`, the lap `lap_qr` of `CubeClosings.lean` two or four times): 48 chains, each family at every member of its permutation family. |
| `TurnHosts.lean` | over the eleven lines, the turn against the steps: the turn `p^3 q^3` carries the step `r^2` of each letter to the step of the next letter of the cycle `p -> q -> s -> p`, `p^3 q^3 r^2 w ~ n(r)^2 p^3 q^3 w` (`host_pq_r`, at the six ordered pairs and the three letters), read through the tree of the amalgam (a metatheorem, not a tie) as the turn of a TriStar carrying its three hosts round; and the cube of `p` carries the engine `p^3 q^3 p^2` to `q^3 p^3 p^2`, `p^3 p^3 q^3 p^2 a w ~ q^3 p^3 p^2 p^3 a w` (`eng_pq`; `eng_TF` restates `Layout.turn_a4_a0`): 24 chains. That the three steps are different is a separation in Q6, and that the engine has infinite order is computed in Q6; neither is a theorem |
| `CubeShadows.lean` | over the eleven lines, named ties apart at the letters, each read at the frame of the cubes (every letter to its cube), where it is a chain: `p q p ~ r r r` (`zzz_pq`), the braid `p q p ~ q p q` (`braid_pq`), `p p q p p ~ q^5` (`y5_pq`), (G*) `p^2 q^2 ~ q^2 p^2` (`gstar_pq`), (P54) `p^2 q^2 r^2 ~ p^6` (`p54_pq`) and (P162) `R p^2 R p^4 ~ p^2 R p^4 R`, `R = p^3 q^3` (`p162_pq`), each at the six ordered pairs: 36 chains, the laps of `CubeClosings.lean` and the exchanges. The members of `zzz_pq` restate `Spine.Kernel.hub9_*` and those of `braid_pq` restate `Spine.Kernel.braid_*` and `Layout.braid_cubes`, each named in its docstring; in `braid_pq` and `gstar_pq` three members are the other three with their sides swapped, so the 36 chains hold 30 ties. That each is apart at the letters is a separation in Q6, not a theorem |
| `LinearLevels.lean` | over the eleven lines, the cube clauses at the level `(x^m, y^m, z^m)`, `b^m (a^m)^3 w ~ (a^m)^3 c^m w` in front of every word, at each odd `m` from 3 to 21 and each of the six clauses (`lvl{m}_{b}{a}`), each by a derivation whose size, written as a tree down to the lines, grows linearly in `m`: the laps of `a^(3m)` taken over to laps of `b` and brought in front, the letters `b` crossing the one cube `a^3` two at a time (`pass2_{b}{a}{c}`), and the laps of `b` taken back. The passes `pass2_{b}{a}{c}` are paths found by the chain engine's bounded search, which Lean checks; at m = 3 and m = 5 the statements are those of `ThmEN.cube_e*` and `Spine.Kernel.colour_F_*`, and of `ThmEN.fifth_e*` and `Spine.Kernel.lv5F_*` |
| `LevelsFrame.lean` | over the eleven lines, the 60 cube clauses at the levels of `LinearLevels.lean`, their statements word for word, each a corollary: at `m = 3, 5` the clause of `../lemmas/SixSpine.lean` with the same tie, over two of the six exchanges (`Spine.Kernel.colour_F_*`, `Spine.Kernel.lv5F_*`; also `ThmEN.cube_e*`, `ThmEN.fifth_e*` and `LinearLevels`' own), from `m = 7` on the frame lemmas of `../lemmas/SpineFrames.lean`: the lap shift `Spine.Frames.frame_shift` of the level `m - 6`, the laps by `Spine.Centre.lap`, the passes of a lap over a power by `Spine.Frames.selfpass_step`; the six clauses at the frame `[q x q^5]` at each letter `q` by the conjugation `Spine.Frames.frame_conj` (`star_{q}_{p}{a}`, the passes `cen_{q}_{a}`, four of which restate ties of other files in another bracketing: `cen_F_B`, `cen_F_T` those of `ClosingEquiv.lap_base_B`, `lap_base_T`, and `cen_T_F`, `cen_T_B` those of `MetaInst.pass_y`, `pass_z`), and at `[s [q x q^5] s^5]` at each of the nine ordered pairs of letters `(s, q)` (`star_{s}{q}_{p}{a}`, the passes by `Spine.Frames.central_tri`); the level 5 clauses read at the level 7 frame (`lvl5at7_{p}{q}`) and the cube clauses read at the frame `[s x s^5]` of each letter `s` (`lvl3at{s}_{p}{q}`), one application each. 162 chains, 60 of them the statements of `LinearLevels.lean` |
| `Helices.lean` | over the eleven lines, the helix closings at the letters at n = 3 and n = 5, the image of the turn `p^3 q^3` under `s_n`, cubed, against the square of the half twist `c^(9n)`: `(p^(3n) q^(3n))^3 w ~ c^(18n) w` (`helix{n}_{p}{q}_{c}`), at each ordered pair of two letters and each letter, from the laps of `CubeClosings.lean`, the turns of `HostBonds.lean` and the crossings of a cube and a lap behind a letter (`cr1_{q}{p}`) |
| `Layout.lean` | the D4 layout at the host `T`: its central node `T^3` and a cube in each of the three frames at the host, the arms, each edge a braid with laps, the turn `T^2` carrying each arm to the next |
| `Hosts.lean` | over the eleven lines, the three TriStars at the host of each letter `q` (a coset of `⟨q⟩` in the tree of the amalgam): the frames `F k q`, loads `q^k a^3 q^(6-k)` at `k = 0, 2, 4`, each with its six clauses in front of every word, one per assignment of the roles front, pivot and back to its loads (the star table, `clause_k_q_a_b`, from the middle ties `mid_q_a_b`), all chains; the turn `q^2` and its return (`ret_q_a`), the half-turn `q^3` (`half_q_a`), the frame of the cubes shared by the three hosts (`frame0_a_q_p`); and the derived rules of the slots, a load tied at two of the three frames tied at the third (`slot_k_q_a`, rules: a tie as a binder, not chains); that a host of a quotient of the tree keeps one or three slots, never two, is a count about models, the metatheorem of the amalgam, not a theorem here. That the three are different is a separation in Q6, where the loads of a letter other than `q` are pairwise apart, not a theorem |
| `HostBonds.lean` | over the eleven lines, written instances of the article's bonds of reflections at the frames `F k q` of `Hosts.lean`: each load a reflection, its square tied to `T^18` in front of every word (`refl_*`); two loads of one frame with `(A B)^3` tied to `T^54` at each ordered pair, the bond dividing three (`bond_k_q_a_b`); and the load of `a != q` the cube of `q^k a q^(6-k)` behind `T^12`, closed (`cube_k_q_a`). Read through the tree of the amalgam (a metatheorem, not a tie), that cube is the reflection of the host of the conjugate, so with `q^9` the three hosts the frame stands on. That a bond is exactly three and that the hosts are different are separations in a model, not theorems |
| `BraidSquares.lean` | over the eleven lines, at two letters `a`, `b`, the premise `[a a w0] ~ [b b w0]` in front of one word gives the braid relation `[a b a] ~ [b a b]`: the squares in front of every word (`ClosingEquiv.sq_front`), two clauses, and the pull in front (`braid_FT` and its five kin, derived rules) |
| `Tetra.lean` | over the five lines that name no letter, six words `a`, ..., `f` on the TriStars `a b e`, `a d f`, `c d e`, `c b f`, each clause of the gluing a premise, a closed tie at its pivot (`g_mln`): the far clauses `m l^3 w ~ l^3 m w` in front of every word, each from four clauses (`bond_*`, from the chains `bond4_*` with `k^4` in front); the sixth powers at two loads of a TriStar from three of its clauses (`sq_*`, the lap of the general lemmas) and at a far pair through a crossing load (`sqfar_*`); each clause from the clause of one TriStar that the far partners carry to it and the congruences of those far pairs (`glue_*_of_*`). All derived rules, the clauses binders, but the instances at `a = c = T`, `b = d = F`, `e = f = B` and at the cubes of these letters: there each far pair is one word, so the far clauses and the sixth powers at a far pair are reflexivity (`Base6.refl`) and are not written; the sixth powers at two loads of a TriStar, its clauses the exchanges of the prelude or `ThmEN`'s cube clauses, are chains over the eleven lines (`sq_*_letters`, `sq_*_cubes`: the same three congruences at each of the four TriStars). The other placement, one load on each vertex, `p`, `q`, `r`, `s` on the TriStars `p q r`, `p q s`, `p r s`, `q r s`, each clause a premise `v_mln`: two TriStars share two loads, and their clauses at one of them, with the other, tie their third loads, over the five lines (`vert_*_at_*`, at each pair of the four loads and each of its two pivots, derived rules from two clauses each) |
| `Star.lean` | the cube clause read at the word `[X X X]`, `[Y [X X X] w] ~ [[X X X] Z w]`: at a frame, from the clause at `X` as a closed tie (`star_frame`); at the letters, from the prelude's exchanges (`star_BTF` and its five kin); at the cube of the cube of a letter, `J_2`, from the cube clauses at the cubes (`star2_BTF` and its five kin); the six folds `[b a w] ~ [a c w]` from the premise `[a a a] ~ a` (`fold_BTF` and its five kin, derived rules); and over a relation that holds reflexivity, the meet, the nesting at `X` and the clause, with no cancellation (`star_law`), and with compatibility and the premise `[X X X] ~ X` the fold (`fold_law`): the cube law's rules they name are quantified premises beyond the eleven lines, so these two are external to the kernel; read over the prelude at the letters they are `star_BTF` and `fold_BTF` |
| `Simplex.lean` | the simplex shells, their clauses premises at written words: a word passes its own cube (`own_cube`), the tie of cubes (`cube_tie`) and of far loads (`far_loads`) |
| `Pal.lean` | U2 (`[a b [a b w]] ~ [c d [c d w]]` gives `[a b w] ~ [c d w]`), a premise, gives the palindrome cancellation (`[u x u] ~ [v x v]` gives `u ~ v`) and ties two words that commute and have tied squares |
| `ClosingDown.lean` | under two lap-passing ties, the closing in front of one word gives it in front of every word, each lap-passing tie and the closing a premise in front of one word of its own; the kei's idempotent law read as the closing at `k = 1` and back (`idem_of_close1`, `close1_of_idem`) |
| `ClosingEquiv.lean` | a pair tied in front of one word is tied in front of and behind every word; each pair of words of three letters with no collapse form tied, both ways, to one of four closings, at one pair of each orbit |
| `MetaMirror.lean`, `MetaClose.lean`, `MetaInst.lean` | the lines read backwards, each a theorem over the lines (a theorem read backwards is one application of it); the closing of the fifth powers and mirror cancellation as terms over the lines, each closing a premise in front of one word; their instances at named words and pairs |
| `Collapse5.lean` | over the eleven lines as the prelude writes them, stage 1 of the collapse of the pairs of five letters in the classes of `T F T F B ~ B F B F T` and of its reverse: from the premise, `[U F U] ~ [W F W]` (`stage1_c2`, `stage1_c6`); the letters tied from the premise and `U ~ W` are in `Collapse5C2_Letters` and `Collapse5C6_Letters` |
| `Apart.lean`, `Interp.lean`, `AptChains.lean` | an apartness beside the tie, its lines dual to the prelude's: what it derives, its reading as the collapse conditional (each dual line a theorem on collapse conditionals, so a written chain from the seed is read line by line), and its chains over the eleven lines; the whitelist reads `Apart` and `AptChains` as semantic, external to the kernel |
| `ApartCollapse.lean` | over the eleven lines, with no `Ap`: each derivation of `Apart.lean` taken back, step by step, into a derivation of ties, under the name of the theorem it takes back. A line of `Ap` taken back is the line it is dual to (`pushF` the pull in front, `pushB` the pull behind, `pullM` the carry, `turn` the meet at the same tie), the steps in the opposite order, and the seed `T # F` the conclusion `T ~ F`: the rules `asymm`, `moveL`, `moveR`, `pushM`, `pullFa`, `pullBa` and `conj` (from `u' ~ v'` and the two ties of the cube, `u ~ v`), and, concluding `T ~ F`, `apBF`, `apTB`, `apFT`, `apFB` and `apBT`, whose binder ties two letters (derived rules), and `sample5`, a collapse rule (`T B B B B ~ B B B T B` gives `T ~ F`). All derived rules, a tie as a binder, not chains. That every derivation of the `Ap` lines is taken back so, the reach of the apartness within the collapse forms, is a metatheorem about all derivations, not a theorem here |
| `BackChains.lean` | the derivations of `AptChains.lean` read backwards: each derivation of `u # v` from the seed `T # F` is a derived rule over the lines, `K u v` giving `K T F`, with no relation beside the tie, and a collapse rule where no premise ties two letters (`col_sigma7`, `col_FFF_FTF` and the rest; `src/backward/gen_back.py`) |
| `GroupReading.lean` | the steps of the group reading by localization at the lap |
| `Readings.lean` | readings of the lines: the flips (rows of two, four, six and eight); each cube clause from its closed tie at the pivot and back; the transports; the isotope act; the clauses induced across bridges; the merges at the powers; the lines at the opposite act |
| `Split11.lean`, `SplitConv.lean` | the count split: a tie of two one-letter words of different counts makes a power of the letter a neutral, over the eleven lines; and the converse, from the neutral in front of one word |
| `ChiKernel.lean` | the exchange chi step by step over the eleven lines |

The files written into the work folder by `check.sh` (below), and built there, are not kept, being large:

| files | what |
|---|---|
| `CollapseL1` | the chains of `CollapseForms`, over the base lines, the six exchanges and the laps as hypotheses, each lap a tie in front of one word |
| `Places1` ... `Places8` | two cancellations over the eleven lines, one written instance per theorem: the palindrome cancellation `K [u x u] [v x v] → K u v` at the letters, the fill a letter or a word of three letters, and the cube cancellation `K [u u u] [v v v] → K u v` at the letters and at the words of three letters; the table of `src/places/places.table` gives which instances have a derivation, which fail in a finite model of the lines, and which are open |
| `P_*`, `Q_*`, `Mirror3Ties`, `Mirror3` | mirror cancellation at every pair of words of three letters (`Mirror3`), from a collapse chain of the pair (`P_*`) or from a chain of the pair read backwards (`Q_*`) |
| `Collapse5C2_*`, `Collapse5C6_*` | the steps of `Collapse5`, rules over the eleven lines with each exchange at every word a binder under its exchange's name (a quantified premise; `Collapse5` gives it from the closed exchange by `Base6.exch_of`): stage 1, the items (relators of the even part of the group of Q6 modulo the lap, each written as a tie of two words, each a product of conjugates of earlier ones) and the letters from the premise and `U ~ W` in `*_Letters`; the table of `src/collapse5/collapse5.table` lists each certificate and the length of its strings |

## Generated files

`src/` holds the generators, in Python with its standard library alone; `check.sh` gives the arguments of each.

The generators of `BackChains`, `ChiKernel`, `ClosingEquiv`, `CubeClosings`, `CubeShadows`, `CubeTurns`,
`GroupReading`, `Helices`, `HostBonds`, `Hosts`, `Layout`, `LevelsFrame`, `MetaInst`, `Mirror3Ties`, `Places1` to
`Places8`, `Readings`, `Tetra` and `TurnHosts` pass their text through `../relabel.py`, and `MetaMirror` and `Star`,
written by hand, are written in the same form: a chain carried by a chain written before it is that chain applied, one
application. Written before it are the chains of its own file and, but for the files of the next paragraph, those of
every file of `../prelude/` and `../lemmas/`, in the order their checks build them (`EARLIER` of `relabel.py`), and
those of the files of this folder that its generator names: `HostBonds` and `Hosts` for `ChiKernel`, `HostBonds` for
`GroupReading`, `CubeClosings` for `Layout`, `Layout` for `TurnHosts`. A file cited is imported. One chain carries
another when the other's statement is its own read at a relabelling of the letters `F`, `B`, `T`, with its word
variables put to words and its sides possibly exchanged (`Base6.symm`), over lines among the other's. Where a chain
written later carries an earlier one that does not carry it, the later one is moved in front of the earlier one if it
names nothing written between them, and otherwise the earlier one is moved behind it if nothing from there to the
later one names it; no move crosses a line that opens or closes a section or a namespace or says which variables a
theorem reads. A chain whose own proof is as short or shorter keeps it, unless that proof applies a theorem that a
chain before it carries. The theorem cited is one that no chain before it carries, and one whose proof reaches no
theorem of the kernel read over the lines (`../prelude/SixRead.lean`); in a file that does not import `SixRead`, itself
or through the files it imports, it is none of a file that does. The proof of a chain rewritten names the
theorem it is read from, and so does its doc comment where it has one. So each family is proved once, and every
member that another carries is its corollary; the statements do not change.

Four files keep derivations of their own, since what they derive is what they show. `LinearLevels` keeps one for
every member, since the size of each derivation, written down to the lines, is its result. `MetaMirror` (each line
read backwards, the clauses by the flip), `Star` (the clause at two levels, by `star_frame`) and `Tetra` (the
assembly read at the letters and at the cubes) read no earlier file: one member of each family keeps its derivation,
and the others are read from it, though a chain of an earlier file carries that member too. `LevelsFrame` reads the
files of `../lemmas/` alone, so its clauses at 3 and 5 are the clauses of `SixSpine`.

| file | written by |
|---|---|
| `CollapseForms.lean` (and `CollapseL1`) | `src/collapse/gen_collapse.py`, from the prelude and the pairs of `src/collapse/len3.json`: a bounded saturation of the lines with the premise, each union explained |
| `CollapseFrames.lean` | `src/collapse/gen_collapse_frames.py`, from `CollapseForms.lean`, `../lemmas/FrameCubes.lean`, `../lemmas/FrameFifths.lean` and `../lemmas/SixSpine.lean` |
| `CubeCancel.lean` | `src/cancel/gen_cancel.py` |
| `CubeClosings.lean`, `Layout.lean` | `src/shells/gen_closings.py`, `src/shells/gen_layout.py` (the chain engine `src/shells/chainlib.py`) |
| `CubeTurns.lean` | `src/turns/gen_turns.py`, over the chain engine `src/shells/chainlib.py` and the laps of `CubeClosings.lean` |
| `TurnHosts.lean`, `CubeShadows.lean` | `src/orbits/gen_orbits.py`, over the chain engine `src/shells/chainlib.py` and the laps of `CubeClosings.lean`: the paths of `host_*`, `zzz_*` and `braid_*` found by the breadth-first search of the chain engine over the exchanges, the others written as plans of laps |
| `LinearLevels.lean` | `src/levels/gen_linear.py`, over the chain engine `src/shells/chainlib.py` and the laps of `CubeClosings.lean`: one plan for every odd `m`, each step a lemma of bounded size |
| `LevelsFrame.lean` | `src/levels/gen_levels_frame.py`, from `LinearLevels.lean` (the statements of its levels, copied) and `../lemmas/SixSpine.lean` (the `include` lines of the clauses it cites at `m = 3, 5`), over the chain engine `src/shells/chainlib.py` and the laps of `Spine.Centre.lap` |
| `Helices.lean` | `src/levels/gen_helices.py`, from `HostBonds.lean` (the statements of its turns, for their arguments), over the chain engine `src/shells/chainlib.py` and the laps of `CubeClosings.lean` |
| `Hosts.lean` | `src/hosts/gen_hosts.py`: chains of exchanges and laps found by a breadth-first search over strings |
| `BraidSquares.lean` | `src/braidsq/gen_braidsq.py`, from the prelude (its lines copied word for word): each path a shortest one over the six clauses and the squares, found by a breadth-first search on strings |
| `Tetra.lean` | `src/tetra/gen_tetra.py`, from the prelude (its lines copied word for word): the paths of the bonds and of the folds found by a breadth-first search on strings, written by the chain engine `src/shells/chainlib.py` |
| `HostBonds.lean` | `src/hosts/gen_host_bonds.py`: lemmas in front of every word (passes of a block `d^6`, found by the search of `gen_hosts.py`; the cube exchanges; the turns `(x^3 y^3)^3 ~ d^18`; the block moves of a bond word), each then used as one step of a written plan, no search over the long words |
| `ClosingEquiv.lean` | `src/equiv/gen_equiv.py` |
| `MetaInst.lean` | `src/meta/gen_inst.py` |
| `AptChains.lean` | `src/apart/gen_apt.py` |
| `GroupReading.lean` | `src/group/gen_group.py` |
| `Readings.lean` | `src/readings/gen_readings.py` |
| `Split11.lean`, `SplitConv.lean` | `src/count/gen_split.py`, with the counts of `check.sh` |
| `ChiKernel.lean` | `src/twin/chains.py kernel` |
| `Places1` ... `Places8` | `src/places/gen_places.py write`, from the pin `src/places/places.pin`, which its modes `search`, `deepen` and `bigger` found: per instance a path of the premise in contexts, or a finite model of the eleven lines where the premise holds and the conclusion fails, or neither |
| `P_*`, `Q_*`, `Mirror3Ties`, `Mirror3` | `src/mirror/gen_mirror3.py` (with `src/mirror/chain.py`, `src/mirror/chain_to.py` and `src/common/native.py`) |
| `Collapse5C2_*`, `Collapse5C6_*` | `src/collapse5/gen_collapse5.py write`: certificates found by a beam search in the even part of the group (`src/collapse5/search.py`), checked in the group (`src/collapse5/q6grp.py`), each translated into a derivation (`src/collapse5/chains.py`, over `src/common/native.py`), a rule with each exchange at every word as a binder; Lean checks them, none depends on the search |

The other files (`Apart`, `ApartCollapse`, `Interp`, `Simplex`, `ClosingDown`, `MetaMirror`, `MetaClose`, `Pal`,
`Collapse5`, `Star`) are written by hand.

## The check

`check.sh` of this folder, run by `../check.sh` after `lemmas/` (`bash results/check.sh WORK` from the Lean folder):
every generated file byte for byte what its generator writes, and the tables of the places and of the collapse at
length five what `gen_places.py` and `gen_collapse5.py` print;
the form of every file; every file built with the modules of the prelude, of the lemmas and of this folder alone on
Lean's path, Lean printing nothing but the lines that say a constant depends on no axiom; the places' eleven lines
those of the prelude, word for word, and every binder named as a line in `Collapse5.lean`, `Star.lean`,
`Tetra.lean` and `BraidSquares.lean` that line, in any bracket or after a binding word (`src/common/lines.py`); and the audit (`../axioms/AuditResults.lean`): every constant depends on no axiom,
and no theorem names a recursor.
