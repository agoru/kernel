# What each file proves

File by file, the content of the formalization and its main declarations; `prelude/README.md`, `lemmas/README.md`,
`results/README.md`, `native/README.md` and `meta/README.md` do the same for `prelude/`, `lemmas/`, `results/`,
`native/` and `meta/`. The namespace `Tristar3` is left out.
Throughout, `R` is the relation at which a theorem is stated, a congruence `u ~ v` is `R u v`, `d` is the centre `yx` of
`M` and the lap is `d d d`.

## `ternary/`: the cube law

| file | content |
|---|---|
| `Prelude3` | the word, and the cube law as a block of variables: the frame `(x, y, z)`, a relation `R` on words, and each rule a hypothesis: reflexivity, the Euclidean rule and compatibility (`tie_refl`, `tie_meet`, `tie_cong`), associativity with a letter of the frame in the middle (`tie_N12_*`, `tie_N23_*`), the six cube clauses in front of every word (`tie_F_*`), and cancellation of a doubled letter in front and behind (`tie_pbF_*`, `tie_pbB_*`) |
| `Q6` | the derived rules (`tie_back`, `tie_trans`, `tie_lift_*`, `tie_push`); the six cube clauses behind every word (`tie_B_*`); the sixth powers of every ordered pair of letters, in front and behind (`tie_SF_*`, `tie_SB_*`) |
| `Q6Rows` | the twist of the row of places by each cube, the turn and its mirror, each square central, `T^3 ~ x^6 y^6 z^6`, `T T' ~ T' T ~ x^12`, `T T ~ x^6 T'`, and congruences of the hub at length 6 |
| `Q6Hub` | congruences of the hub at length 9, words congruent to `x^9`, `y^9` or `z^9`; congruences to `x^12` of products of four cubes |
| `Q6Braid` | the braid relation at the three pairs of cubes (`braid_*`), the trefoil relation `d d ~ T T T ~ x^18` with `d = xxx yyy xxx` (`trefoil_half`, `trefoil_centre`, `trefoil_mirror`) |
| `Q6Tower` | the tower of cubes: at levels 1, 2 and 3 the operation twists the letters, in front of every word and behind (`act<n>_*`, `actb<n>_*`), the centre is shared (`centre<n>_*`, `centreb<n>_*`), and the centre of each level is the cube of the one below (`centre<n>_cube_*`) |
| `Q6Merge` | the merge `x -> xxz`, `y -> yyx`, `z -> zzy` and its mirror: the centre of `M` merged is one class, a turn (`merge_*`, `mergem_*`, `merge_turn`, `mergem_turn`); the lap of `M` merged is `x^18` (`close_*`, `closem_*`) |
| `Q6Scale` | each cube clause and the sixth powers with every letter written as its fifth power (`scale_*`, `scale_square_*`) |
| `Q6Turns` | the turn on the cubes and on the six words of three different letters, the mirror turn on the 27 words of three letters (`turn_T_*`, `turn_T'_*`) |
| `Q6Levels5` | the cube law at the frame `(x^5, y^5, z^5)`: the cube clauses in front and behind (`lv5F_*`, `lv5B_*`), the sixth powers (`lv5S_*`, `lv5SB_*`), associativity at the frame (`nest12_<a>5`, `nest23_<a>5`; at `[a a a]`, `nest12_<a><a><a>`, `nest23_<a><a><a>`; at `[x y z]`, `nest12_xyz`, `nest23_xyz`), and `yyy P ~ xxx T ~ zzz T'` at length 9 and at the frame (`theta_*`) |
| `Q6Meet9` | pairs of words of length 9, each congruent by cube clauses alone (`meet9_*`) |
| `Q6Frame5` | cancellation of a doubled `a^5` in front and behind (`pbF5_*`, `pbB5_*`); the frame `lv5` of the fifth powers, with each rule's image, so that the twenty-one rules hold there; the congruences of `Q6Levels5` read at it (`theta_*_frame5`, `theta_YP_XT_frame25`) |
| `Q6Colour` | the cube law at the frame of the cubes `(xxx, yyy, zzz)`: associativity at each cube (`colour_N12_*`, `colour_N23_*`), the cube clauses in front and behind (`colour_F_*`, `colour_B_*`), the sixth powers (`colour_SF_*`, `colour_SB_*`); each cube twists the squares of the other two letters (`twine_*`, `aaa bb ~ cc aaa`) |
| `Q6Cubes` | the frame of the cubes `cube`; cancellation of a doubled cube in front and behind (`pbF3_*`, `pbB3_*`); `theta_YP_XT_cube`, `theta_YP_ZTp_cube` |
| `Q6Quot` | the law of `M` at the merged frame `(xxz, yyx, zzy)`: its four clauses in front of every word and behind it (`mq_F1`, `mq_F2`, `mq_B1`, `mq_B2`), associativity at the three merged letters (`mq_N12_*`, `mq_N23_*`) and at `[x y z]` (`mq_N12_XYZ`, `mq_N23_XYZ`), and cancellation of each doubled merged letter in front and behind (`mq_pbF_*`, `mq_pbB_*`) |

`emit.py` also builds these modules, for the check alone, at the twin side and at the square law; `Q6Braid`,
`Q6Colour`, `Q6Cubes`, `Q6Frame5` and `Q6Quot` keep there the chains that their rules allow.

## `braid/`: the ternary law of the dual braid monoid

The law whose classes are the elements of odd length of `M = ⟨x, y, z | yx = xz = zy⟩⁺`, and its families.

| file | content |
|---|---|
| `Tri3` | words, the positive congruence and its rules, the duality of the frame, the congruence of the centre; the braid relations (`meet_*`), the TriStar word, the turn (`turn_*`), the lap and its centrality (`lap_*`, `lap_central_*`) |
| `NF3` | the cancellations in front and behind as congruences of the centre; the steps of the normal form at a generic tail |
| `Move3` | the clauses that the moves of the presentation of `M` read |
| `Pairs3` | the congruences with one centre; the congruence of the centre at the six orders of its loads |
| `Cube3` | the cube `sss` and the word `bsa`, each the other's complement to the lap; `s^6 bsa bsa` two laps |
| `Twelve3` | the congruence of twelve loads: the closings `(bsa)^2 ~ s^6` before and after every word, their duality, `s^12 ~ d^6` |
| `Levels3` | the turns of the loads, the rotation of the frame, the level maps; the lap of the letters appended to a frame, central, and the frame shifted by it |
| `Posits3` | the cube law with associativity at every word, the cube clauses and cancellation of a pair of words at either end as its rules; each rule as a theorem |
| `Twist3` | from the rules of `Posits3`: the positive congruence inside it, and the sixth powers `x^6 ~ y^6 ~ z^6` as four finite chains |
| `Letters3` | words written from three loads, the positive congruence |
| `Centre3` | the congruence of the centre; the braid relations, the crossings, the lap at every written word |
| `Turn3` | the turn of a word, the crossing at every word, the congruence as its own dual |
| `Norm3` | the loads, the frames, and a step of the centre passing two loads |
| `Read3` | cancellation: the moves kept both ways, and kept forwards by the congruence that cancels; a pair cancelled through the move in front; the middle place cancelled twice |
| `Rung3` | the rungs, the triads of pairs, the cycles, the lap cancelled |
| `Nest3` | the congruence of the centre alone and with the lift; the invariant that the centre alone keeps |

## `steps/`

| file | content |
|---|---|
| `NF3Steps` | the right comb of a written word |
| `Move3Steps` | the moves of the presentation of `M` carried into a word; words joined by moves are congruent |
| `Pairs3Steps` | the right comb by associativity |

## `bridge/`: the free models

| file | content |
|---|---|
| `OStr` | strings of odd length as a type: one letter, or two letters before one; read as a list, injectively |
| `Free3` | the evaluation in `M`; the free model, both halves (`free`, `frame_ACB`) |
| `Insert3` | the insertion, the normal form, its uniqueness; cancellation |
| `Count3` | the evaluation of a chain and of a normal form; the classes at every length (`class_iff`, `class_mem`, `class_hit`) |
| `String3` | associativity relates exactly the words of one string |
| `Least3` | `Least`, the least relation on words that satisfies the twenty-one rules of the cube law, each rule and each derived rule read at it (`least_*`), and the clauses behind and the sixth powers read at it (`least_B_*`, `least_SF_*`, `least_SB_*`) |
| `Path3` | the path total and its reversal formula; the relations `twl` and `f5l` on strings; the invariants of `Least` at the letters (length modulo 3, sign, alternating sum, path total); the classes of the hub at lengths 6, 9 and 12 apart in `Least` |
| `Q6Cancel` | the congruence of the cube law with cancellation of any pair of letters (`Q6CTie`); the sixth powers in it; `Least` inside it at every frame (`c6_of_q6`) |
| `Q6Model` | the monoid `Q6` on strings; its normal form at every string, one normal word in each class (`qeq_iff_nf`, `nf_nw`); two-sided cancellation (`qeq_cancel_left`, `qeq_cancel_right`); the length kept; the square central; common right and left multiples (`common_right`, `common_left`) |
| `Q6Count` | the classes of `Q6` at every length, listed (`nst`), sound, complete and with no repeats; their number `ncls n`, 3, 9, 27, 75, 207, 567, 1551, 4239, 11583, 31647 at the lengths 1 to 10 |
| `Q6Free` | `Least` at the frame of the letters relates exactly the words whose strings are equal in `Q6` (`q6_free`), and it cancels a pair of words at either end (`q6_read`, `q6_daer`); the congruence with the sixth powers and the congruence with cancellation relate the same words (`p2_square`, `c6_cut`); the powers of the square, two cube-free strings in a context, and two sets of nine words apart (`p_apart`, `cf_apart`, `nine_apart`); associativity at every word from associativity at the letters (`nest_all`); the relations `twl` and `f5l` keep and reflect the classes (`qeq_twl`, `qeq_f5l`, `qeq_twl_back`, `qeq_f5l_back`) |
| `Least11` | `Least11`, the least relation on words that satisfies the eleven rules of the prelude, each rule and each rule that `prelude/Base6` derives from them read at it (`l11_*`); it relates what `Least` relates (`least11_of_least`, `least11_iff_least`), so at the letters exactly the words whose strings are equal in `Q6` (`q6_free11`), and no two letters (`l11_apart_FB`, `l11_apart_BT`, `l11_apart_TF`) |
| `Q6Number` | the number of elements of `Q6` at every length: `num (n + 2) = 2 num (n + 1) + 2 num n + 3` (`ncls_num`), and `num n` strings of `n` letters, no two equal in `Q6`, to one of which every string of `n` letters is equal (`q6_number`) |
| `MergeInj` | the merge `x`, `y`, `z` to `xxz`, `yyx`, `zzy` on strings (`mu`, `muL`): well defined (`mu_eq`), and one to one from the dual braid monoid of three strands into `Q6` (`mu_inj`, `merge_embeds`) |
| `Group0` | the group of `Q6` modulo the sixth power, on strings (`REq`): its elements, a reduced list of syllables with a permutation of the letters (`El`), their product, and two strings equal exactly when they have one element (`req_iff`) |
| `Amalgam` | that group as the amalgam of `S₃` and `ℤ/6` over `ℤ/2`: the cubes of the letters generate a copy of `S₃` (`bw_mul`, `bw_inj`), a letter has order six (`x_six`), and the universal property (`amalgam`) |
| `Endo` | the endomorphisms of that group: up to conjugation the identity, the fifth power, the cube or a constant (`endo_class`); each of these is one (`endo_id`, `endo_five`, `endo_three`, `endo_const`), and they are apart (`endo_apart`); its elements of order two (`invol`) and the centralizer of a cube (`central`) |
| `Quandle` | over any involutory quandle and at any odd exponent, the least relation that holds the core, the clauses and finitely many premises (`KD`), and the group with the same relations (`GE`): two words are tied exactly when their strings are equal in the group (`kd_iff`) |
| `Premise` | `Least11P`, the least relation that holds the eleven rules and the premises of a list; it relates exactly the words equal in the group of `Q6` with the premises as further relations (`group_reading`), and any relation that holds the eleven rules is read in a quotient of that group (`rel_reading`) |
| `Invariant` | the invariant of a string over an involutory quandle, a reduced word in a free product of cyclic groups, an element of the group of the quandle and the length (`Psi`): with no premise, two words are tied exactly when it agrees at them (`Qn.psi_iff`) |
| `Scales` | the scale maps `a ↦ a^m`: those that keep the relations (`Qn.keeps_iff`), the duality `m ↦ 2k - m` (`Qn.dual_iff`), where some involution moves a letter one dual pair exactly at `k = 3` (`Qn.one_pair`), every odd power a level (`Qn.pow_level`), and what they identify (`Qn.pow_inj`, `Qn.pow_heap`), at the three letters on the elements of `Q6` (`pow_one_three`, `pow_heap_three`) |
| `Solvable` | the groups with three elements that hold the clauses: a residually solvable one, or one that is so modulo the sixth power, that holds a pair of words of one length with two permutations of the letters has its three letters equal (`solvable_collapse`, `apart_not_solvable`, `solvable_iff`) |
| `Three` | a premise of two words of three letters: it ties the letters exactly when the two words have two permutations and are not `a b a` and `d b d` at three letters (`three_iff`), nor does this pair tie them behind any words (`exc_front`); the lists of the pairs (`three_pairs`, `three_count`) |
| `Perms` | permutations of points as models of the rules: the three clauses of a rotation give no other (`cyclic_alone`), and two clauses give no third one unless the three are those of a rotation (`clause_alone`); a premise read backwards is not derived (`mirror_fails`), nor a tie from that of the fifth powers (`pull_fails`), at any odd length from five on; the links of the trees `D4` and `A4` in `Q6` (`d4_links`, `a4_links`), and the letters apart when the nodes that are not joined commute (`d4_apart`, `a4_apart`) |

## The statements on `Least`

Each statement here reads the leastness of `Least`, or concludes a congruence of `Least` by the model's own means.

**`Least` read at another relation**, to conclude something else about the words:

| result | file | concludes | through |
|---|---|---|---|
| `q6_ev` | `Q6Free` | `Least` at the letters to strings equal in `Q6` | `Least` read at `QEq` |
| `q6_cut` | `Path3` | `Least` at the letters to strings with the same length modulo 3, sign, alternating sum and path total | `Least` read at `Inv` |
| `c6_of_q6` | `Q6Cancel` | `Least` to `Q6CTie`, at every frame | `Least` read at the rules of `Q6CTie` |
| `q6_len` | `Q6Free` | one length | `q6_ev` |
| `alt_of_tie` | `Path3` | prefixes with one alternating sum | `q6_cut` |
| `apart_P_T`, `apart_P_T'`, `apart_T_T'`, `apart_x9_y9`, `apart_x9_z9`, `apart_y9_z9`, `apart_P2_TT`, `apart_P2_T'T'`, `apart_TT_T'T'` | `Path3` | a separation in every context: `x^6` and `x^3 y^3`, `x^6` and `y^3 x^3`, `x^3 y^3` and `y^3 x^3`, the ninth powers, `x^12` and `(x^3 y^3)^2`, `x^12` and `(y^3 x^3)^2`, `(x^3 y^3)^2` and `(y^3 x^3)^2` | `alt_of_tie` |
| `nine_apart` | `Q6Free` | a separation of two sets of nine words, in every context | `q6_ev` |
| `q6_read`, `q6_daer` | `Q6Free` | cancellation of a pair of words in front, behind, at the letters | `q6_ev`, cancellation in `Q6`, `qeq_tie` |
| `q6_free` | `Q6Free` | `Least` at the letters relates exactly the words whose strings are equal in `Q6` (`QEq`) | `q6_ev` one way, `qeq_tie` the other |
| `q6_tie_nf` | `Q6Free` | `Least` at the letters relates exactly the words with one normal form | `q6_free` |
| `p2_square` | `Q6Free` | `Q6CTie` and `Least` relate the same words at the letters | `c6_of_q6`, `c6_ev`, `q6_free` |
| `c6_cut` | `Q6Free` | the invariants of `q6_cut` for `Q6CTie` | `p2_square`, `q6_cut` |
| `least11_of_least` | `Least11` | `Least` to `Least11`, at every frame | `Least` read at the rules that the eleven derive |
| `q6_ev11` | `Least11` | `Least11` at the letters to strings equal in `Q6` | `Least11` read at `QEq` |
| `q6_free11` | `Least11` | `Least11` at the letters relates exactly the words whose strings are equal in `Q6` (`QEq`) | `q6_ev11` one way, `q6_free` and `least11_of_least` the other |
| `least11_iff_least` | `Least11` | `Least11` and `Least` relate the same words at the letters | `q6_free11`, `q6_free` |
| `l11_apart_FB`, `l11_apart_BT`, `l11_apart_TF` | `Least11` | no two letters related by `Least11` | `q6_ev11`, `qeq_iff_nf` |

`Q6CTie` (`Q6Cancel`) and `Least11` (`Least11`) are least relations too, and `c6_ev` (`Q6Free`) and `q6_ev11`
(`Least11`) read their leastness the same way.

**`Least` concluded by the model's own means**:

| result | file | means |
|---|---|---|
| `nest_all` | `Q6Free` | induction on the word: associativity at every word; its step is `nest12_xyz`, `nest23_xyz` of `ternary/`, and each written word has its own closed chain (at `a^5`: `nest12_<a>5`, `nest23_<a>5`) |
| `q6etie` | `Q6Free` | the positive congruence `ETie` of `braid/` read at `Least`, with `nest_all` |
| `tie_of_str` | `Q6Free` | `q6etie`, with induction on written words |
| `pre_tie`, `post_tie` | `Q6Free` | induction on `EvL`: a congruence of `Least` carried behind, in front of, an even number of letters |
| `qeq_tie` | `Q6Free` | induction on `QEq` |
| `front_rel`, `back_rel` | `Q6Free` | cases on `QRel`: a relation of `Q6` in front of, behind, a word |
| `qstep_tie` | `Q6Free` | cases on `QStep`: one relation of `Q6` at two places of a string of odd length |
| `front_cube`, `back_cube`, `front_sq`, `back_sq` | `Q6Free` | cases on the model's letters `G`: the cube clause and the sixth powers in front of and behind a word; each case a chain of the rules |
