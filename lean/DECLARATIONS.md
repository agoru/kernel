# The declarations of the article

The map from the statements of the article to the Lean declarations that prove them, and the files with the theorems
each holds. Statements are named by their labels; [the last table](#the-labels) gives the number of each in the
article. A [Lean] or [Lean, bridge] mark on a statement of the starred writing means that the declaration states its
image under rho (the article, the starred writing; `lem:rhomaps` for the turn, the evaluation, a presentation and the
duality).

## Statements that cite several declarations

| statement | file | declarations |
|---|---|---|
| `prop:nest`, the status of the nesting tie | `Nest3`; `String3`, `Pairs3Steps` | `CenTie`, `cen_keeps`, `cen_side`, `LiftTie`, `cen_lift`, `lift_star`; `etie_ev`, `ev_etie`, `etie_string`, `tie_of_string`, `nest_of_string`, `nest_dual_of_string`, `ecomb_of_spelled` |
| `prop:rho`, the map rho | `Rho3` | `rho`, `rhoM`, `dualW`, `rhoM_dual`, `rho_tri_dual`, `rho_rho`, `rho_dual`, `rho_tdual`, `rho_plain`, `rho_starred`, `rho_iff`, `rho_iffS`, `ttie_dual`, `KTie`, `ktie_ttie`, `ttie_ktie`, `rho_kernel` |
| `thm:kernel`, the kernel's classes are the odd part of M | `Rho3`, `Free3` | `kernel`, `free`, `frame_ACB`, `ev_rho_tri`, `free_starred` |
| `thm:meets`, the braid relations | `Tri3` | `meet_xz`, `meet_xy`, `meet_yz`, `tristar_xz`, `tristar_zz` |
| `thm:turn`, the turn of the centre | `Tri3` | `turn_x`, `turn_z`, `turn_y` |
| `thm:lap` (3), three undo steps | `Centre3` | `undo3_meet`, `odnu3_meet`: the names follow the starred reading; the plain statements are (xz)^3 ~ (zx)^3 and its dual |
| `thm:fibre`, the lap as the fibre | `Tri3` | `lap_xy`, `lap_xz`, `lap_yz`, `one_lap`, `lap_central_x`, `lap_central_y`, `lap_central_z`, `turn_x`, `turn_y`, `turn_z` |
| `thm:free`, the free model | `Tri3`; `NF3Steps`, `Move3Steps`; `Free3` | `tF_*`, `tB_*`, `tbpair`, `tpush`; `move_tie`, `joined_tie`, `tied_of_joined`, `comb_of_spelled`; `step_move`, `meq_joined`, `ev_tie`, `tie_ev`, `free`, `frame_ACB` |
| `cor:counts`, the classes at every count | `Count3` | `class_iff`, `class_mem`, `class_hit`, `normals_nd`, `normals_len`, `nfw_ev`, `nfw_tied` |
| `thm:cycles`, the cycle of a word | `Rung3` | `cyc_all`, `Cyc.rot`, `Cyc.turns`, `cyc_steps`, `cyc_lap` |
| `thm:rungs`, the rungs | `Rung3` | `half_l1` to `half_r3`, `rung1`, `rung2`, `rung3`, `lap_shift` |
| `rem:levels`, the level map | `Levels3` | `plain_rung2_xy`, `plain_rung2_xz`, `plain_rung2_yz`, `prot` |
| `prop:triads`, the three squares and the lap | `Rung3` | `pure1`, `pure2`, `pure3` |
| `thm:bonds`, the bonds of the shell of four | `Shell4` | `whole_e`, `whole_f`, `whole_e'`, `whole_f'`, `bond1_right`, `bond1_left`, `bond2_right`, `bond2_left` |
| `thm:flat`, the flat shell | `Cube3`, `Flat3` | `cube_row_x`, `cube_row_y`, `cube_row_z`, `row_cube_x`, `row_cube_y`, `row_cube_z`; `FlatTie`, `fclose_x`, `fclose_y`, `fclose_z`, `fclose_dual_xz`, `fclose_dual_xz'`, `fclose_dual_y`, `fclose_dual_y'`, `ftie`, `flat_x`, `flat_y`, `flat_z` |
| `prop:sixm`, the closings at n = 6m | `Cube3`, `Twelve3` | `six_rows_x`, `six_rows_y`, `six_rows_z`; `TwelveTie`, `wclose_*`, `wclose_back_*`, `wclose_dual_*`, `wclose_comb_*`, `wtie`, `twelve_x`, `twelve_y`, `twelve_z` |
| `thm:nf`, the normal form | `NF3FormSteps` | `nf_spelled`, `nf_all`, `prepend`, `base_all`, `base3_all`, `base4_all`, `nf_chain`, `nf_delta`, `chain_leg`, `chain_step` |
| `lem:strings`, the sixteen ties | `Starred3`, `Strings16` | `OT`, `tie_evK`, `ocomb_of_spelledS`, `combK_dec`, `keq_tie`, `ev_tieK`, `freeK`, `frameK_ACB` |

## The files

The numbers count the theorems of each file, structural lemmas (legs, written words, dualities) and restatements
with the results; they measure the files, not the results. The kernel folders hold 540 theorems, `steps` 24 and the
bridge 322.

| folder | file | theorems | content |
|---|---|---|---|
| `ternary` | `Tri3` | 77 | words, the positive tie and its rules, the frame's duality, the centre tie; the braid relations, the TriStar word, the turn, the lap and its centrality, both orientations (`thm:meets`, `thm:turn`, `thm:lap`, `thm:fibre`) |
| | `NF3` | 72 | undo and odnu as ties of the centre; the steps of the normal form at a generic tail (`thm:laws`, `thm:nf`) |
| | `Move3` | 8 | the clauses that the moves of the presentation of M read (`thm:free`) |
| | `Pairs3` | 28 | the ties with one centre; the centre tie at the six orders of its legs (`sec:onecentre`) |
| | `Cube3` | 9 | the cube sss and the row bsa, each the other's complement to the lap; s^6 bsa bsa two laps (`thm:flat`, `prop:sixm`) |
| | `Flat3` | 23 | the flat tie: the closings sss ~ bsa as clauses, their duality, s^6 ~ lap (`thm:flat`) |
| | `Twelve3` | 35 | the tie of twelve legs: the closings (bsa)^2 ~ s^6 before and after every word, their duality, s^12 ~ d^6 (`prop:sixm`) |
| | `Levels3` | 19 | the turns of the legs, the rotation of the frame, the level maps (`rem:levels`) |
| `letters` | `Letters3` | 17 | words written from three legs, the positive tie |
| | `Centre3` | 51 | the centre tie; the braid relations, the crossings, the lap at every written word (`lem:pair-reverses`) |
| | `Return3` | 7 | the tie with the cancellation of a first place |
| | `Turn3` | 14 | the turn of a word, the crossing at every word, the tie as its own dual (`thm:cross`, `thm:sdleg`) |
| | `Norm3` | 17 | the legs, the frames, and a step of the centre passing two legs |
| | `Read3` | 36 | reading back; the moves kept both ways; the middle place read twice (`def:rtie`, `rem:moves`, `prop:readback-nogo`) |
| | `Rung3` | 62 | the rungs, the triads of pairs, the cycles, the lap read back (`thm:rungs`, `prop:triads`, `thm:cycles`) |
| | `Shell4` | 42 | four TriStars on four vertices, in the plain writing; the centre of the whole; the bonds (`thm:bonds`) |
| | `Nest3` | 23 | the tie of the centre alone and with the lift; the invariant that the centre alone keeps (`prop:nest`) |
| `steps` | `NF3Steps` | 5 | the right comb of a written word (`thm:free`) |
| | `Move3Steps` | 5 | the moves of the presentation of M carried into a word, words joined by moves tied (`thm:free`) |
| | `Pairs3Steps` | 4 | the right comb by the nesting tie (`prop:nest`) |
| | `NF3FormSteps` | 10 | the normal form at every count (`thm:nf`) |
| `bridge` | `Free3` | 34 | the evaluation in M; the free model, both halves (`prop:ev`, `thm:free`) |
| | `Insert3` | 35 | the insertion, NF, its uniqueness; the cancellation (`lem:insert`, `cor:cancel`) |
| | `Count3` | 42 | the evaluation of a chain and of a normal form; the classes at every count (`lem:greedy`, `cor:counts`) |
| | `Central3` | 31 | Z(M); the steps that commute with every word (`lem:central`, `cor:centre`) |
| | `OddPart` | 35 | the odd part of a presented monoid with an anti-involution (`lem:oddpart`) |
| | `Strings16` | 37 | the coloured strings; the free model of the 16 ties, both halves (`lem:strings`) |
| | `Read16` | 39 | the insertion and the normal strings of the 16; the cancellation; the reading back in the three places |
| | `Starred3` | 28 | the starred writing of the ties that `Strings16` and `Read16` read; the right comb in it (`lem:strings`) |
| | `String3` | 9 | the nesting tie ties exactly the words of one string (`prop:nest`) |
| | `Rho3` | 32 | the map rho, its mirror and D; the two transports; the kernel's tie as written (`prop:rho`, `thm:kernel`) |

Here d is the centre and lap = d^3.

## The labels

The labels used in `lean/` and `checks/`, and the number each carries in the article:

| label | in the article |
|---|---|
| `comp:count3` | Computation 4.3 |
| `comp:etie-free` | Computation 2.12 |
| `comp:free` | Computation 6.6 |
| `comp:twoletter` | Computation 4.2 |
| `cor:cancel` | Corollary 6.9 |
| `cor:centre` | Corollary 6.11 |
| `cor:counts` | Corollary 6.8 |
| `def:rtie` | Definition 3.5 |
| `def:words` | Definition 2.1 |
| `lem:central` | Lemma 6.10 |
| `lem:greedy` | Lemma 6.3 |
| `lem:insert` | Lemma 6.7 |
| `lem:oddpart` | Lemma 6.5 |
| `lem:pair-reverses` | Lemma 3.4 |
| `lem:rhomaps` | Lemma 2.8 |
| `lem:strings` | Lemma 2.13 |
| `prop:actdual` | Proposition 4.8 |
| `prop:cancel` | Proposition 4.11 |
| `prop:ev` | Proposition 6.1 |
| `prop:nest` | Proposition 2.3 |
| `prop:readback-nogo` | Proposition 3.7 |
| `prop:rho` | Proposition 2.6 |
| `prop:sixm` | Proposition 8.12 |
| `prop:triads` | Proposition 5.5 |
| `prop:unitclosing` | Proposition 8.3 |
| `rem:atilde` | Remark 4.10 |
| `rem:levels` | Remark 5.4 |
| `rem:moves` | Remark 3.6 |
| `sec:neighbours` | Section 6.5 |
| `sec:onecentre` | Section 3.3 |
| `sec:shells` | Section 8 |
| `tab:neighbours` | Table 2 |
| `thm:bonds` | Theorem 7.2 |
| `thm:cross` | Theorem 4.7 |
| `thm:cycles` | Theorem 5.2 |
| `thm:fibre` | Theorem 5.1 |
| `thm:flat` | Theorem 8.10 |
| `thm:free` | Theorem 6.4 |
| `thm:kernel` | Theorem 2.9 |
| `thm:lap` | Theorem 4.9 |
| `thm:laws` | Theorem 4.5 |
| `thm:meets` | Theorem 4.1 |
| `thm:nf` | Theorem 6.2 |
| `thm:rungs` | Theorem 5.3 |
| `thm:sdleg` | Theorem 4.4 |
| `thm:turn` | Theorem 4.6 |
