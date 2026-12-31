# The metatheorems in Lean

Statements about what the laws derive, and models in which a congruence fails, compiled in Lean 4.35.0 with no axiom.
They are of another kind than the derivations of `../lean/`: the files here use Lean's core library, inductive types and
induction, on words, on strings and on derivations. No file of `../lean/` imports one of them, and the derivations use
no metatheorem. The article's appendix on the formalization says which of its metatheorems are compiled and which stay on
paper.

The laws are read in an eleven-law form: compatibility in the middle place, cancellation in the two outer places, the
meet of two congruences, one link of associativity, and the six cube clauses. The prelude, `../lean/prelude/Prelude.lean`,
writes twelve laws. The two forms hold of the same relations. `base/Twelve.lean` derives each from the other,
`models/MetaTwelve.lean` says so of derivations and of derived rules (`lines_iff`, `chain_iff`, `implies_iff`), and
`monoid/Least12.lean` of the least relation, with premises too (`least12_iff`, `least12P_iff`). There the main statements
stand over the twelve: `q6_free12`, that they derive exactly the equalities of the monoid `Q6`, and `group_reading12`, that
with finitely many premises they derive exactly the equalities of its group with the premises as further relations.

- `base/`: the words of the three letters, the cube law and the law of the dual braid monoid with what is derived from
  them, and the prelude as one structure.
- `monoid/`: the monoid `Q6` and its group. The classes and their number, the group reading, the invariant over an
  involutory quandle at every odd exponent, the group modulo the sixth power as an amalgam and its endomorphisms, the
  embedding of the dual braid monoid, and what one premise of three letters gives.
- `models/`: what no derivation and no derived rule gives, each by a model, most of them in permutations.

Each file says at its head what it states. The files of `monoid/` are headed `Bridge`: they lead from the least relation
that holds the laws to the monoid `Q6`, its group and their models. The declarations are in the namespaces
`Tristar3.Bridge` and `Tristar3.Meta`.

`python3 -I check.py [WORK]` reads the files, builds them and audits every constant for axioms, and ends in
`META LEAN: ALL GOOD`. `lake build` builds them as a Lake project of its own. Both need Lean 4.35.0 (`lean-toolchain`) and
no library.
