module

import AuditDeep
import all Tri3
import all NF3
import all Move3
import all Pairs3
import all Cube3
import all Flat3
import all Twelve3
import all Levels3
import all Letters3
import all Centre3
import all Return3
import all Turn3
import all Norm3
import all Read3
import all Rung3
import all Shell4
import all Nest3

/-! The core gate of `check.sh`: every theorem of the kernel folders `ternary/` and `letters/`, marked by what it rests
on through every constant it uses (the marks of `AuditDeep.lean`). `check.sh` fails if one carries any of the marks
`REC` to `EMPTY`: a recursor (`REC`), `Nat` or `List` (`NAT`), a one-step inductive type (`STEP`), an abstract carrier
with unary maps or a pair join (`MAPS`, `PAIR`, `CARRIER`), a least predicate that `leastKind` classes one-step
(`ONESTEP`, counting the premises of a clause as written, so a step premise written twice is not marked), an empty
quantifier
(`EMPTY`: the Church `∀ (P : Prop), P`, and every denial or emptiness written with it); and if the modules read here,
as Lean reports them, are not the files of the two folders. -/

#deep Tri3 NF3 Move3 Pairs3 Cube3 Flat3 Twelve3 Levels3 Letters3 Centre3 Return3 Turn3 Norm3 Read3 Rung3 Shell4 Nest3
