module

import AuditCmd
import all Prelude3
import all Q6
import all Q6Rows
import all Q6Hub
import all Q6Braid
import all Q6Tower
import all Q6Merge
import all Q6Scale
import all Q6Turns
import all Q6Levels5
import all Q6Meet9
import all Q6Frame5
import all Q6Colour
import all Q6Cubes
import all Q6Quot
import all Tri3
import all NF3
import all Move3
import all Pairs3
import all Cube3
import all Twelve3
import all Levels3
import all Posits3
import all Twist3
import all Letters3
import all Centre3
import all Turn3
import all Norm3
import all Read3
import all Rung3
import all Nest3
import all NF3Steps
import all Move3Steps
import all Pairs3Steps

/-! The audit of the kernel `ternary/`, of `braid/` and of `steps/`: every constant depends on no axiom, and no theorem
names a recursor. `check.sh` reads its output. -/

#audit Prelude3 Q6 Q6Rows Q6Hub Q6Braid Q6Tower Q6Merge Q6Scale Q6Turns Q6Levels5 Q6Meet9 Q6Frame5 Q6Colour Q6Cubes Q6Quot
#audit Tri3 NF3 Move3 Pairs3 Cube3 Twelve3 Levels3 Posits3 Twist3
#audit Letters3 Centre3 Turn3 Norm3 Read3 Rung3 Nest3
#audit NF3Steps Move3Steps Pairs3Steps
