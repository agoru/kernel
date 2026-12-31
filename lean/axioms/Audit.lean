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

/-! The audit of the kernel `ternary/`: every constant depends on no axiom, and no theorem names a recursor. `check.sh`
reads its output. -/

#audit Prelude3 Q6 Q6Rows Q6Hub Q6Braid Q6Tower Q6Merge Q6Scale Q6Turns Q6Levels5 Q6Meet9 Q6Frame5 Q6Colour Q6Cubes Q6Quot
