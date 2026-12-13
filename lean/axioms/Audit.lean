module

import AuditCmd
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
import all NF3Steps
import all Move3Steps
import all Pairs3Steps
import all NF3FormSteps

/-! The audit of the kernel folders `ternary/` and `letters/` and of `steps/`: every constant depends on no axiom, and
no theorem names a recursor. Then their shape, read from Lean's environment (`#shape`): each module's imports, its
theorems, and any constant that is not a theorem or a safe definition of a term that is not a proof; `check.sh`
reads its output. -/

#audit Tri3 NF3 Move3 Pairs3 Cube3 Flat3 Twelve3 Levels3
#audit Letters3 Centre3 Return3 Turn3 Norm3 Read3 Rung3 Shell4 Nest3
#audit NF3Steps Move3Steps Pairs3Steps NF3FormSteps
#shape Tri3 NF3 Move3 Pairs3 Cube3 Flat3 Twelve3 Levels3 Letters3 Centre3 Return3 Turn3 Norm3 Read3 Rung3 Shell4 Nest3
  NF3Steps Move3Steps Pairs3Steps NF3FormSteps
