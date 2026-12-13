module

import AuditCmd
import all Init.Prelude
import all Init.Core
import all Init.Data.Nat.Basic
import all Init.Data.List.Basic
import all Tri3
import all NF3
import all Move3
import all Pairs3
import all NF3Steps
import all Move3Steps
import all Pairs3Steps
import all Free3
import all Insert3
import all Count3
import all Central3
import all OddPart
import all Starred3
import all Strings16
import all Read16
import all Rho3
import all String3

/-! The bridge: every constant of its ten modules depends on no axiom. The bridge imports Lean's core library and
declares inductive types, so its recursors are not read. It reads the kernel through `steps/` (`Move3Steps`,
`Pairs3Steps`), audited with the kernel in `Audit.lean`. -/

#auditBridge Free3 Insert3 Count3 Central3 OddPart Starred3 Strings16 Read16 Rho3 String3
