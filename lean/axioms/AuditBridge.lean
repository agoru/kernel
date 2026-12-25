module

import AuditCmd
import all Init.Prelude
import all Init.Core
import all Init.Data.Nat.Basic
import all Init.Data.List.Basic
import all Prelude3
import all Tri3
import all NF3
import all Move3
import all Pairs3
import all Q6
import all NF3Steps
import all Move3Steps
import all Pairs3Steps
import all OStr
import all Free3
import all Insert3
import all Count3
import all String3
import all Least3
import all Path3
import all Q6Cancel
import all Q6Model
import all Q6Count
import all Q6Free
import all Least11
import all MergeInj
import all Q6Number
import all Group0
import all Endo
import all Solvable
import all Amalgam
import all Quandle
import all Premise
import all Invariant
import all Scales
import all Three
import all Perms

/-! The bridge: every constant of its modules depends on no axiom, and no constant that its text declares binds
a variable whose type holds a family (a proposition, a predicate or a relation, at any arity, or one held inside an
inductive type) in its type. It reads the types alone, not a definition's value nor a relation valued in `Bool`: a
result is the bridge's by where it is written. The bridge reads Lean's core library and declares inductive types, so its
recursors are not read. It reads `braid/` through `steps/` (`Move3Steps`, `Pairs3Steps`), and the kernel's cube law `Q6`
of `ternary/`, each audited in `Audit.lean`. -/

#auditBridge OStr Free3 Insert3 Count3 String3 Least3 Path3 Least11 Q6Cancel Q6Model Q6Count
  MergeInj Q6Number Group0 Endo Solvable Amalgam Quandle Premise Invariant Scales Three Perms
  Q6Free
