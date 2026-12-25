module

import AuditCmd
import all Apart
import all ApartCollapse
import all Interp
import all Simplex
import all Layout
import all Hosts
import all HostBonds
import all CubeClosings
import all CubeTurns
import all CubeShadows
import all TurnHosts
import all LinearLevels
import all LevelsFrame
import all Helices
import all ClosingDown
import all ClosingEquiv
import all MetaMirror
import all MetaClose
import all MetaInst
import all Pal
import all AptChains
import all BackChains
import all CubeCancel
import all GroupReading
import all Readings
import all Split11
import all SplitConv
import all ChiKernel
import all CollapseL1
import all CollapseForms
import all CollapseFrames
import all Places1
import all Places2
import all Places3
import all Places4
import all Places5
import all Places6
import all Places7
import all Places8
import all Mirror3Ties
import all Mirror3
import all Collapse5C2_Stage1
import all Collapse5C2_Item3
import all Collapse5C2_Item4
import all Collapse5C2_Item5
import all Collapse5C2_Item6
import all Collapse5C2_Item7
import all Collapse5C2_Item8
import all Collapse5C2_Item9
import all Collapse5C2_Item10
import all Collapse5C2_Item11
import all Collapse5C2_Item12
import all Collapse5C2_Item13
import all Collapse5C2_Item14
import all Collapse5C2_Letters
import all Collapse5C6_Stage1
import all Collapse5C6_Item3
import all Collapse5C6_Item4
import all Collapse5C6_Item5
import all Collapse5C6_Item6
import all Collapse5C6_Item7
import all Collapse5C6_Item8
import all Collapse5C6_Item9
import all Collapse5C6_Item10
import all Collapse5C6_Item11
import all Collapse5C6_Item12
import all Collapse5C6_Item13
import all Collapse5C6_Item14
import all Collapse5C6_Letters
import all Collapse5
import all Star
import all Tetra
import all BraidSquares

/-! The audit of `results/`, run by `results/check.sh` on the modules of the prelude and of the lemmas built before it,
and on the files its generators write into the work folder (`CollapseL1`, the places, `Mirror3Ties` and `Mirror3`,
the chains of the collapse at length five `Collapse5C2_*` and `Collapse5C6_*`):
every constant depends on no axiom, and no theorem names a recursor (`#audit`, `AuditCmd`). The chains `P_*` and `Q_*`
that `Mirror3` imports are read through it: `#print axioms` at each of its theorems reads every constant it rests
on. -/

#audit Apart ApartCollapse Interp Simplex Layout Hosts HostBonds CubeClosings ClosingDown ClosingEquiv
#audit MetaMirror MetaClose MetaInst Pal AptChains BackChains CubeCancel GroupReading Readings
#audit Split11 SplitConv
#audit ChiKernel CollapseL1 CollapseForms CollapseFrames Places1 Places2 Places3 Places4
#audit Places5 Places6 Places7 Places8 Mirror3Ties Mirror3
#audit Collapse5C2_Stage1 Collapse5C2_Item3 Collapse5C2_Item4 Collapse5C2_Item5 Collapse5C2_Item6 Collapse5C2_Item7
#audit Collapse5C2_Item8 Collapse5C2_Item9 Collapse5C2_Item10 Collapse5C2_Item11 Collapse5C2_Item12 Collapse5C2_Item13
#audit Collapse5C2_Item14 Collapse5C2_Letters Collapse5C6_Stage1 Collapse5C6_Item3 Collapse5C6_Item4 Collapse5C6_Item5
#audit Collapse5C6_Item6 Collapse5C6_Item7 Collapse5C6_Item8 Collapse5C6_Item9 Collapse5C6_Item10 Collapse5C6_Item11
#audit Collapse5C6_Item12 Collapse5C6_Item13 Collapse5C6_Item14 Collapse5C6_Letters Collapse5
#audit Star Tetra BraidSquares CubeTurns CubeShadows TurnHosts LinearLevels LevelsFrame Helices
