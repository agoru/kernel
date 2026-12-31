module

import AuditCmd
import all ApartCollapse
import all Interp
import all Simplex
import all Hosts
import all HostBonds
import all CubeClosings
import all LinearLevels
import all ClosingDown
import all MetaMirror
import all MetaClose
import all MetaInst
import all Pal
import all BackChains
import all CubeCancel
import all GroupReading
import all GroupRules
import all Readings
import all ApartForms
import all BondRules
import all Copies
import all HeapBlocks
import all LetterTrade
import all LettersApart
import all Levels
import all MergeMoves
import all Moves
import all Normal
import all Turns
import all Split11
import all SplitConv
import all ChiKernel
import all Star
import all Tetra
import all BraidSquares
import all ClosingPairs
import all CollapseCubes
import all CollapseForms
import all MirrorThree
import all Collapse5
import all ClosingSteps
import all CollapseAtCubes
import all CollapseAtFifths
import all LayerRules
import all PlaceRules
import all ReadBackwards
import all TowerRules

/-! The audit of `results/`, run by `results/check.sh` on the modules of the prelude and of the lemmas built before it:
every constant depends on no axiom, and no theorem names a recursor (`#audit`, `AuditCmd`). -/

#audit ApartCollapse Interp Simplex Hosts HostBonds CubeClosings ClosingDown
#audit MetaMirror MetaClose MetaInst Pal BackChains CubeCancel GroupReading GroupRules Readings
#audit Split11 SplitConv
#audit ChiKernel
#audit Star Tetra BraidSquares LinearLevels
#audit ApartForms BondRules Copies HeapBlocks LetterTrade LettersApart Levels MergeMoves Moves Normal
#audit Turns
#audit ClosingPairs CollapseCubes CollapseForms MirrorThree
#audit Collapse5
#audit ClosingSteps CollapseAtCubes CollapseAtFifths LayerRules PlaceRules ReadBackwards TowerRules
