module

import ScanForms
import all NativeSteps
import all NativeMerge
import all NativeReadback
import all NativeScale
import all NativeLoads
import all NativePeriod
import all NativeFrame7
import all NativeSelfSim
import all NativeCubeShell
import all NativeJ
import all NativeCubes
import all NativeTwin
import all NativeTwinMirror
import all NativeCycle
import all NativeCycleMirror
import all NativeOneAction
import all NativeSelfPlace
import all NativeOutNest
import all NativeNestOne
import all NativeBraidLaw
import all NativeBraidMerge
import all NativeShellFold
import all NativeShellWalk
import all NativeEmerge
import all NativeShellLaw
import all NativeMergeCycle
import all NativeCollapse
import all NativeCollapseWords
import all NativeCollapseContexts
import all NativeFloor
import all NativeOneThree

/-! The scan of the theorems of `native/` (`#scanForms`, ScanForms.lean), which `native/gen_read.py` reads to write their
readings over the prelude's lines. Built by `native/check.sh` with the modules of `native/` and the kernel's modules over a
variable sort on its path. -/

#scanForms NativeSteps NativeMerge NativeReadback NativeScale NativeLoads NativePeriod NativeFrame7 NativeSelfSim NativeCubeShell NativeJ NativeCubes NativeTwin NativeTwinMirror NativeCycle NativeCycleMirror NativeOneAction NativeSelfPlace NativeOutNest NativeNestOne NativeBraidLaw NativeBraidMerge NativeShellFold NativeShellWalk NativeEmerge NativeShellLaw NativeMergeCycle NativeCollapse NativeCollapseWords NativeCollapseContexts NativeFloor NativeOneThree
