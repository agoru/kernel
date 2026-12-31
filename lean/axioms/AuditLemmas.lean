module

import AuditCmd
import all Core
import all Frame
import all Rules
import all Spine
import all SpineSix
import all SpinePow
import all SpineShift
import all SpineFrames
import all SpineCentre
import all SpineTurns
import all SpineMirror
import all SpinePad
import all SixSpine
import all FrameCubes
import all FrameFifths
import all SpineTwin

/-! The audit of `lemmas/`, run by `lemmas/check.sh` on the prelude's modules built by `prelude/check.sh`: every
constant of the general lemmas and of their corollaries depends on no axiom, and no theorem names a recursor (`#audit`,
`AuditCmd`). -/

#audit Core Frame Rules
#audit Spine SpineSix SpinePow SpineShift SpineFrames SpineCentre SpineTurns SpineMirror SpinePad SixSpine
#audit FrameCubes FrameFifths SpineTwin
