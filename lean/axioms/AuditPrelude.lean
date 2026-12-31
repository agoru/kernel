module

import AuditCmd
import all Q6
import all Q6Braid
import all Q6Colour
import all Q6Scale
import all Q6Levels5
import all Q6Cubes
import all Q6Frame5
import all Q6Rows
import all Q6Hub
import all Q6Meet9
import all Q6Merge
import all Q6Quot
import all Q6Tower
import all Q6Turns
import all Prelude
import all Nine
import all RGRules
import all Base6
import all Orb3
import all TriB
import all TriC
import all Any3
import all Exchanges
import all Parts
import all SixRead
import all Places
import all Closing
import all Ties
import all ENative
import all ENativeSix1

/-! The audit of `prelude/`, run by `prelude/check.sh` with the kernel's copies over a variable sort of words on its
path, not the kernel of `ternary/`: every constant of the copies, of the prelude and of what is read over it depends on
no axiom, and no theorem names a recursor (`#audit`, `AuditCmd`). -/

#audit Q6 Q6Braid Q6Colour Q6Scale Q6Levels5 Q6Cubes Q6Frame5 Q6Rows Q6Hub Q6Meet9 Q6Merge Q6Quot Q6Tower Q6Turns
#audit Prelude Nine RGRules Base6 Orb3 TriB TriC Any3 Exchanges Parts SixRead Places Closing Ties
#audit ENative ENativeSix1
