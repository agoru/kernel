module

import ScanCmd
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

/-! The scan of the kernel's theorems compiled over a variable sort of words (`prelude/gen_kernel.py`), which
`prelude/check.sh` reads to check the readings of `SixRead` against them. Built by `prelude/check.sh` with the kernel's
copies over a variable sort on its path, not the kernel of `ternary/`. -/

#scanBinders Q6 Q6Braid Q6Colour Q6Scale Q6Levels5 Q6Cubes Q6Frame5 Q6Rows Q6Hub Q6Meet9 Q6Merge Q6Quot Q6Tower Q6Turns
