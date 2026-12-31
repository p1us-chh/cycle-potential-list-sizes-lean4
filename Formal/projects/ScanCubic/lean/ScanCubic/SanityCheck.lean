module

import ScanCubic.Defs
import Mathlib.Tactic

namespace ScanCubic.Sanity
open OutletScan

example : lowerCount 4 = 17 := by decide +kernel
example : centered 6 (cutoff 2) = 3 := by decide +kernel
example : centered 6 (cutoff 3) = 9 := by decide +kernel
example : (missed (fun _ : ZMod 4 => 0) 1).card = 5 := by decide +kernel
example : cutoff 2 = 1/4 := by norm_num [cutoff]

end ScanCubic.Sanity
