module

import ScanSaturation.Defs
import Mathlib.Tactic

namespace ScanSaturation.Sanity
open OutletScan CriticalScan

example : units (reserve 4 5) = 5 := by decide +kernel
example : edgeFloor (fun i : ZMod 4 => (i.val : ℚ)/8) 3 = 1 := by decide +kernel
example : edgeFloor (fun i : ZMod 4 => (i.val : ℚ)/8) 0 = -1 := by decide +kernel
example : (4 : ℚ)*2*(1-2*(7/16)) = 1 := by norm_num

example : ¬ Grid 6 2 := by
  intro h
  exact h 1 (by decide) 4 (by decide) (by decide) (by decide)

end ScanSaturation.Sanity
