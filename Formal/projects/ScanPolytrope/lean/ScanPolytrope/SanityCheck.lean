module

import ScanPolytrope.Defs
import Mathlib.Tactic

namespace ScanPolytrope.Sanity

example : Spacing 6 (2/3) 3 := by norm_num [Spacing]
example : Spacing 4 (9/10) 4 := by norm_num [Spacing]
example : total 6 1 3 = 144 := by decide
example : total 4 2 2 = 90 := by decide
example : threshold 6 1 3 = 15 := by decide
example : threshold 6 1 1 = 12 := by decide

end ScanPolytrope.Sanity
