module

import RampFamily.Defs

namespace RampFamily.Sanity

example : Close (2 : ZMod 5) 0 1 0 := by decide
example : Close (4 : ZMod 7) 3 2 1 := by decide
example : ¬ Close (2 : ZMod 4) 0 3 1 := by decide
example : ceiling 5 = 5 ∧ ceiling 7 = 4 ∧ ceiling 9 = 3 := by decide

end RampFamily.Sanity
