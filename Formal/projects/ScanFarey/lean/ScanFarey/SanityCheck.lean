module

import ScanFarey.Defs
import Mathlib.Tactic

namespace ScanFarey.Sanity

example : radius 12 3 1 = 35/72 := by norm_num [radius]
example : radius 24 3 1 = 71/144 := by norm_num [radius]
example : radius 36 3 1 = 107/216 := by norm_num [radius]

def emptyWord : Placement 4 2 := fun _ => 0
example : ¬ Clear emptyWord 1 := by
  intro h
  have e := h 0 0 1 (by decide)
  norm_num [emptyWord] at e

end ScanFarey.Sanity
