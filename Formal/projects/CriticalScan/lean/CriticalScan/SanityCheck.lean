module

import CriticalScan.Defs
import Mathlib.Tactic

namespace CriticalScan.Sanity
open OutletScan

example : ceiling 3 = 13 ∧ ceiling 4 = 29 ∧ ceiling 5 = 51 := by decide +kernel
example : loss 3 = 1 ∧ loss 4 = 2 ∧ loss 5 = 4 := by decide +kernel
example : (candidates 0 (0 : Vec 3) (1/2)).card = 1 := by decide +kernel

example : Next 5 (scan (n:=3) (fun i => if i = 0 then 1 else 2)) := by
  refine ⟨_,⟨?_,0,fun i => sub_self _⟩,0,?_,fun i hi => ?_⟩
  · decide +kernel
  · decide
  · simp [hi]

end CriticalScan.Sanity
