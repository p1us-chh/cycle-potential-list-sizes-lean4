module

import PoreReleaseFollowup1.Defs
import Mathlib.Tactic

namespace PoreReleaseFollowup1.Sanity
open PoreRelease

example : units (mechanical 6 3) = 3 := by unfold units mechanical; decide +kernel
example : units (mechanical 5 12) = 12 := by unfold units mechanical; decide +kernel

example : Balanced (mechanical 5 7) 7 := by
  unfold Balanced window mechanical
  decide +kernel

private def clump : Load 6 := fun i => if i = 0 then 3 else 0

example : ¬ Balanced clump 3 := by
  intro h
  have e := h 1 0
  have t : window clump 0 1 = 3 := by unfold window clump; decide +kernel
  have v : (1 : ZMod 6).val = 1 := by decide
  rw [v, t] at e
  omega

example : defect clump 3 1 = 6 := by unfold defect window clump; decide +kernel

example : minimumVariance 6 3 1 1 0 = 2095/64 := by
  unfold minimumVariance baseline weight arc remainderCost predictedMean retardation delay
  decide +kernel

end PoreReleaseFollowup1.Sanity
