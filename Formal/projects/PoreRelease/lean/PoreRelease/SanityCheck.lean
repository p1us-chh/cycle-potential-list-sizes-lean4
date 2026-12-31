module

import PoreRelease.Defs
import Mathlib.Tactic

namespace PoreRelease.Sanity

private def triangle : Moments 3 where
  mobile j i := if i = j then 0 else 2
  bound j i := if i = j then 1 else 3
  mobile₂ j i := if i = j then 0 else 10
  bound₂ j i := if i = j then 2 else 16

example : Solves (fun _ => 1) 1 1 0 triangle := by
  unfold Solves Outlet lap triangle
  decide +kernel

example : (mean triangle, variance triangle) = (4/3, 44/9) := by
  unfold variance mean triangle
  decide +kernel

example : ¬ Solves (fun _ => 1) 1 1 1 triangle := by
  intro h
  have h0 := (h 0).2.1.1
  norm_num [triangle, lap] at h0

example : predictedMean 3 3 2 (1/2) = 13/2 := by
  norm_num [predictedMean, retardation, delay]

example : baseline 3 3 1 1 0 = 44/9 := by
  norm_num [baseline, predictedMean, retardation, delay]

end PoreRelease.Sanity
