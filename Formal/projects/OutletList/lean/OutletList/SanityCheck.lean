module

import OutletList.Target
import Mathlib.Tactic

namespace OutletList.Sanity
open OutletList

example : peak 35 = 5 ∧ peak 14 = 4 ∧ peak 8 = 3 := by
  norm_num [peak]
example : Reach 14 6 (3/14) 4 := by
  exact Or.inr ⟨7,2,by norm_num,by norm_num,rfl,by norm_num,
    by norm_num [Budget,RampFamily.ceiling]⟩
example : ¬ Budget 7 2 5 4 := by norm_num [Budget,RampFamily.ceiling]
example : Reach 9 3 (1/6) 3 := by
  exact Or.inr ⟨3,3,by norm_num,by norm_num,rfl,by norm_num,
    by norm_num [Budget,RampFamily.ceiling]⟩

-- Regression check on the scope of the equivalence.
open OutletScan
example (joint : Joint 3 0 0) (A : Finset (Load 3)) (h : (fun _ => 1) ∈ A) :
    ¬ ∃ z : Vec 3, A ⊆ recover 0 z 0 := by
  intro hz
  have bad : units (n:=3) (fun _ => 1) = 0 := ((joint A).mp hz).1 _ h
  exact (by decide +kernel : units (n:=3) (fun _ => 1) ≠ 0) bad

end OutletList.Sanity
