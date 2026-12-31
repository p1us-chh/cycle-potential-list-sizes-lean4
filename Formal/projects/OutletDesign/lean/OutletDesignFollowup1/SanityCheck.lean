module

import OutletDesignFollowup1.Target

namespace OutletDesignFollowup1.Sanity
open OutletDesign

def s : Finset (ZMod 6) := {0,3}
def t : Vec (ZMod 6) := fun i => if i ∈ s then 0 else 1/6

example : cost 6 3 1 0 = 1/12 ∧ cost 6 4 1 0 = 1/6 := by
  norm_num [cost]

example : Grounded (cycle 6) s (uniform 6) t ∧
    sweep (cycle 6) (uniform 6) t 0 = 1/2 := by
  have hh (u : Vec (ZMod 6)) (i : ZMod 6) :
      lap (cycle 6) u i = 2*u i - u (i+1) - u (i-1) := by
    have h₁ (j : ZMod 6) : i = j+1 ↔ j = i-1 := by rw [eq_sub_iff_add_eq,eq_comm]
    simp only [lap,cycle,h₁,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  unfold Grounded
  refine ⟨⟨fun i hi => by simp [t,hi],?_⟩,?_⟩
  · intro i
    rw [hh]
    intro hi
    have ha : ∀ j : ZMod 6, j ∉ s → j=1 ∨ j=2 ∨ j=4 ∨ j=5 := by decide
    rcases ha i hi with rfl|rfl|rfl|rfl <;> simp +decide [t,uniform] <;> norm_num
  · rw [sweep,hh]
    simp +decide [uniform,t]
    norm_num

example : ¬ Covers s 2 := by
  intro hc
  obtain ⟨k,hk,hm⟩ := hc 2
  interval_cases k <;> revert hm <;> decide

end OutletDesignFollowup1.Sanity
