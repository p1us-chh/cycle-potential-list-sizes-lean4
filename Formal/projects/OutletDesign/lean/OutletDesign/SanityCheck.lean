module

import OutletDesign.Target

namespace OutletDesign.Sanity

def c : Weights (Fin 3) := fun i j => if i = j then 0 else 1
def ρ : Vec (Fin 3) := fun _ => 1/3
def t : Vec (Fin 3) := fun i => if i = 0 then 0 else 1/3
def x : Vec (Fin 3) := fun i => if i = 1 then 1 else 0
def y : Vec (Fin 3) := fun i => if i = 0 then 1 else 0
def z : Vec (Fin 3) := fun i => if i = 1 then -1/3 else 0

example : Network c := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold c
    split <;> norm_num
  · intro i j
    simp [c,eq_comm]
  · intro s hs hne
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj⟩ : ∃ j, j ∉ s := by
      by_contra! h
      exact hne (Finset.eq_univ_of_forall h)
    refine ⟨i,hi,j,hj,?_⟩
    simp [c,show i ≠ j from fun e => hj (e ▸ hi)]

example : Mass ρ 1 ∧ Grounded c {0} ρ t ∧ sweep c ρ t 0 = 1 := by
  norm_num [Mass, Grounded, sweep, t, ρ, c, lap, Fin.sum_univ_succ, Fin.forall_fin_succ]

example : Profile c ρ 1 x z ∧ Profile c ρ 1 y t ∧
    Observes {0} 0 z 0 ∧ Observes {0} 0 t 0 ∧
    pair ρ t - pair ρ z = 1/3 ∧ center c ρ ρ t 1 (1/3) 0 = 1/18 := by
  norm_num [Profile, Mass, Observes, x, y, z, t, ρ, c, lap, pair, center, sweep,
    Fin.sum_univ_succ, Fin.forall_fin_succ]

end OutletDesign.Sanity
