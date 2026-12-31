module

import WindowRank.Target

namespace WindowRank.Sanity

def c (i : Fin 4) := i.val / 2
def d (_ : Fin 2) := 2
def s (i : Fin 4) (j : Fin 2) : Fin (d j) :=
  if j = 0 then ⟨0,by unfold d; decide⟩ else ⟨i.val%2, Nat.mod_lt _ (by decide)⟩
def b (i : Fin 4) (j : Fin 2) : Fin (d j) := ⟨i.val/2, by unfold d; omega⟩

example : Cross d c s b := by unfold Cross; decide
example : Function.Injective (fun u => (c u,s u)) := by unfold Function.Injective; decide
example : Fintype.card (Fin 4) = ∏ j, d j := by decide

end WindowRank.Sanity
