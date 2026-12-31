module

import ScanEntropy.Defs
import Mathlib.Tactic

namespace ScanEntropy.Sanity
open Finset OutletScan CriticalScan

example : capacity 3 1 = 7 := by decide
example : capacity 4 3 = 175 := by decide
example (x : Load 5) (z : Vec 5) :
    x ∈ row 2 z (1/2) 3 ↔ x ∈ candidates 2 z (1/2) ∧ label x = 3 := by
  simp [row]

example : (2:ℕ)*3*4 = 24 := by decide

end ScanEntropy.Sanity
