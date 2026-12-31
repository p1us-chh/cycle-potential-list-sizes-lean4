module

public import CriticalScan.Defs

@[expose] public section

namespace ScanEntropy
open Finset OutletScan CriticalScan

variable {n : ℕ} [NeZero n]

/-- One prescribed residue of the integral first moment. -/
def row (K : ℕ) (z : Vec n) (ε : ℚ) (a : ZMod n) : Finset (Load n) :=
  (candidates K z ε).filter (fun x => label x = a)

/-- Number of words in an alphabet of size m+1 whose minimum is zero. -/
def capacity (K m : ℕ) : ℕ := (m+1)^K - m^K

end ScanEntropy
