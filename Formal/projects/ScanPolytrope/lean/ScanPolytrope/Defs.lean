module

public import ScanEntropy.Defs

@[expose] public section

namespace ScanPolytrope
open Finset OutletScan

/-- The truncated number of gaps of length 1−α that fit in a unit circle. -/
def Spacing (K : ℕ) (α : ℚ) (q : ℕ) : Prop :=
  0 < q ∧ q ≤ K ∧ (q:ℚ)*(1-α) ≤ 1 ∧ (q=K ∨ 1 < ((q:ℚ)+1)*(1-α))

/-- The extremal translated lattice count, using 0^0 = 1. -/
def total (K m q : ℕ) : ℕ :=
  ∑ i ∈ range K, m^(i/q) * (m+1)^(K-1-i/q)

/-- The minimum order at mass K ≥ 2 before imposing n ≥ 3. -/
def threshold (K m q : ℕ) := 2*m*K + if q=1 then 0 else q

abbrev Point (K : ℕ) := ZMod K → ℤ

/-- Representatives of distinct integral classes modulo the diagonal,
lying in a translate of the projected closed cube of side length r. -/
def Inside {K : ℕ} [NeZero K] (z : Vec K) (r : ℚ) (A : Finset (Point K)) : Prop :=
  ∀ u ∈ A, u 0 = 0 ∧ ∀ i j, ((u i:ℚ) - z i) - (u j - z j) ≤ r

end ScanPolytrope
