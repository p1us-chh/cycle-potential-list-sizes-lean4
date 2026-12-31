module

public import ScanPolytrope.Defs

@[expose] public section

namespace ScanPolytrope
open Finset OutletScan ScanEntropy

/-- Exact maximal translated lattice count at arbitrary rational width.
For cycle inversion, the same bound holds in each first-moment residue.
The order threshold for attainment is sharp, including nonintegral widths. -/
def ScanPolytropeTarget : Prop :=
  ∀ (K : ℕ) [NeZero K] (α : ℚ), 0 ≤ α → α < 1 →
    (∃ q, Spacing K α q) ∧ ∀ q : ℕ, Spacing K α q → ∀ m : ℕ,
    (∀ (z : Vec K) (A : Finset (Point K)), Inside z (m+α) A → A.card ≤ total K m q) ∧
    (∃ (z : Vec K) (A : Finset (Point K)), Inside z (m+α) A ∧ A.card = total K m q) ∧
    ∀ (n : ℕ) [NeZero n], 3 ≤ n →
      (∀ (z : Vec n) (a : ZMod n), (row K z ((m+α)/2) a).card ≤ total K m q) ∧
      ((∃ (z : Vec n) (a : ZMod n), (row K z ((m+α)/2) a).card = total K m q) ↔
        K=1 ∨ threshold K m q ≤ n)

end ScanPolytrope
