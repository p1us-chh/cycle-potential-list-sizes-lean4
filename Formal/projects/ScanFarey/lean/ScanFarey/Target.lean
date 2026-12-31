module

public import ScanFarey.Defs

@[expose] public section

namespace ScanFarey
open ScanSaturation

/-- Exact finite optimization of the joint precision and mass frontier.
No bound on the input denominator is required. At least mass n+1 is
assumed only in the final statement, where the optimum is attained. -/
def ScanFareyTarget : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    (∀ (d p : ℕ), 0 < p → p ≤ d →
      (∀ K : ℕ, Saturates n K (radius n d p) ↔ Feasible n K d p) ∧
      (Saturates n (n+1) (radius n d p) ↔
        ∃ Y : Placement n d, Clear Y p ∧ falls Y = 1)) ∧
    (∀ (K : ℕ) (ε : ℚ), 0 ≤ ε → ε < 1/2 →
      (Saturates n K ε ↔ ∃ d p, d ≤ n ∧ 0 < p ∧ p ≤ d ∧
        Feasible n K d p ∧ radius n d p ≤ ε)) ∧
    (∀ K : ℕ, n+1 ≤ K → ∃ d p, d ≤ n ∧ 0 < p ∧ p ≤ d ∧
      Feasible n K d p ∧ ∀ ε : ℚ, 0 ≤ ε → ε < 1/2 →
        (Saturates n K ε ↔ radius n d p ≤ ε))

end ScanFarey
