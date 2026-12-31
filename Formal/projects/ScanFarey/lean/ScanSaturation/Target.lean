module

public import ScanSaturation.Defs

@[expose] public section

namespace ScanSaturation
open OutletScan CriticalScan

/-- The strict-side equality criterion works with any reference of the prescribed
mass. Both the mass obstruction and, for prime powers, the radius obstruction are
sharp. The explicit grid construction applies to mixed orders as well. -/
def ScanSaturationTarget : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ K : ℕ,
    (∀ (z : Vec n) (ε : ℚ) (b : Load n), units b = K → 0 ≤ ε → ε < 1/2 →
      ((candidates K z ε).card = n^2 ↔ Separated b z ε ∧ Affordable b z)) ∧
    (∀ ε : ℚ, 0 ≤ ε → ε < 1/2 → Saturates n K ε →
      n+1 ≤ K ∧ (n : ℚ)*n.minFac*(1-2*ε) ≤ 1) ∧
    (∀ (m : ℕ) (ε : ℚ), 0 < m → Grid n m → n+1 ≤ K → 0 ≤ ε → ε < 1/2 →
      (n : ℚ)*m*(1-2*ε) ≤ 1 →
      (candidates K (slopeData n K m) ε).card = n^2) ∧
    ((∃ ε : ℚ, 0 ≤ ε ∧ ε < 1/2 ∧ Saturates n K ε) ↔ n+1 ≤ K) ∧
    (∀ p k : ℕ, p.Prime → n = p^k → ∀ ε : ℚ, 0 ≤ ε → ε < 1/2 →
      (Saturates n K ε ↔ n+1 ≤ K ∧ (n : ℚ)*p*(1-2*ε) ≤ 1))

end ScanSaturation
