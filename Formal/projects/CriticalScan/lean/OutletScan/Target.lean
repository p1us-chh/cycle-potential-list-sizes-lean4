module

public import OutletScan.Defs

@[expose] public section

namespace OutletScan

/-- Full list determination and a load-independent bound, attained at n = 5. -/
def OutletScanTarget : Prop :=
  (∀ (n K : ℕ) [NeZero n], 3 ≤ n → ∀ (z : Vec n) (ε : ℚ), 0 ≤ ε → ε < 1/4 →
    (∀ x : Load n, units x = K → Fits x z ε → guess K z (label x) = x) ∧
    (∀ x : Load n, x ∈ recover K z ε ↔ units x = K ∧ Fits x z ε) ∧
    (recover K z ε).card ≤ n) ∧
  (recover 5 five (1/5)).card = 5

end OutletScan
