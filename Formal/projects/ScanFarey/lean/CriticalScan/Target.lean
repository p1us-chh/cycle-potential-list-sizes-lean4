module

public import CriticalScan.Defs

@[expose] public section

namespace CriticalScan
open OutletScan

/-- The true list jumps from a quadratic ceiling to an exponential ceiling.
At the jump, the first two levels have rigid centers and a forbidden interval
between them. The second equality case has a small-order exception at three. -/
def CriticalScanTarget : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ K : ℕ,
    (∀ (z : Vec n) (ε : ℚ) (x : Load n),
      (x ∈ candidates K z ε ↔ units x = K ∧ Fits x z ε)) ∧
    (∀ (z : Vec n) (ε : ℚ), 0 ≤ ε → ε < 1/2 →
      (candidates K z ε).card ≤ n^2) ∧
    (∀ z : Vec n,
      (candidates K z (1/2)).card ≤ ceiling n ∧
      ((candidates K z (1/2)).card = ceiling n ↔ Full K z) ∧
      ((candidates K z (1/2)).card ≠ ceiling n →
        (candidates K z (1/2)).card + loss n ≤ ceiling n) ∧
      (4 ≤ n → ((candidates K z (1/2)).card + loss n = ceiling n ↔ Next K z))) ∧
    ((∃ z : Vec n, (candidates K z (1/2)).card = ceiling n) ↔ 2*n ≤ K) ∧
    (2*n ≤ K+1 → ∃ z : Vec n, (candidates K z (1/2)).card + loss n = ceiling n)

end CriticalScan
