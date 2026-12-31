module

public import ScanEntropy.Defs

@[expose] public section

namespace ScanEntropy
open Finset OutletScan CriticalScan

/-- The sharp finite-mass row bound and the order threshold for its
attainability at every positive half-integer radius. The unrestricted
list bound is uniform in the order. Its prefactor is not claimed sharp. -/
def ScanEntropyTarget : Prop :=
  ∀ (n K : ℕ) [NeZero n] [NeZero K], 3 ≤ n →
    (∀ (ε : ℚ), ε < 1/2 → ∀ z : Vec n,
      (∀ a, (row K z ε a).card ≤ K) ∧
      (candidates K z ε).card ≤ min n (8*K+1)*K) ∧
    ∀ m : ℕ, 0 < m →
      (∀ z : Vec n,
        (∀ a, (row K z ((m:ℚ)/2) a).card ≤ capacity K m) ∧
        (candidates K z ((m:ℚ)/2)).card ≤ min n (8*m*K+1) * capacity K m) ∧
      (2 ≤ K → ((∃ (z : Vec n) (a : ZMod n),
        (row K z ((m:ℚ)/2) a).card = capacity K m) ↔ 2*m*K ≤ n)) ∧
      (2*m*K ≤ n → ∃ b : Load n, units b = K ∧
        (row K (scan b) ((m:ℚ)/2) (label b)).card = capacity K m)

end ScanEntropy
