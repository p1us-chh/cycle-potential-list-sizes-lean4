module

public import OutletScanFollowup1.Defs

@[expose] public section

namespace OutletScanFollowup1
open OutletScan

/-- Sharp stability with one missing site, complete one-hole fibers without calibration,
and an exact noiseless two-hole load threshold depending on the erased pair. -/
def OutletScanFollowup1Target : Prop :=
  ∀ (n K : ℕ) [NeZero n], 3 ≤ n → ∀ a : ZMod n,
    (0 < K → ∀ ε : ℚ, 0 ≤ ε →
      (FailsOne a K ε ↔ (if K = 1 then (n : ℚ)-1 else 2) ≤ 4*n*ε)) ∧
    (∀ x y : Load n, units x = K → units y = K → (SameShape a x y ↔ LocalMove a x y)) ∧
    ((∃ x y : Load n, Different K x y ∧ SameShape a x y) ↔ 2 ≤ K) ∧
    ∀ b : ZMod n, a ≠ b → (FailsTwo a b K ↔ price a b ≤ K)

end OutletScanFollowup1
