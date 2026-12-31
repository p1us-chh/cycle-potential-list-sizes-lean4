module

public import PoreReleaseFollowup3.Defs

@[expose] public section

namespace PoreReleaseFollowup3
open PoreRelease PoreReleaseFollowup1

/-- Local inversion, the entire spectrum below κ, and the sharp inclusive
error threshold with or without an unknown common baseline. -/
def PoreReleaseFollowup3Target : Prop :=
  ∀ (n K : ℕ) [NeZero n], 3 ≤ n → 0 < K →
  ∀ κ b r : ℚ, 0 < κ → 0 < b → 0 ≤ r →
    (∀ x : Load n, units x = K → ∀ X, Solves (capacity x) κ b r X →
      ∀ i, lap (reading X) i = κ * ((K : ℚ) / n - capacity x i)) ∧
    (∀ s : ℚ, s < κ →
      ((∃ X Y : Moments n, Pair K κ b r X Y ∧
          HasSpan (fun j => reading X j - reading Y j) s) ↔
        ∃ d : ℕ, Level n K d ∧ (n : ℚ) * s = κ * ((n : ℚ) - d))) ∧
    (∀ ε : ℚ, 0 ≤ ε → ∀ freeOffset : Bool,
      (Ambiguous n K κ b r ε freeOffset ↔
        ∃ d : ℕ, Level n K d ∧ κ * ((n : ℚ) - d) ≤ 4 * n * ε))

end PoreReleaseFollowup3
