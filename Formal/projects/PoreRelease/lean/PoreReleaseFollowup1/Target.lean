module

public import PoreReleaseFollowup1.Defs

@[expose] public section

namespace PoreReleaseFollowup1
open PoreRelease

/-- Exact value, attainment, the penalty of each other allocation, and all minimizers. -/
def PoreReleaseFollowup1Target : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (K : ℕ) (κ b r : ℚ), 0 < κ → 0 < b → 0 ≤ r →
    (units (mechanical n K) = K ∧ ∃ X, Solves (capacity (mechanical n K)) κ b r X ∧
      variance X = minimumVariance n K κ b r) ∧
    ∀ x : Load n, units x = K → ∀ X, Solves (capacity x) κ b r X →
      variance X - minimumVariance n K κ b r =
        (κ/n)^2 * ∑ h, weight r h * defect x K h ∧
      minimumVariance n K κ b r ≤ variance X ∧
      (variance X = minimumVariance n K κ b r ↔ Balanced x K) ∧
      (Balanced x K ↔ Rotation x K)

end PoreReleaseFollowup1
