module

public import PoreRelease.Defs

@[expose] public section

namespace PoreRelease

/-- A finite rational moment problem with an explicit all-scale variance identity.
The joint solution is required to exist and to be unique, including at r = 0. -/
def PoreReleaseTarget : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ (c : Vec n) (κ b r : ℚ),
  (∀ i, 0 ≤ c i) → 0 < κ → 0 < b → 0 ≤ r →
    (∃! X, Solves c κ b r X) ∧
    ∀ X, Solves c κ b r X →
      (∀ j, reading X j = (∑ i, weight r (i-j) * (1 + κ * c i)) / n) ∧
      mean X = predictedMean n (mass c) κ r ∧
      variance X = baseline n (mass c) κ b r + (κ / n)^2 * heterogeneity c r

end PoreRelease
