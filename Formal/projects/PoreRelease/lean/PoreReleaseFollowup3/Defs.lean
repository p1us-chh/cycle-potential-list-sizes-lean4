module

public import PoreReleaseFollowup1.Defs

@[expose] public section

namespace PoreReleaseFollowup3
open PoreRelease PoreReleaseFollowup1

variable {n : ℕ} [NeZero n]

/-- The two complete labelled scans differ, before any observation error. -/
def Pair (K : ℕ) (κ b r : ℚ) (X Y : Moments n) : Prop :=
  ∃ x y : Load n, units x = K ∧ units y = K ∧ x ≠ y ∧
    Solves (capacity x) κ b r X ∧ Solves (capacity y) κ b r Y

/-- Peak-to-valley range, invariant under a common shift. -/
def HasSpan (u : Vec n) (s : ℚ) : Prop :=
  (∀ i j, u i - u j ≤ s) ∧ ∃ i j, u i - u j = s

def Level (n K d : ℕ) : Prop := 0 < d ∧ d < n ∧ d ∣ n ∧ d ≤ K

/-- With freeOffset = true each hypothetical profile may have a different
unknown constant offset. The errors are pointwise and adversarial. -/
def Ambiguous (n K : ℕ) [NeZero n] (κ b r ε : ℚ) (freeOffset : Bool) : Prop :=
  ∃ (X Y : Moments n) (z : Vec n) (u v : ℚ),
    Pair K κ b r X Y ∧ (freeOffset = false → u = 0 ∧ v = 0) ∧
    (∀ j, |reading X j + u - z j| ≤ ε) ∧ (∀ j, |reading Y j + v - z j| ≤ ε)

end PoreReleaseFollowup3
