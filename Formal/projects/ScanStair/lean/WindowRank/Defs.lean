module

public import Mathlib.Tactic

@[expose] public section

namespace WindowRank

/-- Rows of different colours disagree on the outcome of a common setting. -/
def Cross {I U : Type} (d : I → ℕ) (c : U → ℕ)
    (s b : U → (i : I) → Fin (d i)) : Prop :=
  ∀ u v, c u ≠ c v → ∃ i, s u i = s v i ∧ b u i ≠ b v i

end WindowRank
