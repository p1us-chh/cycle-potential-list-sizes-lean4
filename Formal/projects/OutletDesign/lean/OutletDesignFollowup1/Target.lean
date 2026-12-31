module

public import OutletDesignFollowup1.Defs

@[expose] public section

namespace OutletDesignFollowup1
open OutletDesign

/-- A full mask criterion, the exact minimax radius at its largest gap,
and the exact number of outlets required to meet a specified gap bound. -/
def OutletDesignFollowup1Target : Prop :=
  ∀ (n d : ℕ) [NeZero n], 3 ≤ n → 1 ≤ d → ∀ K ε : ℚ, 0 < K → 0 ≤ ε →
    Network (cycle n) ∧ Mass (uniform n) 1 ∧
    (∀ s : Finset (ZMod n), s.Nonempty →
      (Achieves s K ε (cost n d K ε) ↔ Covers s d) ∧
      (Covers s d → ¬ Covers s (d-1) →
        ∀ R : ℚ, Achieves s K ε R ↔ cost n d K ε ≤ R)) ∧
    ∀ m : ℕ, ((∃ s : Finset (ZMod n), s.Nonempty ∧ s.card ≤ m ∧
      Achieves s K ε (cost n d K ε)) ↔ n ≤ m*d)

end OutletDesignFollowup1
