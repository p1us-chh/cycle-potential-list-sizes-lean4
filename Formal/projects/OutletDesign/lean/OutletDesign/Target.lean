module

public import OutletDesign.Defs

@[expose] public section

namespace OutletDesign

/-- The radius is sharp against all estimators, including nonlinear ones.
An indistinguishable pair attains twice that radius on a common data vector. -/
def OutletDesignTarget : Prop :=
  ∀ (V : Type) [Fintype V] (c : Weights V) (s : Finset V) (ρ π : Vec V) (K ε : ℚ),
  Network c → s.Nonempty → Mass ρ 1 → Mass π 1 → 0 ≤ K → 0 ≤ ε →
   (∀ x : Vec V, Mass x K → ∃ z, Profile c ρ K x z) ∧
   (∃! t, Grounded c s π t) ∧
   ∀ t, Grounded c s π t →
    (∀ i, 0 ≤ t i) ∧ Mass (sweep c π t) 1 ∧ (∀ i ∉ s, sweep c π t i = 0) ∧
    ∀ p, (∀ i, t i ≤ t p) →
      Guarantees c s ρ π K ε (ε + K * t p / 2) (center c ρ π t K (t p)) ∧
      (∃ x y z v d, Profile c ρ K x z ∧ Profile c ρ K y v ∧
        Observes s ε z d ∧ Observes s ε v d ∧ pair π v - pair π z = 2 * ε + K * t p) ∧
      ∀ R : ℚ, ((∃ A, Guarantees c s ρ π K ε R A) ↔ ε + K * t p / 2 ≤ R)

end OutletDesign
