module

public import ScanWindow.Defs

@[expose] public section

namespace ScanWindow
open OutletScan CriticalScan ScanSaturation

/-- Exact window capacity, followed by the sharp subcritical precision
threshold at all sufficiently large masses. The mass condition in the
last implication is sufficient and is not claimed minimal. -/
def ScanWindowTarget : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∃ q, Largest n q) ∧
  ∀ (n : ℕ) [NeZero n] (q : ℕ), Largest n q →
    (∀ (U : Type) [Fintype U] (i b : U → ℕ), Avoids n i b →
      Fintype.card U ≤ n/q) ∧
    (∃ i b : Fin (n/q) → ℕ, Avoids n i b) ∧
    (3 ≤ n → ∀ (ε : ℚ), 0 ≤ ε → ε < 1/2 →
      (∀ (b : Load n) (z : Vec n), Separated b z ε →
        (n:ℚ)*q*(1-2*ε) ≤ 1) ∧
      (∀ K : ℕ, Saturates n K ε → (n:ℚ)*q*(1-2*ε) ≤ 1) ∧
      (∀ K : ℕ, n+n/q ≤ K →
        (Saturates n K ε ↔ (n:ℚ)*q*(1-2*ε) ≤ 1)))

end ScanWindow
