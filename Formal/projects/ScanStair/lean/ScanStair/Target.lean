module

public import ScanStair.Defs

@[expose] public section

namespace ScanStair
open ScanFarey ScanSaturation ScanWindow

/-- Every order attains the sharp precision at a mass no larger than
n plus the number of distinct prime divisors of n. The explicit
placement assertion also bounds the number of descents. -/
def ScanStairTarget : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ q : ℕ, Largest n q →
    (∃ Y : Placement n q, Clear Y 1 ∧ falls Y ≤ n.primeFactors.card) ∧
    ∀ (K : ℕ), budget n ≤ K → ∀ ε : ℚ, 0 ≤ ε → ε < 1/2 →
      (Saturates n K ε ↔ (n:ℚ)*q*(1-2*ε) ≤ 1)

end ScanStair
