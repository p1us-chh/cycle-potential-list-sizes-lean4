module

public import OutletScan.Defs
public import RampFamily.Defs

@[expose] public section
namespace OutletList

/-- At a fixed effective period m repeated d times, the mass price of two
candidates is d. A third usually costs 2d. The fourth at period seven costs 3d. -/
def Budget (m d K k : ℕ) : Prop :=
  k ≤ RampFamily.ceiling m ∧ d ≤ K ∧
  (3 ≤ k → m ≠ 3 → 2*d ≤ K) ∧ (4 ≤ k → m = 7 → 3*d ≤ K)

/-- Arithmetic test for the existence of a list of size at least k. -/
def Reach (n K : ℕ) (ε : ℚ) (k : ℕ) : Prop :=
  k ≤ 1 ∨ ∃ m d : ℕ, 2 ≤ m ∧ 0 < d ∧ n = m*d ∧
    (m:ℚ)-1 ≤ 4*m*ε ∧ Budget m d K k

/-- Unrestricted peak and one noise level attaining it. -/
def peak (n : ℕ) : ℕ := if 5 ∣ n then 5 else if 7 ∣ n then 4 else 3

def radius (n : ℕ) : ℚ := ((n:ℚ)-1)/(4*n)

end OutletList
