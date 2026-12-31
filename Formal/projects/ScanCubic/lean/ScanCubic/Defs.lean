module

public import CriticalScan.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace ScanCubic
open Finset OutletScan CriticalScan

variable {n : ℕ} [NeZero n]

/-- Every missing strip is recorded with its slope and its central offset.
The transverse displacement ranges from -(B-1) to B-1 inclusive. -/
def missed (f : ZMod n → ZMod n) (B : ℕ) : Finset (ZMod n × ZMod n) :=
  univ.filter fun p => ∀ (i : ZMod n) (s t : Fin B),
    f i + p.1 * i ≠ p.2 + (s.val : ZMod n) - (t.val : ZMod n)

/-- Exact count predicted for data given by a strictly positive source. -/
def centered (n : ℕ) [NeZero n] (ε : ℚ) : ℕ :=
  ∑ a : ZMod n, let q := n / n.gcd a.val; if (q:ℚ) * (1-2*ε) ≤ 1 then q else 0

def lowerCount (D : ℕ) : ℕ :=
  ∑ q ∈ Icc 1 D, q * q.totient

def cutoff (D : ℕ) : ℚ := (1 - 1 / (D:ℚ)) / 2

end ScanCubic
