module

public import OutletScan.Defs

@[expose] public section

namespace CriticalScan
open Finset OutletScan

variable {n : ℕ} [NeZero n]

/-- All nonnegative integer loads of total mass K satisfying the observation test.
The finite box is large enough because each coordinate is bounded by the mass. -/
def candidates (K : ℕ) (z : Vec n) (ε : ℚ) : Finset (Load n) :=
  ((univ : Finset (ZMod n → Fin (K+1))).image fun v i => (v i).val).filter fun x =>
    units x = K ∧ ∀ i j, (scan x i - z i) - (scan x j - z j) ≤ 2*ε

/-- Closed half-unit ceiling, stated solely in terms of the order of the cycle. -/
def ceiling (n : ℕ) [NeZero n] : ℕ :=
  ∑ a : ZMod n, n / Nat.gcd n a.val * (2 ^ Nat.gcd n a.val - 1)

def loss (n : ℕ) : ℕ := 2 ^ (n-3)

/-- The measured vector is an exact scan up to an additive constant. -/
def Center (K : ℕ) (z : Vec n) (x : Load n) : Prop :=
  units x = K ∧ ∃ c : ℚ, ∀ i, scan x i - z i = c

def Full (K : ℕ) (z : Vec n) : Prop :=
  ∃ x, Center K z x ∧ ∀ i, 2 ≤ x i

def Next (K : ℕ) (z : Vec n) : Prop :=
  ∃ x, Center K z x ∧ ∃ p, x p = 1 ∧ ∀ i, i ≠ p → 2 ≤ x i

end CriticalScan
