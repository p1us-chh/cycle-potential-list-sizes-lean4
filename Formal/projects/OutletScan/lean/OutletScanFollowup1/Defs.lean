module

public import OutletScan.Defs

@[expose] public section

namespace OutletScanFollowup1
open OutletScan

variable {n : ℕ} [NeZero n]

def Different (K : ℕ) (x y : Load n) : Prop :=
  units x = K ∧ units y = K ∧ x ≠ y

/-- The calibrated data at every site except a are consistent with two distinct loads. -/
def FailsOne (a : ZMod n) (K : ℕ) (ε : ℚ) : Prop :=
  ∃ (x y : Load n) (z : Vec n), Different K x y ∧
    ∀ i, i ≠ a → |scan x i - z i| ≤ ε ∧ |scan y i - z i| ≤ ε

/-- No noise, one missing outlet and a possible offset between the scans. -/
def SameShape (a : ZMod n) (x y : Load n) : Prop :=
  ∃ c : ℚ, ∀ i, i ≠ a → scan x i - scan y i = c

def spike (a i : ZMod n) : ℕ := if i = a then 1 else 0

/-- A signed number of moves of two units from the missing site to its neighbours. -/
def LocalMove (a : ZMod n) (x y : Load n) : Prop :=
  ∃ k : ℤ, ∀ i, (x i : ℤ) - y i =
    k * (2 * (spike a i : ℤ) - spike (a+1) i - spike (a-1) i)

/-- Known baseline, two erasures, noiseless observations. -/
def FailsTwo (a b : ZMod n) (K : ℕ) : Prop :=
  ∃ x y : Load n, Different K x y ∧ ∀ i, i ≠ a → i ≠ b → scan x i = scan y i

def twoSteps (a b : ZMod n) : Bool := decide (b+1 = a-1 ∨ b-1 = a+1)

def price (a b : ZMod n) : ℕ :=
  if n = 3 ∨ (n = 4 ∧ twoSteps a b) then 1 else if twoSteps a b then 3 else 4

end OutletScanFollowup1
