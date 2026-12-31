module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace RampFamily

variable {m : ℕ} [NeZero m]

def row (a r i : ZMod m) : ℤ := ((a*i+r).val : ℤ)

/-- The pairwise oscillation test on actual representatives. -/
def Close (a r b s : ZMod m) : Prop :=
  ∀ i j, row a r i - row b s i - (row a r j - row b s j) < m

instance (a r b s : ZMod m) : Decidable (Close a r b s) := by
  unfold Close
  infer_instance

def Packed (S : Finset (ZMod m)) (r : ZMod m → ZMod m) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Close a (r a) b (r b)

def ceiling (m : ℕ) : ℕ :=
  if m = 2 then 2 else if m = 5 then 5 else if m = 7 then 4 else 3

end RampFamily
