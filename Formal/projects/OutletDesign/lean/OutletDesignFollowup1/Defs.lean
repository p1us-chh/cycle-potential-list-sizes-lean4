module

public import OutletDesign.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace OutletDesignFollowup1
open OutletDesign

variable {n : ℕ} [NeZero n]

def cycle (n : ℕ) : Weights (ZMod n) := fun i j =>
  (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0)

def uniform (n : ℕ) : Vec (ZMod n) := fun _ => 1 / n

/-- Each site is reached within fewer than d steps forward from an observed site. -/
def Covers (s : Finset (ZMod n)) (d : ℕ) : Prop :=
  ∀ i : ZMod n, ∃ h : ℕ, h < d ∧ i - (h : ZMod n) ∈ s

def cost (n d : ℕ) (K ε : ℚ) : ℚ :=
  ε + K * ↑((d/2)*(d-d/2)) / (4*n)

/-- The curve has cycle Laplacian K/n - x, load mass K, and unspecified baseline.
The task is to recover its uniform mean, including that unknown baseline. -/
def Achieves (s : Finset (ZMod n)) (K ε R : ℚ) : Prop :=
  ∃ A, Guarantees (cycle n) s (uniform n) (uniform n) K ε R A

end OutletDesignFollowup1
