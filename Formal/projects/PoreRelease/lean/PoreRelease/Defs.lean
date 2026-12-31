module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
A finite periodic channel. The two neighbours each have unit jump rate.
A mobile particle at i binds at rate b κ cᵢ and a bound particle unbinds
at rate b. Only the mobile state at j can escape. An outlet resistance
r > 0 gives escape rate 1/r. At r = 0 escape there is instantaneous.
The equations below are the first two backward moment systems.
-/

namespace PoreRelease

abbrev Vec (n : ℕ) := ZMod n → ℚ

structure Moments (n : ℕ) where
  mobile : ZMod n → Vec n
  bound : ZMod n → Vec n
  mobile₂ : ZMod n → Vec n
  bound₂ : ZMod n → Vec n

variable {n : ℕ} [NeZero n]

def lap (v : Vec n) (i : ZMod n) : ℚ := 2 * v i - v (i+1) - v (i-1)

/-- At the outlet the equation is multiplied by r, so r = 0 gives Dirichlet data. -/
def Outlet (r : ℚ) (j : ZMod n) (v f : Vec n) : Prop :=
  v j = r * (f j - lap v j) ∧ ∀ i, i ≠ j → lap v i = f i

/-- The first index of each array is the outlet, the second is the starting site. -/
def Solves (c : Vec n) (κ b r : ℚ) (X : Moments n) : Prop :=
  ∀ j : ZMod n,
    (∀ i, b * (X.bound j i - X.mobile j i) = 1) ∧
    Outlet r j (X.mobile j)
      (fun i => 1 + b * κ * c i * (X.bound j i - X.mobile j i)) ∧
    (∀ i, b * (X.bound₂ j i - X.mobile₂ j i) = 2 * X.bound j i) ∧
    Outlet r j (X.mobile₂ j)
      (fun i => 2 * X.mobile j i + b * κ * c i * (X.bound₂ j i - X.mobile₂ j i))

def mass (c : Vec n) : ℚ := ∑ i, c i

/-- Average over mobile starts for a fixed labelled outlet. -/
def reading (X : Moments n) (j : ZMod n) : ℚ := (∑ i, X.mobile j i) / n

/-- Independent uniform outlet and mobile start, including coincident sites. -/
def mean (X : Moments n) : ℚ := (∑ j, ∑ i, X.mobile j i) / (n : ℚ)^2

/-- Variance of the pooled time, including the variance between conditional means. -/
def variance (X : Moments n) : ℚ :=
  (∑ j, ∑ i, X.mobile₂ j i) / (n : ℚ)^2 - mean X ^ 2

def arc (h : ZMod n) : ℚ := (h.val : ℚ) * ((n : ℚ) - h.val) / 2

def weight (r : ℚ) (h : ZMod n) : ℚ := arc h + n * r

def block (c : Vec n) (i : ZMod n) (l : ℕ) : ℚ :=
  ∑ t ∈ Finset.range l, c (i + (t : ZMod n))

def spread (c : Vec n) (h : ZMod n) : ℚ :=
  ∑ i, (block c i h.val - (h.val : ℚ) * mass c / n)^2

def heterogeneity (c : Vec n) (r : ℚ) : ℚ := ∑ h, weight r h * spread c h

def delay (n : ℕ) (r : ℚ) : ℚ := ((n : ℚ)^2 - 1) / 12 + n * r

def retardation (n : ℕ) (K κ : ℚ) : ℚ := 1 + κ * K / n

def predictedMean (n : ℕ) (K κ r : ℚ) : ℚ := retardation n K κ * delay n r

/-- The value for a spatially constant rational capacity of total mass K. -/
def baseline (n : ℕ) (K κ b r : ℚ) : ℚ :=
  predictedMean n K κ r ^ 2 +
  (((n : ℚ)^2 - 1) * ((n : ℚ)^2 + 11) / 360) * retardation n K κ ^ 2 +
  2 * (delay n r / n) * (κ * K / b)

end PoreRelease
