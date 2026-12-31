module

public import CriticalScan.Defs

@[expose] public section

namespace ScanSaturation
open Finset OutletScan CriticalScan

variable {n : ℕ} [NeZero n]

/-- Phase at site i when the label changes by a from the reference b. -/
def phase (b : Load n) (z : Vec n) (a i : ZMod n) : ℚ :=
  (scan b i - z i) + (i.val : ℚ) * a.val / n

/-- The circular separation test, uniform over label shifts. -/
def Separated (b : Load n) (z : Vec n) (ε : ℚ) : Prop :=
  ∀ (a i j : ZMod n), i ≠ j → ∀ t : ℤ,
    1 - 2*ε ≤ |(phase b z a i - phase b z a j) - (t : ℚ)|

/-- Integer part of the scaled drop across a directed edge. -/
def edgeFloor (w : Vec n) (i : ZMod n) : ℤ :=
  ⌊(n : ℚ) * (w i - w (i+1))⌋

/-- Local inequalities guaranteeing nonnegativity of every required load. -/
def Affordable (b : Load n) (z : Vec n) : Prop :=
  let w : Vec n := fun j => scan b j - z j
  ∀ i, (n : ℤ) ≤ (n : ℤ) * b i + edgeFloor w i - edgeFloor w (i-1)

/-- The first n terms of every indicated modular progression are distinct. -/
def Grid (n m : ℕ) : Prop :=
  ∀ a : ℕ, a < n → ∀ t : ℕ, 0 < t → t < n → ¬ n*m ∣ t*(1+a*m)

def reserve (n K : ℕ) : Load n :=
  fun i => if i = 0 then K-n+1 else 1

/-- Explicit observations with a linear drift on a grid of mesh 1/(nm). -/
def slopeData (n K m : ℕ) [NeZero n] : Vec n :=
  fun i => scan (reserve n K) i - i.val / ((n : ℚ)*m)

def Saturates (n K : ℕ) [NeZero n] (ε : ℚ) : Prop :=
  ∃ z : Vec n, (candidates K z ε).card = n^2

end ScanSaturation
