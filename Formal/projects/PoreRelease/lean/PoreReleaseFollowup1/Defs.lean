module

public import PoreRelease.Defs

@[expose] public section

namespace PoreReleaseFollowup1
open PoreRelease

/-- Several identical sorption units may share a site. -/
abbrev Load (n : ℕ) := ZMod n → ℕ

variable {n : ℕ} [NeZero n]

def units (x : Load n) : ℕ := ∑ i, x i

def capacity (x : Load n) : Vec n := fun i => (x i : ℚ)

def window (x : Load n) (i : ZMod n) (l : ℕ) : ℕ :=
  ∑ t ∈ Finset.range l, x (i + (t : ZMod n))

/-- The lower mechanical allocation of K units at n labelled sites. -/
def mechanical (n K : ℕ) : Load n := fun i =>
  ((i.val+1)*K)/n - (i.val*K)/n

def Rotation (x : Load n) (K : ℕ) : Prop :=
  ∃ s : ZMod n, ∀ i, x (s+i) = mechanical n K i

def Balanced (x : Load n) (K : ℕ) : Prop :=
  ∀ (h i : ZMod n), window x i h.val = h.val*K/n ∨
    window x i h.val = h.val*K/n + 1

/-- A nonnegative integer-valued penalty, defined in Q to avoid truncated subtraction. -/
def defect (x : Load n) (K : ℕ) (h : ZMod n) : ℚ :=
  ∑ i, let t := (window x i h.val : ℚ) - (↑(h.val*K/n) : ℚ)
       t * (t-1)

def remainderCost (K : ℕ) (h : ZMod n) : ℚ :=
  let s : ℚ := ↑(h.val*K%n)
  s * ((n : ℚ) - s) / n

def minimumVariance (n : ℕ) [NeZero n] (K : ℕ) (κ b r : ℚ) : ℚ :=
  baseline n K κ b r + (κ / n)^2 * ∑ h : ZMod n, weight r h * remainderCost K h

end PoreReleaseFollowup1
