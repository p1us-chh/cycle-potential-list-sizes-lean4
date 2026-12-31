module

public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace OutletScan
open Finset

abbrev Vec (n : ℕ) := ZMod n → ℚ
abbrev Load (n : ℕ) := ZMod n → ℕ

variable {n : ℕ} [NeZero n]

def units (x : Load n) : ℕ := ∑ i, x i

def arc (h : ZMod n) : ℚ := (h.val : ℚ) * ((n : ℚ)-h.val) / 2

/-- Normalized outlet response. Divide measured first moments by κ and remove
the known constant part. An unknown common residual offset is allowed. -/
def scan (x : Load n) (j : ZMod n) : ℚ :=
  (∑ i, (x i : ℚ) * arc (i-j)) / n

def Fits (x : Load n) (z : Vec n) (ε : ℚ) : Prop :=
  ∃ c : ℚ, ∀ i, |scan x i + c - z i| ≤ ε

/-- Residue of the first moment of the integer load. -/
def label (x : Load n) : ZMod n := ∑ i, (x i : ZMod n) * i

def base (K : ℕ) (j i : ZMod n) : ℚ :=
  ((j.val : ℚ) - (K : ℚ) * i.val + (K : ℚ) * ((n : ℚ)-1) / 2) / n

def lifted (K : ℕ) (z : Vec n) (j i : ZMod n) : ℚ :=
  base K j i + (⌊z (i+1) - z i - base K j i + 1/2⌋ : ℤ)

def guess (K : ℕ) (z : Vec n) (j : ZMod n) : Load n :=
  fun i => ⌊(K : ℚ)/n + lifted K z j i - lifted K z j (i-1)⌋.toNat

/-- Enumerate exactly n labels, discard repetitions and check the residuals. -/
def recover (K : ℕ) (z : Vec n) (ε : ℚ) : Finset (Load n) :=
  (univ.image (guess K z)).filter fun x =>
    units x = K ∧ ∀ i j, (scan x i - z i) - (scan x j - z j) ≤ 2*ε

def five (i : ZMod 5) : ℚ :=
  if i = 0 then 0 else if i = 1 ∨ i = 4 then 1/5 else -1/5

end OutletScan
