module

public import ScanSaturation.Defs

@[expose] public section

namespace ScanFarey
open Finset OutletScan CriticalScan ScanSaturation

abbrev Placement (n d : ℕ) := ZMod n → Fin (n*d)

variable {n d : ℕ} [NeZero n]

def slopes (Y : Placement n d) (i : ZMod n) : ℤ :=
  (((Y i).val:ℤ)-(Y (i+1)).val)/d

def falls (Y : Placement n d) : ℕ :=
  (univ.filter (fun i => slopes Y i % n < slopes Y (i-1) % n)).card

/-- Directed circular separation for every shear of the integer word. -/
def Clear (Y : Placement n d) (p : ℕ) : Prop :=
  ∀ a i j : ZMod n, i ≠ j →
    (p:ℤ) ≤ (((Y i).val:ℤ)-(Y j).val + d*((i.val:ℤ)-j.val)*a.val) % (n*d:ℤ)

/-- A finite certificate. It has n entries, each in the range [0,nd). -/
def Feasible (n K d p : ℕ) [NeZero n] : Prop :=
  ∃ Y : Placement n d, Clear Y p ∧ n + falls Y ≤ K

def radius (n d p : ℕ) : ℚ := (1 - (p:ℚ)/(n*d))/2

end ScanFarey
