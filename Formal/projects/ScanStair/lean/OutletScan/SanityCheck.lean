module

import OutletScan.Target

open OutletScan

example : units (fun _ : ZMod 5 => 1) = 5 := by decide +kernel
example : scan (fun _ : ZMod 5 => 1) 1 = 2 := by decide +kernel
example : label (fun i : ZMod 5 => if i = 3 then 2 else 0) = 1 := by decide +kernel
example : base 5 (2 : ZMod 5) 3 = -3/5 := by decide +kernel
example : lifted 5 five 2 3 = 2/5 := by decide +kernel
