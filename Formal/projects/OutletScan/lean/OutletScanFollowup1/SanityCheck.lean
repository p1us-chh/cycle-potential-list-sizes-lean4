module

import OutletScanFollowup1.Target

open OutletScan OutletScanFollowup1

example : price (0 : ZMod 3) 1 = 1 := by decide +kernel
example : price (0 : ZMod 4) 2 = 1 := by decide +kernel
example : price (0 : ZMod 4) 1 = 4 := by decide +kernel
example : price (0 : ZMod 7) 2 = 3 ∧ price (0 : ZMod 7) 3 = 4 := by decide +kernel
example : scan (fun i : ZMod 6 => 2*spike 0 i) 3 -
    scan (fun i : ZMod 6 => spike 1 i + spike (-1) i) 3 = 1/6 := by decide +kernel
