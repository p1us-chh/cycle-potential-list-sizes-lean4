module

import ScanStair.Defs
import Mathlib.Tactic

namespace ScanStair.Sanity

example : budget 12 = 14 := by
  have h : (12:ℕ).primeFactors = {2,3} := by
    rw [show 12 = 2^2*3 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors]
    decide
  rw [budget, h]
  decide

example : ScanFarey.radius 60 5 1 = 299/600 := by norm_num [ScanFarey.radius]
example : ScanFarey.radius 840 7 1 = 5879/11760 := by norm_num [ScanFarey.radius]

end ScanStair.Sanity
