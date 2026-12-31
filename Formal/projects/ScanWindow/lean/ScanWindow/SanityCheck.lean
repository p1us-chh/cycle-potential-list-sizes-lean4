module

import ScanWindow.Defs
import Mathlib.Tactic

namespace ScanWindow.Sanity

example : Largest 12 3 := by
  refine ⟨by decide,by decide,?_⟩
  intro p hp hd
  rcases (hp.dvd_mul.mp (show p ∣ 3 * 4 from hd)) with h|h
  · exact Nat.le_of_dvd (by decide) h
  have ha := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h)
  have h₂ := Nat.le_of_dvd (by decide) ha
  omega

example : Avoids 6 (fun j : Fin 2 => j.val * 3) (fun j => j.val) := by
  refine ⟨?_,?_,?_⟩
  · intro j; change j.val*3 < 6; omega
  · intro i j h; change i.val*3 = j.val*3 at h; exact Fin.ext (by omega)
  · intro i j hij
    refine ⟨3,by decide,?_,?_⟩
    · simp [Nat.ModEq]
    · change ¬ i.val%3 = j.val%3; omega

example : (12 : ℚ)*3*(1-2*(35/72)) = 1 := by norm_num

end ScanWindow.Sanity
