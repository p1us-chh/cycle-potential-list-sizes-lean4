module

import PoreReleaseFollowup3.Target

open PoreRelease PoreReleaseFollowup1 PoreReleaseFollowup3

example : Level 6 2 2 ∧ ¬ Level 6 2 3 ∧ Level 6 3 3 := by
  norm_num [Level]

example : (∃ d : ℕ, Level 6 2 d ∧ 1 * ((6 : ℚ) - d) ≤ 4 * 6 * (1/6)) ∧
    ¬ (∃ d : ℕ, Level 6 2 d ∧ 1 * ((6 : ℚ) - d) ≤ 4 * 6 * (1/8)) := by
  constructor
  · exact ⟨2, by norm_num [Level], by norm_num⟩
  · rintro ⟨d, ⟨_, _, _, hd⟩, h⟩
    linarith [show (d : ℚ) ≤ 2 by exact_mod_cast hd]

example : units (mechanical 6 2) = 2 := by decide +kernel

example : HasSpan (fun i : ZMod 3 => (i.val : ℚ) / 3) (2/3) := by
  refine ⟨?_, 2, 0, by decide +kernel⟩
  intro i j
  have hi : (i.val : ℚ) < 3 := by exact_mod_cast i.val_lt
  have ht : (i.val : ℚ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.val_lt
  linarith [Nat.cast_nonneg (α := ℚ) j.val]
