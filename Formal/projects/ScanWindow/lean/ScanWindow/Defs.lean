module

public import ScanSaturation.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace ScanWindow

/-- A prime divisor at least as large as every other prime divisor. -/
def Largest (n q : ℕ) : Prop :=
  q.Prime ∧ q ∣ n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ q

/-- A partial map of residues that violates an input congruence on each
pair of distinct rows. The divisor witnessing the violation may depend
on the pair. Equivalently every modular slope gives distinct outputs. -/
def Avoids {U : Type} (n : ℕ) (i b : U → ℕ) : Prop :=
  (∀ u, i u < n) ∧ Function.Injective i ∧
  ∀ u v, u ≠ v → ∃ d : ℕ, d ∣ n ∧ i u ≡ i v [MOD d] ∧ ¬ b u ≡ b v [MOD d]

end ScanWindow
