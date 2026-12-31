module

public import OutletList.Defs

@[expose] public section
namespace OutletList
open OutletScan

/-- Common list feasibility includes the total-mass condition explicitly. -/
def Joint (n K : ℕ) [NeZero n] (ε : ℚ) : Prop :=
  ∀ A : Finset (Load n),
    ((∃ z : Vec n, A ⊆ recover K z ε) ↔
      ((∀ x ∈ A, units x = K) ∧
       (∀ x ∈ A, ∀ y ∈ A, ∀ i, |scan y i - scan x i| ≤ 2*ε)))

def FullLength (n : ℕ) [NeZero n] : Prop :=
  ∃ (K : ℕ) (ε : ℚ) (z : Vec n), 0 ≤ ε ∧ ε < 1/4 ∧ (recover K z ε).card = n

/-- All thresholds in Reach are closed. The decoder's endpoint 1/4 is excluded. -/
def OutletListTarget : Prop :=
  ∀ (n : ℕ) [NeZero n], 3 ≤ n →
    (∀ (K : ℕ) (ε : ℚ), 0 ≤ ε → ε < 1/4 →
      Joint n K ε ∧
      (∀ k : ℕ, ((∃ z : Vec n, k ≤ (recover K z ε).card) ↔ Reach n K ε k)) ∧
      (∀ z : Vec n, (recover K z ε).card ≤ peak n)) ∧
    (0 ≤ radius n ∧ radius n < 1/4 ∧
      ∃ z : Vec n, (recover n z (radius n)).card = peak n) ∧
    (FullLength n ↔ (n = 3 ∨ n = 5))

end OutletList
