module

public import ScanCubic.Defs

@[expose] public section

namespace ScanCubic
open OutletScan CriticalScan

/-- A uniform, order-sharp cubic law for the actual list as the error increases
to one half. The constants need not be optimal. The first conclusion treats
arbitrary graphs on cyclic groups, independently of the inverse problem. -/
def ScanCubicTarget : Prop :=
  (∀ (n : ℕ) [NeZero n] (f : ZMod n → ZMod n) (B : ℕ), 0 < B → B ≤ n →
     2 * (missed f B).card * B^2 ≤ n^3) ∧
  (∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ ε : ℚ, 0 ≤ ε → ε < 1/2 →
    (∀ (K : ℕ) (z : Vec n), 2 * ((candidates K z ε).card:ℚ) * (1-2*ε)^3 ≤ 27) ∧
    (∀ b : Load n, (∀ i, 1 ≤ b i) →
      (candidates (units b) (scan b) ε).card = centered n ε)) ∧
  (∀ D : ℕ, 1 ≤ D → D^3 ≤ 54 * lowerCount D ∧
    (∀ (n : ℕ) [NeZero n], 3 ≤ n → (∀ q : ℕ, 1 ≤ q → q ≤ D → q ∣ n) →
      (candidates n (scan (fun _ : ZMod n => 1)) (cutoff D)).card = lowerCount D) ∧
    (∃ (n : ℕ) (_h : NeZero n), 3 ≤ n ∧ ∃ z : Vec n,
      D^3 ≤ 54 * (candidates n z (cutoff D)).card))

end ScanCubic
