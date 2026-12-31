module

public import RampFamily.Defs

@[expose] public section
namespace RampFamily

/-- Exact upper obstruction for simultaneous residue ramps. The unit anchor
is essential. No primality or nonrepetition of partition sizes is required. -/
def RampFamilyTarget : Prop :=
  ∀ (m : ℕ) [NeZero m], 2 ≤ m →
    ∀ (S : Finset (ZMod m)) (r : ZMod m → ZMod m),
      0 ∈ S → 1 ∈ S → r 1 = 0 → Packed S r →
      S.card ≤ ceiling m ∧
        (8 ≤ m → ∀ b ∈ S, b ≠ 0 → b ≠ 1 →
          b = -1 ∨ b = 2 ∨ 2*b = 1)

end RampFamily
