module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace OutletDesign
open Finset

abbrev Vec (V : Type) := V → ℚ
abbrev Weights (V : Type) := V → V → ℚ
variable {V : Type} [Fintype V]

/-- Each nontrivial cut has a positive edge. Loops have no effect. -/
def Network (c : Weights V) : Prop :=
  (∀ i j, 0 ≤ c i j) ∧ (∀ i j, c i j = c j i) ∧
  ∀ s : Finset V, s.Nonempty → s ≠ univ →
    ∃ i ∈ s, ∃ j ∉ s, 0 < c i j

def lap (c : Weights V) (z : Vec V) (i : V) : ℚ :=
  ∑ j, c i j * (z i - z j)

def pair (u z : Vec V) : ℚ := ∑ i, u i * z i

def Mass (x : Vec V) (K : ℚ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = K

def Grounded (c : Weights V) (s : Finset V) (π t : Vec V) : Prop :=
  (∀ i ∈ s, t i = 0) ∧ (∀ i ∉ s, lap c t i = π i)

def sweep (c : Weights V) (π t : Vec V) : Vec V := fun i => π i - lap c t i

/-- The unknown additive level of z is part of what is to be recovered. -/
def Profile (c : Weights V) (ρ : Vec V) (K : ℚ) (x z : Vec V) : Prop :=
  Mass x K ∧ ∀ i, lap c z i = K * ρ i - x i

/-- The unused coordinates of data d are arbitrary. -/
def Observes (s : Finset V) (ε : ℚ) (z d : Vec V) : Prop :=
  ∀ i ∈ s, |d i - z i| ≤ ε

def ReadsOnly (s : Finset V) (A : Vec V → ℚ) : Prop :=
  ∀ d e, (∀ i ∈ s, d i = e i) → A d = A e

def Guarantees (c : Weights V) (s : Finset V) (ρ π : Vec V) (K ε R : ℚ)
    (A : Vec V → ℚ) : Prop :=
  ReadsOnly s A ∧ ∀ x z d, Profile c ρ K x z → Observes s ε z d → |A d - pair π z| ≤ R

def center (c : Weights V) (ρ π t : Vec V) (K H : ℚ) (d : Vec V) : ℚ :=
  pair (sweep c π t) d + K * (pair ρ t - H/2)

end OutletDesign
