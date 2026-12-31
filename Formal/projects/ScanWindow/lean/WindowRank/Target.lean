module

public import WindowRank.Defs

@[expose] public section

namespace WindowRank

/-- Total size of a family of rows. Inside one colour there is no
orthogonality assumption, only distinct setting words. -/
def WindowRankTarget : Prop :=
  ∀ (I U : Type) [Fintype I] [Fintype U] (d : I → ℕ), (∀ i, 2 ≤ d i) →
    ∀ (c : U → ℕ) (s b : U → (i : I) → Fin (d i)),
      Function.Injective (fun u => (c u,s u)) →
      (∀ u v, c u ≠ c v → ∃ i, s u i = s v i ∧ b u i ≠ b v i) →
      Fintype.card U ≤ ∏ i, d i

end WindowRank
