import Density.Statement

namespace EveryGenus37

/-- The marked upper-half-plane model fixes curvature −1 and the smooth
orientation. Compactness, connectedness, freeness and the exact surface
presentation are fields of Density.Surface. The infimum in Density.sys
ranges over every point and every nonidentity deck transformation. -/
def Target : Prop :=
  ∃ g₀ : ℕ, ∀ g : ℤ, max (2 : ℤ) (g₀ : ℤ) ≤ g →
    ∃ X : Density.Surface g.toNat,
      Density.sys X > ((4 : ℝ) / 3 + 37 / 10000) * Real.log (g : ℝ)

end EveryGenus37
