/- Adapted for DensityLean from SystolicGrowth, Geometry/HyperbolicPacking.lean.
   Local imports and compatibility edits. The quotient is unmarked throughout. -/
module

public import Density.Poly.HyperbolicBallVolume
public import Density.Poly.RiemannDynamicsBridge
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise UpperHalfPlane

namespace SystolicGrowth

/-- Proper discontinuity makes the set of deck transformations moving a
basepoint into a fixed closed ball finite. -/
theorem finite_deckElements_dist_le {g : ℕ}
    (X : UnmarkedQuotient g) (o : ℍ) (R : ℝ) :
    Set.Finite {γ : X.deckGroup | dist o (γ • o) ≤ R} := by
  apply (finite_disjoint_inter_image (Γ := X.deckGroup) (K := ({o} : Set ℍ))
    (L := Metric.closedBall o R) isCompact_singleton
      (isCompact_closedBall o R)).subset
  intro γ hγ
  refine ⟨γ • o, ⟨?_, Metric.mem_closedBall.mpr ?_⟩⟩
  · exact ⟨o, Set.mem_singleton o, rfl⟩
  · simpa [dist_comm] using hγ

/-- The finite set of deck transformations whose displacement of `o` is at
most `R`. -/
noncomputable def deckElementsDistLE {g : ℕ}
    (X : UnmarkedQuotient g) (o : ℍ) (R : ℝ) : Finset X.deckGroup :=
  (finite_deckElements_dist_le X o R).toFinset

@[simp]
theorem mem_deckElementsDistLE {g : ℕ}
    (X : UnmarkedQuotient g) (o : ℍ) (R : ℝ)
    (γ : X.deckGroup) :
    γ ∈ deckElementsDistLE X o R ↔ dist o (γ • o) ≤ R := by
  simp [deckElementsDistLE]

end SystolicGrowth
