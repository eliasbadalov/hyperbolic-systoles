import EveryGenus37.ConformalOutput
import EveryGenus37.UniformSpeed
import EveryGenus37.SlitComparison

/-! The smooth background dominates each raw development, including at
the tips. Pullback through the uniformizing cover gives the differential
comparison used by the finite-word length estimate. -/
open MeasureTheory Manifold IsManifold Density
open scoped UpperHalfPlane Manifold ContDiff
namespace EveryGenus37.Conformal.Charts
open Slit Banks

variable {M ι : Type} [TopologicalSpace M] [MeasurableSpace M] (C : Charts M ι)
  {μ : Measure M} [IsFiniteMeasure μ] {L : ℝ} {p q r : ℕ} {X : Surface p} {Y : Surface q}
  {a b : Fin (r+1) → Frames} {J : Fin (r+1) × AddCircle L → M}
  {P : SheetMap X a true J} {Q : SheetMap Y b false J}

theorem comparison (ha : C.atlas.Area μ)
    (hl : ∀ i, Layout P Q (C.chart i) (C.radius i) (C.order i))
    {F : C(ℍ,M)} {u : M → ℝ} (hu : ∀ x, 0 ≤ u x) :
    letI := C.atlas.charted
    letI := C.atlas.manifold
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F → (C.background ha).PullsBack u F →
      ∀ z, ChartComparison P Q F z := by
  let _ := C.atlas.charted
  let _ := C.atlas.manifold
  intro hF hiso z
  let i := C.atlas.index (F z)
  let B := C.background ha
  let D := B.patch (F z)
  have hz : F z ∈ (C.chart i).source := C.atlas.index_mem (F z)
  obtain ⟨T,hd,he⟩ := Background.speed hF hiso D z (B.mem _)
  refine ⟨C.chart i, C.radius i, C.order i, T, u (F z), D.coefficient (C.chart i (F z)),
    hz, C.target i, (C.small i).2.le, hl i, hd, hu _, ?_, he⟩
  exact (C.coefficient_comparison ha (F z)).2 _ ((C.chart i).map_source hz)

theorem local_budget (ha : C.atlas.Area μ)
    (hl : ∀ i, Layout P Q (C.chart i) (C.radius i) (C.order i)) :
    letI := C.atlas.charted
    letI := C.atlas.manifold
    ∀ (u : M → ℝ) (F : C(ℍ,M)), (∀ x, 0 ≤ u x) →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F → (C.background ha).PullsBack u F →
        LocalBudget (rawSteps P Q) F := by
  let _ := C.atlas.charted
  let _ := C.atlas.manifold
  intro u F hu hF hiso
  exact comparison_budget (C.comparison ha hl hu hF hiso)

end EveryGenus37.Conformal.Charts
