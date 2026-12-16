import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Positive conformal length elements on an indexed atlas of complex charts. -/
open Set MeasureTheory
open scoped ContDiff
namespace EveryGenus37.Conformal

structure Atlas (M : Type) [TopologicalSpace M] (ι : Type) where
  chart : ι → OpenPartialHomeomorph M ℂ
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  coefficient : ι → ℂ → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (coefficient i) (chart i).target
  pos : ∀ i z, z ∈ (chart i).target → 0 < coefficient i z
  change : ∀ i j z, z ∈ ((chart i).symm.trans (chart j)).source →
    let g := (chart i).symm.trans (chart j)
    DifferentiableAt ℂ g z ∧ ‖deriv g z‖ * coefficient j (g z) = coefficient i z

namespace Atlas
variable {M ι : Type} [TopologicalSpace M] (A : Atlas M ι)

def Area [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ i s, MeasurableSet s → s ⊆ (A.chart i).target →
    μ ((A.chart i).symm '' s) = ∫⁻ z : ℂ in s, ENNReal.ofReal (A.coefficient i z ^ 2)

end Atlas
end EveryGenus37.Conformal
