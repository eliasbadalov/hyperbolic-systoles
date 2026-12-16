import EveryGenus37.ConformalCharts

/-! The cone area measure before regularization, in local developments. -/
open Set MeasureTheory
namespace EveryGenus37.Conformal.Charts

variable {M ι : Type} [TopologicalSpace M] (C : Charts M ι)

def RawArea [MeasurableSpace M] (μ₀ : Measure M) : Prop :=
  ∀ i s, MeasurableSet s → s ⊆ (C.chart i).target →
    μ₀ ((C.chart i).symm '' s) = ∫⁻ z : ℂ in s, ENNReal.ofReal (density (C.order i) z ^ 2)

end EveryGenus37.Conformal.Charts
