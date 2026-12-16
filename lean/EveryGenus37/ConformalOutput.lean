import EveryGenus37.ConformalAssembly
import EveryGenus37.ConformalBackground

/-! Smooth background and canonical charts on the unaltered glued space. -/
open MeasureTheory IsManifold Manifold
open scoped Manifold ContDiff
noncomputable section
namespace EveryGenus37.Conformal.Charts

variable {M ι : Type} [TopologicalSpace M] (C : Charts M ι) [MeasurableSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]

def background (ha : C.atlas.Area μ) :
    letI := C.atlas.charted
    letI := C.atlas.manifold
    Background M :=
  letI := C.atlas.charted
  letI := C.atlas.manifold
  C.atlas.background (fun _ => rfl) ha C.curvature C.curvature_laplace C.curvature_le

theorem canonical (ha : C.atlas.Area μ) :
    letI := C.atlas.charted
    letI := C.atlas.manifold
    (C.background ha).Canonical :=
  letI := C.atlas.charted
  letI := C.atlas.manifold
  C.atlas.background_canonical (fun _ => rfl) ha C.curvature C.curvature_laplace C.curvature_le

theorem coefficient_comparison (ha : C.atlas.Area μ) (b : M) :
    letI := C.atlas.charted
    letI := C.atlas.manifold
    let i := C.atlas.index b
    let P := C.background ha
    (P.patch b).chart = C.chart i ∧
      ∀ z ∈ (C.chart i).target, density (C.order i) z ≤ (P.patch b).coefficient z :=
  ⟨rfl, fun _ hz => coefficient_dominates _ _ (C.unit_lt _ hz)⟩

end EveryGenus37.Conformal.Charts
