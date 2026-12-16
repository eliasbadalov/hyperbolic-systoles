import EveryGenus37.ConformalTotal
import EveryGenus37.ConformalComparison
import EveryGenus37.AtlasMeasure
import EveryGenus37.MetricSewing

/-! Sew the marked donors through their branched charts. This reduction
separates the geometric input on the actual quotient and the lift of
the deck group from the analytic construction of the smooth metric. -/
open MeasureTheory Manifold Density Set
open scoped UpperHalfPlane Manifold ContDiff
namespace EveryGenus37.Conformal.Charts
open Slit Banks

variable {M ι : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ConnectedSpace M] [T2Space M] [CompactSpace M] (C : Charts M ι)
  {μ₀ : Measure M} [IsFiniteMeasure μ₀] {L : ℝ} {p q r : ℕ} {X : Surface p} {Y : Surface q}
  {a b : Fin (r+1) → Frames} {J : Fin (r+1) × AddCircle L → M}
  {P : SheetMap X a true J} {Q : SheetMap Y b false J}

theorem sew (hL : 0 < L) (h₀ : C.RawArea μ₀)
    (tips : Finset ι) (ht : ∀ i, i ∈ tips ↔ C.order i = 2)
    (hdis : Set.PairwiseDisjoint (↑tips : Set ι) (fun i => (C.chart i).source))
    (hc : tips.card = 2 * (r + 1))
    (ha : μ₀.real univ = 4 * Real.pi * ((p:ℝ)-1) + 4 * Real.pi * ((q:ℝ)-1))
    (hl : ∀ i, Layout P Q (C.chart i) (C.radius i) (C.order i))
    (loops : ∀ n, Contracts (rawSteps P Q) L n)
    (spin :
      letI := C.atlas.charted
      letI := C.atlas.manifold
      ∀ (μ : Measure M) [IsFiniteMeasure μ] (h : C.atlas.Area μ)
        (u : M → ℝ) (F : ℍ → M), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F →
          IsCoveringMap F → (C.background h).PullsBack u F → LiftedDeck F) :
    ∃ Z : Surface (p+q+r), L ≤ sys Z := by
  let _ := C.atlas.charted
  let _ := C.atlas.manifold
  obtain ⟨μ,hμ,h⟩ := C.atlas.exists_area
  exact metric_sewing hL (C.background h) (C.canonical h)
    (C.curvature_genus h h₀ tips ht hdis hc ha)
    (fun u F hf cov _ => spin μ h u F hf cov)
    (C.local_budget h hl) loops

end EveryGenus37.Conformal.Charts
