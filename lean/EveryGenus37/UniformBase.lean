import Transfer.Sew.GluingConformalSmoothSolution

/-! Local data for the analytic part of uniformization. All charts are
in the smooth real maximal atlas. The hypotheses concern the background
metric before the conformal change. -/
open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
namespace EveryGenus37

abbrev SmoothMetric (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M]

structure MetricPatch (G : SmoothMetric M) (μ : Measure M) where
  chart : OpenPartialHomeomorph M ℂ
  chart_mem : chart ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M
  region : Set M
  region_open : IsOpen region
  region_subset : region ⊆ chart.source
  coefficient : ℂ → ℝ
  coefficient_smooth : ContDiffOn ℝ ∞ coefficient chart.target
  coefficient_pos : ∀ z ∈ chart.target, 0 < coefficient z
  metric_eq : ∀ b ∈ region, ∀ (h : b ∈ chart.source) (v w : ℂ),
    G.inner b (conformalChartInverseTangent chart chart_mem b h v)
      (conformalChartInverseTangent chart chart_mem b h w) =
      coefficient (chart b) ^ 2 * (v.re * w.re + v.im * w.im)
  area_eq : ∀ s : Set ℂ, MeasurableSet s → s ⊆ chart '' region →
    μ (chart.symm '' s) = ∫⁻ z : ℂ in s, ENNReal.ofReal (coefficient z ^ 2)

structure Background (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] [MeasurableSpace M] where
  metric : SmoothMetric M
  area : Measure M
  finite : IsFiniteMeasure area
  K : M → ℝ
  smooth : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ K
  negative : ∀ b, K b ≤ -1
  patch : M → MetricPatch metric area
  mem : ∀ b, b ∈ (patch b).region

attribute [instance] Background.finite

namespace Background
variable [CompactSpace M]

theorem uniform_bound (P : Background M) :
    ∃ B : ℝ, 1 < B ∧ ∀ b : M, 1 ≤ -P.K b ∧ -P.K b ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_univ : IsCompact (univ : Set M)).bddAbove_image
    P.smooth.continuous.neg.continuousOn
  refine ⟨max B 1 + 1, by linarith [le_max_right B 1], fun b => ⟨?_, ?_⟩⟩
  · linarith [P.negative b]
  · have hb : -P.K b ≤ B := hB ⟨b, mem_univ b, rfl⟩
    linarith [le_max_left B 1]

end Background
end EveryGenus37
