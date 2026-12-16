import EveryGenus37.ConformalMetric
import EveryGenus37.UniformCurvature

/-! Local conformal data give a global smooth metric in the preferred
charts of the same space, including the logarithmic curvature formula. -/
open Set Filter Manifold IsManifold MeasureTheory
open scoped ContDiff Topology Manifold
noncomputable section
namespace EveryGenus37.Conformal.Atlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M ι : Type} [TopologicalSpace M] (A : Atlas M ι)

def Curvature (K : M → ℝ) : Prop :=
  ∀ i z, z ∈ (A.chart i).target →
    Laplacian.laplacian (fun w => Real.log (A.coefficient i w)) z =
      -(A.coefficient i z ^ 2 * K ((A.chart i).symm z))

private theorem smooth_laplacian {f : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (Laplacian.laplacian f) z := by
  have hd := h.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have he := hd.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hm (u : ℂ) : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (fderiv ℝ f) w u u) z :=
    (he.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  exact (hm 1).add (hm Complex.I)

variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]

theorem smooth_curvature (h : A.Preferred) {K : M → ℝ} (hk : A.Curvature K) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ K := by
  intro x
  let i := A.index x
  have hx : x ∈ (A.chart i).source := A.index_mem x
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (A.chart i) x := by
    unfold i
    rw [h x]
    exact contMDiffAt_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas ℂ x)) (mem_chart_source ℂ x)
  have hp := A.pos i _ ((A.chart i).map_source hx)
  have hs := (A.smooth i).contDiffAt ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hx))
  have hl := (smooth_laplacian (hs.log hp.ne')).neg.div (hs.pow 2) (pow_ne_zero _ hp.ne')
  apply (hl.contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [(A.chart i).open_source.mem_nhds hx] with y hy
  change K y = -Laplacian.laplacian (fun w => Real.log (A.coefficient i w))
    (A.chart i y) / (A.coefficient i (A.chart i y))^2
  rw [hk i _ ((A.chart i).map_source hy), (A.chart i).left_inv hy, neg_neg,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (A.pos i _ ((A.chart i).map_source hy)).ne')]

variable [MeasurableSpace M] {μ : Measure M}

def patch (h : A.Preferred) (ha : A.Area μ) (b : M) : MetricPatch (A.metric h) μ where
  chart := chartAt ℂ b
  chart_mem := StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas ℂ b)
  region := (chartAt ℂ b).source
  region_open := (chartAt ℂ b).open_source
  region_subset := Subset.rfl
  coefficient := A.coefficient (A.index b)
  coefficient_smooth := by rw [← h b]; exact A.smooth _
  coefficient_pos := by rw [← h b]; exact A.pos _
  metric_eq := fun x _ hx v u => A.metric_chart h b x hx
    (StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas ℂ b)) v u
  area_eq := by
    intro s hs hsub
    rw [← h b] at hsub ⊢
    exact ha _ s hs (hsub.trans (Set.image_subset_iff.mpr fun _ hx => (A.chart _).map_source hx))

def background (h : A.Preferred) (ha : A.Area μ) [IsFiniteMeasure μ]
    (K : M → ℝ) (hk : A.Curvature K) (hn : ∀ x, K x ≤ -1) : Background M where
  metric := A.metric h
  area := μ
  finite := inferInstance
  K := K
  smooth := A.smooth_curvature h hk
  negative := hn
  patch := A.patch h ha
  mem := mem_chart_source ℂ

theorem background_canonical (h : A.Preferred) (ha : A.Area μ) [IsFiniteMeasure μ]
    (K : M → ℝ) (hk : A.Curvature K) (hn : ∀ x, K x ≤ -1) :
    (A.background h ha K hk hn).Canonical := by
  intro b
  refine ⟨rfl, ?_⟩
  have he := hk (A.index b) _ ((A.chart _).map_source (A.index_mem b))
  rw [(A.chart _).left_inv (A.index_mem b), h b] at he
  exact he

end EveryGenus37.Conformal.Atlas
