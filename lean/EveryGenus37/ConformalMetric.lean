import EveryGenus37.ConformalForm
import EveryGenus37.UniformFrame

/- Copyright (c) 2026. Released under Apache 2.0.
The coordinate calculations below adapt the tangent-bundle
trivialization calculations in Transfer.Sew.GluingRiemannianMetric
to an arbitrary indexed conformal atlas. -/
open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold ContinuousLinearMap
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
namespace EveryGenus37.Conformal.Atlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {M ι : Type} [TopologicalSpace M] (A : Atlas M ι)
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]

def Preferred : Prop := ∀ x : M, A.chart (A.index x) = chartAt ℂ x

def tensor (x : M) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℝ :=
  A.form (A.index x) ((A.chart (A.index x)) x)

private theorem triv_symm (b x : M) (hx : x ∈ (chartAt ℂ b).source) (v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symm x v =
      fderiv ℝ ((chartAt ℂ b).symm.trans (chartAt ℂ x)) (chartAt ℂ b x) v := by
  let Z := tangentBundleCore 𝓘(ℝ, ℂ) M
  have ht : x ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).baseSet := hx
  rw [← (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symmL_apply (R := ℝ) ht]
  have he : (Z.localTriv (achart ℂ b)).symmL ℝ x v =
      Z.coordChange (achart ℂ b) (achart ℂ x) x v :=
    congrArg (fun f : ℂ →L[ℝ] Z.Fiber x => f v) (Z.localTriv_symmL (by exact hx))
  refine he.trans ?_
  unfold Z
  rw [tangentBundleCore_coordChange]
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.range_id, fderivWithin_univ]
  rfl

theorem tensor_triv (h : A.Preferred) (b x : M) (hx : x ∈ (chartAt ℂ b).source) (v u : ℂ) :
    A.tensor x ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symm x v)
      ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symm x u) =
      A.form (A.index b) (chartAt ℂ b x) v u := by
  have h₀ : chartAt ℂ b x ∈
      ((A.chart (A.index b)).symm.trans (A.chart (A.index x))).source := by
    rw [h b, h x]
    refine ⟨(chartAt ℂ b).map_source hx, ?_⟩
    change (chartAt ℂ b).symm (chartAt ℂ b x) ∈ (chartAt ℂ x).source
    rw [(chartAt ℂ b).left_inv hx]
    exact mem_chart_source ℂ x
  have hp := A.form_pullback _ _ h₀ v u
  rw [triv_symm b x hx, triv_symm b x hx, tensor, h x]
  simp only [h b, h x, OpenPartialHomeomorph.trans_apply, (chartAt ℂ b).left_inv hx] at hp
  exact hp

theorem tensor_smooth (h : A.Preferred) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, (ℂ →L[ℝ] ℂ →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) x (A.tensor x)) := by
  intro b
  rw [Bundle.contMDiffAt_section]
  have hs : chartAt ℂ b b ∈ (A.chart (A.index b)).target := by
    rw [h b]
    exact (chartAt ℂ b).map_source (mem_chart_source ℂ b)
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ b) b :=
    contMDiffAt_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _
      (chart_mem_atlas ℂ b)) (mem_chart_source ℂ b)
  apply ((A.form_smooth _ hs).contMDiffAt.comp b hc).congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)] with x hx
  have ht : x ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).baseSet := hx
  ext v u
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ ht ht (Set.mem_univ x)]
  have hr (a : ℝ) : (trivializationAt ℝ (fun _ : M => ℝ) b).linearMapAt ℝ x a = a := by
    change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ x a = a
    rw [Bundle.Trivial.linearMapAt_trivialization]
    rfl
  rw [hr]
  exact A.tensor_triv h b x hx v u

def metric (h : A.Preferred) : SmoothMetric M where
  inner := A.tensor
  symm x v u := by
    change A.form (A.index x) (A.chart (A.index x) x) v u =
      A.form (A.index x) (A.chart (A.index x) x) u v
    rw [A.form_apply, A.form_apply]
    ring
  pos x v hv := A.form_pos _ ((A.chart (A.index x)).map_source (A.index_mem x)) v hv
  isVonNBounded x := A.form_bounded _ ((A.chart (A.index x)).map_source (A.index_mem x))
  contMDiff := A.tensor_smooth h

theorem metric_chart (h : A.Preferred) (b x : M) (hx : x ∈ (chartAt ℂ b).source)
    (hc : chartAt ℂ b ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M) (v u : ℂ) :
    (A.metric h).inner x (conformalChartInverseTangent (chartAt ℂ b) hc x hx v)
      (conformalChartInverseTangent (chartAt ℂ b) hc x hx u) =
      A.coefficient (A.index b) (chartAt ℂ b x) ^ 2 * (v.re * u.re + v.im * u.im) := by
  rw [← canonical_inverse b x hx hc, ← canonical_inverse b x hx hc]
  exact (A.tensor_triv h b x hx v u).trans (A.form_apply _ _ _ _)

end EveryGenus37.Conformal.Atlas
