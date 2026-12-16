import EveryGenus37.UniformBase

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
Adapted from SystolicGrowth through Transfer.Sew.GluingRiemannianMetric
and GluingConformalDirichlet. These identities use only the smooth atlas.
-/
open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped ContDiff Topology Manifold
noncomputable section
namespace EveryGenus37

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]

theorem atlas_forward (e : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M)
    (b : M) (hb : b ∈ e.source) :
    ((tangentBundleCore 𝓘(ℝ, ℂ) M).localTriv
      (⟨e, he⟩ : atlas ℂ M)).continuousLinearMapAt ℝ b =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e b := by
  calc
    _ = (tangentBundleCore 𝓘(ℝ, ℂ) M).coordChange
        (achart ℂ b) (⟨e, he⟩ : atlas ℂ M) b :=
      (tangentBundleCore 𝓘(ℝ, ℂ) M).localTriv_continuousLinearMapAt
        (by exact hb)
    _ = fderiv ℝ ((chartAt ℂ b).symm.trans e) (chartAt ℂ b b) := by
      rw [tangentBundleCore_coordChange]
      simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp_id, Function.id_comp, Set.range_id, fderivWithin_univ]
      rfl
    _ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e b := by
      simp only [mfderiv, ite_eq_left (mdifferentiableAt_atlas he hb),
        writtenInExtChartAt, mfld_simps, fderivWithin_univ]
      ext v
      rfl

theorem canonical_inverse (b x : M) (hx : x ∈ (chartAt ℂ b).source)
    (hc : chartAt ℂ b ∈ maximalAtlas 𝓘(ℝ, ℂ) ∞ M) (v : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) b).symm x v =
      conformalChartInverseTangent (chartAt ℂ b) hc x hx v := by
  let T := (tangentBundleCore 𝓘(ℝ, ℂ) M).localTriv (achart ℂ b)
  let y := conformalChartInverseTangent (chartAt ℂ b) hc x hx v
  have hy : T.continuousLinearMapAt ℝ x y = v := by
    rw [show T.continuousLinearMapAt ℝ x = _ from
      atlas_forward _ (chart_mem_atlas ℂ b) x hx]
    exact ((conformalChart_mdifferentiable _ hc).mfderiv hx).apply_symm_apply v
  have ht := T.symmL_continuousLinearMapAt (R := ℝ) (by exact hx) y
  change T.symm x v = y
  rw [← T.symmL_apply (R := ℝ) (by exact hx)]
  exact (congrArg (T.symmL ℝ x) hy).symm.trans ht

local instance : NeZero (Module.finrank ℝ ℂ) := ⟨by simp [Complex.finrank_real_complex]⟩

variable [MeasurableSpace M]

theorem MetricPatch.canonical_tensor {G : SmoothMetric M} {μ : Measure M}
    (Q : MetricPatch G μ) (b : M) (hc : Q.chart = chartAt ℂ b)
    (x : M) (hx : x ∈ Q.region) (v w : ℂ) :
    chartMetricInner G b (extChartAt 𝓘(ℝ, ℂ) b x) v w =
      Q.coefficient (Q.chart x) ^ 2 * (v.re * w.re + v.im * w.im) := by
  have hs := Q.region_subset hx
  have ha := Q.chart_mem
  have h := Q.metric_eq x hx hs v w
  rw [hc] at hs ha
  rw [chartMetricInner_extChartAt_eq_metricInner G b hs,
    canonical_inverse b x hs ha,canonical_inverse b x hs ha,hc]
  simp only [hc] at h
  exact h

end EveryGenus37
