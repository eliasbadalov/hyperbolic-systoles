import EveryGenus37.UniformBase
import Transfer.Sew.UpperHalfPlaneIsometryAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped Manifold Topology ContDiff UpperHalfPlane
noncomputable section
namespace EveryGenus37.Background
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M]

/-- **Math.** Pullback identity for a covering from the Poincaré plane.
The metric on the right is the original background tensor. -/
def PullsBack (P : Background M) (u : M → ℝ) (F : ℍ → M) : Prop :=
  ∀ (z : ℍ) (v : ℂ), let w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F z v
    Real.exp (2*u (F z)) * P.metric.inner (F z) w w = ‖v‖ ^ 2 / z.im ^ 2

theorem speed {P : Background M} {u : M → ℝ} {F : ℍ → M}
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F) (hiso : P.PullsBack u F)
    (Q : MetricPatch P.metric P.area) (z : ℍ) (hz : F z ∈ Q.region) :
    ∃ T : ℂ →L[ℝ] ℂ, HasStrictFDerivAt
      (fun w : ℂ => Q.chart (F (UpperHalfPlane.ofComplex w))) T (z : ℂ) ∧
      ∀ v : ℂ, Real.exp (u (F z)) * Q.coefficient (Q.chart (F z)) * ‖T v‖ =
        z.im⁻¹ * ‖v‖ := by
  let I := modelWithCornersSelf ℝ ℂ
  let e := Q.chart
  let f (w : ℂ) := e (F (UpperHalfPlane.ofComplex w))
  have hs := Q.region_subset hz
  have he : ContMDiffAt I I ∞ e (F z) :=
    (contMDiffOn_of_mem_maximalAtlas Q.chart_mem).contMDiffAt (e.open_source.mem_nhds hs)
  have ho := upperHalfPlane_ofComplex_contMDiffAt_real z.im_pos
  have heF : ContMDiffAt I I ∞ (e ∘ F) (UpperHalfPlane.ofComplex (z:ℂ)) := by
    rw [UpperHalfPlane.ofComplex_apply]
    exact he.comp z (hF z)
  have hd : ContDiffAt ℝ ∞ f (z:ℂ) := contMDiffAt_iff_contDiffAt.mp
    (heF.comp (z:ℂ) ho)
  let T := fderiv ℝ f (z:ℂ)
  refine ⟨T,hd.hasStrictFDerivAt (by simp),?_⟩
  intro v
  have ht : T v = mfderiv I I e (F z) (mfderiv I I F z v) := by
    have h := mfderiv_comp_apply (z:ℂ) (heF.mdifferentiableAt (by simp))
      (ho.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv,upperHalfPlane_ofComplex_mfderiv_real,UpperHalfPlane.ofComplex_apply,
      mfderiv_comp_apply z (he.mdifferentiableAt (by simp)) ((hF z).mdifferentiableAt (by simp))] at h
    exact h
  have htv : conformalChartInverseTangent Q.chart Q.chart_mem (F z) hs (T v) =
      mfderiv I I F z v := by
    rw [ht]
    exact ((conformalChart_mdifferentiable _ Q.chart_mem).mfderiv hs).symm_apply_apply _
  have hm := Q.metric_eq (F z) hz hs (T v) (T v)
  rw [htv,← Complex.normSq_apply,Complex.normSq_eq_norm_sq] at hm
  have h := hiso z v
  dsimp only at h
  rw [hm] at h
  have hp := Q.coefficient_pos _ (Q.chart.map_source hs)
  have hzi := z.im_pos
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,← Real.exp_nat_mul, Nat.cast_ofNat,mul_pow,inv_pow]
  rw [div_eq_mul_inv,mul_comm (‖v‖ ^ 2)] at h
  rw [mul_assoc]
  exact h

end EveryGenus37.Background
