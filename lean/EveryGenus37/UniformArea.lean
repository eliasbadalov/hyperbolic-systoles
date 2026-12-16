import EveryGenus37.AtlasJacobian
import EveryGenus37.UniformBase
import Mathlib.Analysis.InnerProductSpace.NormDet

open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped Manifold Topology ContDiff UpperHalfPlane
noncomputable section
namespace EveryGenus37

theorem speed_jacobian (T : ℂ →L[ℝ] ℂ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ v, a * ‖T v‖ = b * ‖v‖) : |T.det| * a ^ 2 = b ^ 2 := by
  let u : ℂ →ₗᵢ[ℝ] ℂ := {
    toLinearMap := (a/b) • T.toLinearMap
    norm_map' := by
      intro x
      change ‖(a/b) • T x‖ = ‖x‖
      rw [norm_smul, Real.norm_of_nonneg (div_pos ha hb).le, div_mul_eq_mul_div, h,
        mul_comm b, mul_div_cancel_right₀ _ hb.ne'] }
  have ht := u.normDet_eq_one
  change ((a/b) • T.toLinearMap).normDet = 1 at ht
  rw [LinearMap.normDet_smul,LinearMap.normDet_eq_abs_det,Complex.finrank_real_complex,
    Real.norm_of_nonneg (div_pos ha hb).le, div_pow, div_mul_eq_mul_div, div_eq_iff
      (pow_ne_zero 2 hb.ne'),one_mul,mul_comm] at ht
  exact ht

theorem measurable_piece {X Y : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y} (hf : ContinuousOn f s)
    {t : Set Y} (ht : MeasurableSet t) : MeasurableSet (f ⁻¹' t ∩ s) := by
  have h : f ⁻¹' t ∩ s = Subtype.val '' ((s.domRestrict f) ⁻¹' t) := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
    · rintro ⟨⟨x,hx⟩,hy,rfl⟩
      exact ⟨hy,hx⟩
  rw [h]
  exact (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
    (hf.domRestrict.measurable ht)

namespace Background
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M] [BorelSpace M] (P : Background M)

def scaled (u : M → ℝ) : Measure M :=
  P.area.withDensity (fun x => ENNReal.ofReal (Real.exp (2*u x)))

theorem scaled_total [CompactSpace M] {u : M → ℝ} (hu : Continuous u) :
    (P.scaled u univ).toReal = ∫ x, Real.exp (2*u x) ∂P.area := by
  rw [scaled,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
    (show Continuous (fun x => Real.exp (2*u x)) by fun_prop).aestronglyMeasurable).symm

theorem scaled_chart {u : M → ℝ} (hu : Continuous u) (Q : MetricPatch P.metric P.area)
    (s : Set ℂ) (hs : MeasurableSet s) (h : s ⊆ Q.chart '' Q.region) :
    P.scaled u (Q.chart.symm '' s) =
      ∫⁻ z : ℂ in s, ENNReal.ofReal ((Real.exp (u (Q.chart.symm z)) * Q.coefficient z) ^ 2) := by
  let e := Q.chart
  let k (z : ℂ) := ENNReal.ofReal (Q.coefficient z ^ 2)
  let w (x : M) := ENNReal.ofReal (Real.exp (2*u x))
  have ht : s ⊆ e.target := h.trans (image_subset_iff.mpr
    fun _ hx => e.map_source (Q.region_subset hx))
  have hc := e.symm.continuousOn.mono ht
  have hcm := hc.aemeasurable (μ := (volume : Measure ℂ)) hs
  have hcm' := hcm.mono_ac (withDensity_absolutelyContinuous _ k)
  have hmap : Measure.map e.symm ((volume.restrict s).withDensity k) =
      P.area.restrict (e.symm '' s) := by
    ext t htm
    have hm := measurable_piece hs hc htm
    rw [Measure.map_apply_of_aemeasurable hcm' htm,Measure.restrict_apply htm,
      ← restrict_withDensity hs,Measure.restrict_apply' hs,withDensity_apply _ hm]
    rw [← Q.area_eq _ hm (inter_subset_right.trans h)]
    congr 1
    ext x
    constructor
    · rintro ⟨y,⟨hy,hys⟩,rfl⟩
      exact ⟨hy,y,hys,rfl⟩
    · rintro ⟨hx,y,hys,rfl⟩
      exact ⟨y,⟨hx,hys⟩,rfl⟩
  have hw : Measurable w := by unfold w; fun_prop
  have hk : AEMeasurable k (volume.restrict s) :=
    (((Q.coefficient_smooth.continuousOn.mono ht).pow 2).aemeasurable hs).ennreal_ofReal
  change P.area.withDensity w (e.symm '' s) = _
  rw [withDensity_apply _ (measurable_chart_image e.symm hs ht),← hmap,
    lintegral_map' hw.aemeasurable hcm']
  change (∫⁻ z, (w ∘ e.symm) z ∂(volume.restrict s).withDensity k) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hk
      (hw.comp_aemeasurable hcm)]
  apply setLIntegral_congr_fun hs
  intro z _
  change k z * w (e.symm z) = ENNReal.ofReal ((Real.exp (u (e.symm z)) * Q.coefficient z)^2)
  unfold k w
  rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat,mul_comm]

end Background
end EveryGenus37
