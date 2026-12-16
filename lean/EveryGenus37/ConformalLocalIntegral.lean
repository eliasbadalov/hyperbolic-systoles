import EveryGenus37.AtlasJacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Change variables for a real integrand using the actual density on
an arbitrary open chart. No volume is assigned to the complement. -/
open Set MeasureTheory
open scoped ENNReal
namespace EveryGenus37.Conformal

variable {M : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

theorem chart_measure (e : OpenPartialHomeomorph M ℂ)
    {μ : Measure M} {d : ℂ → ℝ}
    (ha : ∀ s, MeasurableSet s → s ⊆ e.target →
      μ (e.symm '' s) = ∫⁻ z : ℂ in s, ENNReal.ofReal (d z ^ 2)) :
    μ.restrict e.source =
      ((volume.withDensity (fun z => ENNReal.ofReal (d z ^ 2))).restrict e.target).map e.symm := by
  ext S hs
  have hm : MeasurableSet (e '' (S ∩ e.source)) :=
    measurable_chart_image e (hs.inter e.open_source.measurableSet) inter_subset_right
  have he : e '' (S ∩ e.source) = e.target ∩ e.symm ⁻¹' S := by
    rw [e.image_eq_target_inter_inv_preimage inter_subset_right]
    ext z
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,e.map_target h.1⟩⟩
  have hm' (ν : Measure ℂ) : AEMeasurable e.symm (ν.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  rw [Measure.restrict_apply hs, Measure.map_apply_of_aemeasurable (hm' _) hs,
    Measure.restrict_apply' e.open_target.measurableSet, inter_comm _ e.target,
    ← he, withDensity_apply _ hm, ← ha _ hm (image_subset_iff.mpr fun _ h => e.map_source h.2)]
  exact congrArg (fun U => μ U) (e.symm_image_image_of_subset_source
    (show S ∩ e.source ⊆ e.source from inter_subset_right)).symm

theorem chart_integral (e : OpenPartialHomeomorph M ℂ)
    {μ : Measure M} {d : ℂ → ℝ}
    (ha : ∀ s, MeasurableSet s → s ⊆ e.target →
      μ (e.symm '' s) = ∫⁻ z : ℂ in s, ENNReal.ofReal (d z ^ 2))
    (hc : ContinuousOn d e.target) {f : M → ℝ} (hf : Continuous f) :
    (∫ x in e.source, f x ∂μ) = ∫ z in e.target, d z ^ 2 * f (e.symm z) := by
  have hm (ν : Measure ℂ) : AEMeasurable e.symm (ν.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have hd : AEMeasurable (fun z => ENNReal.ofReal (d z ^ 2)) (volume.restrict e.target) :=
    ((hc.pow 2).aemeasurable e.open_target.measurableSet).ennreal_ofReal
  rw [chart_measure e ha, integral_map (hm _) hf.aestronglyMeasurable,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hd
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ e.open_target.measurableSet]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]

end EveryGenus37.Conformal
