import EveryGenus37.ConformalChange
import EveryGenus37.AtlasJacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual Poincaré area of an injective sector development, allowing
the critical point on its boundary. Both coordinate axes are null. -/
open MeasureTheory Set Metric
open scoped UpperHalfPlane NNReal ENNReal
namespace EveryGenus37.Conformal
open Slit

theorem volume_im_zero : volume {z : ℂ | z.im = 0} = 0 := by
  refine Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) ?_
  intro h
  have he : Complex.I ∈ LinearMap.ker Complex.imLm := h.symm ▸ Submodule.mem_top
  exact one_ne_zero (show (1:ℝ) = 0 from he)

theorem volume_re_zero : volume {z : ℂ | z.re = 0} = 0 := by
  refine Measure.addHaar_submodule volume (LinearMap.ker Complex.reLm) ?_
  intro h
  have he : (1:ℂ) ∈ LinearMap.ker Complex.reLm := h.symm ▸ Submodule.mem_top
  exact one_ne_zero (show (1:ℝ) = 0 from he)

theorem diskPoint_volume (w : Frames) (t : ℝ) (d : Bool) {m : ℕ} (hm : m = 1 ∨ m = 2)
    {S : Set ℂ} (hs : MeasurableSet S) (hb : ∀ z ∈ S, ‖z‖ < 1)
    (hi : Set.InjOn (fun z : ℂ => diskPoint w t d (z^m)) S) :
    MeasurableSet ((fun z : ℂ => diskPoint w t d (z^m)) '' S) ∧
      volume ((fun z : ℂ => diskPoint w t d (z^m)) '' S) =
        ∫⁻ z : ℂ in S, ENNReal.ofReal (density m z ^ 2) := by
  let F : ℂ → ℍ := fun z => diskPoint w t d (z^m)
  let f : ℂ → ℂ := fun z => F z
  have hc : ContinuousOn F S := by
    refine (diskPoint_continuous w t d).comp (continuousOn_id.pow m) ?_
    intro z hz
    simp only [mem_ball,dist_zero_right,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (hb z hz) (by omega)
  have hme := hs.image_of_continuousOn_injOn hc hi
  have hf : InjOn f S := fun _ hx _ hy he =>
    hi hx hy (UpperHalfPlane.coe_injective he)
  have hj : ∀ z ∈ S, DifferentiableAt ℂ f z ∧
      ‖deriv f z‖ * (f z).im⁻¹ = density m z := by
    intro z hz
    obtain ⟨u,hu,he,_⟩ := development w t d hm (hb z hz)
    have hd : HasDerivAt f u z := hu
    exact ⟨hd.differentiableAt, by rw [hd.deriv, ← div_eq_mul_inv]; exact he⟩
  refine ⟨hme, ?_⟩
  have he : f '' S = UpperHalfPlane.coe '' (F '' S) :=
    (image_image UpperHalfPlane.coe F S).symm
  rw [UpperHalfPlane.volume_eq_lintegral, ← area_change f _ (fun z => z.im⁻¹) S hs hf hj, he]
  apply setLIntegral_congr_fun (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hme)
  rintro _ ⟨z,_,rfl⟩
  dsimp only
  rw [← ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_pow, one_div, NNReal.coe_inv, coe_nnnorm, Real.norm_eq_abs,
    UpperHalfPlane.coe_im, abs_of_pos z.im_pos]

end EveryGenus37.Conformal
