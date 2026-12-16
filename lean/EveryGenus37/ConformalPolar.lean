import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Push forward planar area by the squared radius on the exact disk.
The computation uses only disk volumes and equality of finite measures
on the lower rays. -/
open Real Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace EveryGenus37.Conformal

theorem normSq_map {R : ℝ} (hR : 0 ≤ R) :
    Measure.map (fun z : ℂ => ‖z‖^2) (volume.restrict (closedBall 0 R)) =
      (NNReal.pi : ℝ≥0∞) • volume.restrict (Icc 0 (R^2)) := by
  let _ : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  apply Measure.ext_of_Iic
  intro a
  have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, smul_eq_mul]
  have h1 : ((fun z : ℂ => ‖z‖^2) ⁻¹' Iic a) ∩ closedBall 0 R =
      {z : ℂ | ‖z‖^2 ≤ min a (R^2)} := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_closedBall, dist_zero_right,
      mem_ofPred, le_min_iff, sq_le_sq₀ (norm_nonneg z) hR]
  have h2 : Iic a ∩ Icc 0 (R^2) = Icc 0 (min a (R^2)) := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]
    tauto
  rw [h1, h2, Real.volume_Icc, sub_zero]
  set b := min a (R^2)
  rcases le_or_gt 0 b with h | h
  · have he : {z : ℂ | ‖z‖^2 ≤ b} = closedBall 0 (√b) := by
      ext z
      simp only [mem_ofPred, mem_closedBall, dist_zero_right, le_sqrt (norm_nonneg z) h]
    rw [he, Complex.volume_closedBall, ← ENNReal.ofReal_pow (sqrt_nonneg _),
      Real.sq_sqrt h, mul_comm]
  · have he : {z : ℂ | ‖z‖^2 ≤ b} = ∅ := eq_empty_of_forall_notMem
      (fun z hz => not_lt_of_ge (sq_nonneg _) (lt_of_le_of_lt hz h))
    rw [he, measure_empty, ENNReal.ofReal_of_nonpos h.le, mul_zero]

theorem radial_integral {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (R^2))) :
    (∫ z : ℂ in ball 0 R, f (‖z‖^2)) = π * ∫ s in (0:ℝ)..(R^2), f s := by
  have he : ball (0:ℂ) R =ᵐ[volume] closedBall 0 R :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall (by simp)
      measurableSet_ball.nullMeasurableSet (isCompact_closedBall _ _).measure_lt_top.ne
  have hm : Measurable (fun z : ℂ => ‖z‖^2) := by fun_prop
  have ha : AEStronglyMeasurable f
      (Measure.map (fun z : ℂ => ‖z‖^2) (volume.restrict (closedBall 0 R))) := by
    rw [normSq_map hR]
    exact (hf.aestronglyMeasurable measurableSet_Icc).smul_measure _
  rw [Measure.restrict_congr_set he, ← integral_map hm.aemeasurable ha, normSq_map hR,
    integral_smul_measure, ENNReal.coe_toReal, NNReal.coe_real_pi, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (sq_nonneg R)]

end EveryGenus37.Conformal
