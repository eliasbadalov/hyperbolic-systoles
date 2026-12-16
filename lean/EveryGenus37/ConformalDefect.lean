import EveryGenus37.ConformalTip
import EveryGenus37.ConformalPolar

/-! The exact contribution of one four-pi tip to total negative curvature.
The cut-off and derivative are those of the same smooth metric used for
length comparison. -/
open Real Metric Set MeasureTheory
open scoped ContDiff
namespace EveryGenus37.Conformal

private theorem integrate_flux {R : ℝ} (hr : 0 < R) (hu : R < 1)
    (f : ℂ → ℝ) (F : ℝ → ℝ)
    (hs : ∀ s, 0 ≤ s → s < 1 → ContDiffAt ℝ ∞ F s)
    (he : ∀ z : ℂ, ‖z‖ < 1 → f z = 4 * deriv F (‖z‖ ^ 2)) :
    (∫ z : ℂ in ball 0 R, f z) = π * (4 * (F (R^2) - F 0)) := by
  have hd (s : ℝ) (h : s ∈ Icc 0 (R^2)) :=
    hs s h.1 (h.2.trans_lt (pow_lt_one₀ hr.le hu (by decide)))
  have hc : ContinuousOn (deriv F) (Icc 0 (R^2)) := fun s h =>
    ((hd s h).derivWithin (m := 1) (by simp)).continuousAt.continuousWithinAt
  have hft : (∫ s in (0:ℝ)..(R^2), deriv F s) = F (R^2) - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · rw [uIcc_of_le (sq_nonneg R)]
      exact fun s h => ((hd s h).differentiableAt (by simp)).hasDerivAt
    · exact hc.intervalIntegrable_of_Icc (sq_nonneg _)
  calc
    _ = ∫ z : ℂ in ball 0 R, 4 * deriv F (‖z‖ ^ 2) := by
      apply setIntegral_congr_fun measurableSet_ball
      exact fun z hz => he z (lt_trans (by simpa only [mem_ball, dist_zero_right] using hz) hu)
    _ = _ := by
      rw [integral_const_mul, radial_integral hr.le hc, hft]
      ring

theorem cone_area {R : ℝ} (hr : 0 < R) (hu : R < 1) :
    (∫ z : ℂ in ball 0 R, coneDensity z ^ 2) = π * (4 * (rawFlux (R^2) - 1/2)) := by
  have h0 : rawFlux 0 = 1/2 := by norm_num [rawFlux]
  rw [← h0]
  apply integrate_flux hr hu _ rawFlux
  · intro s hs h
    have hn : 1 - s^2 ≠ 0 := by nlinarith
    unfold rawFlux
    fun_prop (disch := assumption)
  · intro z hz
    rw [(rawFlux_deriv (sq_nonneg _) (pow_lt_one₀ (norm_nonneg _) hz (by decide))).deriv]
    rw [coneDensity, div_pow]
    ring

theorem tip_defect {R : ℝ} (hr : 0 < R) (hu : R < 1) :
    (∫ z : ℂ in ball 0 R, Laplacian.laplacian (tipLog R) z) =
      2 * π + ∫ z : ℂ in ball 0 R, coneDensity z ^ 2 := by
  have hs (s : ℝ) (hs : 0 ≤ s) (h : s < 1) : ContDiffAt ℝ ∞ (radialFlux R) s := by
    exact contDiffAt_id.mul ((radial_smooth R hs h).derivWithin (m := ∞) (by simp))
  rw [integrate_flux hr hu _ _ hs (fun _ hz => tip_laplacian R hz),
    radialFlux_eq_zero, radialFlux_raw hr (by nlinarith : R^2/4 < R^2)
      (pow_lt_one₀ hr.le hu (by decide)), cone_area hr hu]
  ring

end EveryGenus37.Conformal
