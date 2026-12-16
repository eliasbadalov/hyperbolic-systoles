import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! An exact one-sided regularization of the maximum of two log densities.
An extra unit of logarithmic room on the second profile pays the convexity
error in the curvature inequality. -/
open Real Set intervalIntegral
open MeasureTheory (volume)
open scoped ContDiff
noncomputable section
namespace EveryGenus37.Conformal

def rounded (u : ℝ) := 1 + ∫ t in (1 : ℝ)..u, smoothTransition t

theorem rounded_deriv (u : ℝ) : HasDerivAt rounded (smoothTransition u) u := by
  have h := smoothTransition.continuous
  exact (integral_hasDerivAt_right (h.intervalIntegrable 1 u)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add 1

theorem rounded_smooth : ContDiff ℝ ∞ rounded := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun u => (rounded_deriv u).differentiableAt,
    (funext (fun u => (rounded_deriv u).deriv) : deriv rounded = smoothTransition).symm ▸
      smoothTransition.contDiff⟩

theorem rounded_right {u : ℝ} (hu : 1 ≤ u) : rounded u = u := by
  have h : (∫ t in (1:ℝ)..u, smoothTransition t) = ∫ _t in (1:ℝ)..u, (1:ℝ) := by
    apply integral_congr
    rw [uIcc_of_le hu]
    exact fun _ ht => smoothTransition.one_of_one_le ht.1
  rw [rounded, h, integral_const, smul_eq_mul]
  ring

theorem rounded_left {u : ℝ} (hu : u ≤ 0) : rounded u = rounded 0 := by
  have h : (∫ t in (0:ℝ)..u, smoothTransition t) = ∫ _t in (0:ℝ)..u, (0:ℝ) := by
    apply integral_congr
    rw [uIcc_of_ge hu]
    exact fun _ ht => smoothTransition.zero_of_nonpos ht.2
  have hc := smoothTransition.continuous
  rw [rounded, rounded, ← integral_add_adjacent_intervals (hc.intervalIntegrable 1 0)
    (hc.intervalIntegrable 0 u), h, integral_const, smul_zero, add_zero]

theorem rounded_ge (u : ℝ) : u ≤ rounded u := by
  rcases le_total 1 u with h | h
  · exact (rounded_right h).ge
  have he := integral_mono_on (μ := volume) (g := fun _ => (1 : ℝ)) h
    (smoothTransition.continuous.intervalIntegrable u 1)
    (continuous_const.intervalIntegrable u 1) (fun t _ => smoothTransition.le_one t)
  rw [integral_const, smul_eq_mul] at he
  rw [rounded, integral_symm]
  linarith

theorem rounded_upper (u : ℝ) :
    rounded u ≤ smoothTransition u * u + (1 - smoothTransition u) := by
  rcases le_total 1 u with h | h
  · rw [rounded_right h, smoothTransition.one_of_one_le h]
    linarith
  have he := integral_mono_on (μ := volume) (f := fun _ => smoothTransition u) h
    (continuous_const.intervalIntegrable u 1)
    (smoothTransition.continuous.intervalIntegrable u 1)
    (fun _ ht => smoothTransition.monotone ht.1)
  rw [integral_const, smul_eq_mul] at he
  rw [rounded, integral_symm]
  linarith

theorem rounded_exp (x y : ℝ) (hy : y + 1 ≤ 0) :
    Real.exp (2 * (y + rounded (x-y))) ≤
      smoothTransition (x-y) * Real.exp (2*x) + (1 - smoothTransition (x-y)) * 4 := by
  let s := smoothTransition (x-y)
  have hp := smoothTransition.nonneg (x-y)
  have hq : 0 ≤ 1 - s := sub_nonneg.mpr (smoothTransition.le_one _)
  have e := convexOn_exp.2 (mem_univ (2*x)) (mem_univ (2*(y+1))) hp hq
    (by unfold s; ring)
  simp only [smul_eq_mul] at e
  refine le_trans (Real.exp_le_exp.mpr ?_) (e.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ hq)))
  · unfold s
    linarith [rounded_upper (x-y)]
  · exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)

end EveryGenus37.Conformal
