import EveryGenus37.ConformalRound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact smoothing of the doubled hyperbolic disk at its cone point.
The scalar radial argument s is the squared Euclidean radius. -/
open Real Set Filter
open scoped Topology ContDiff
noncomputable section
namespace EveryGenus37.Conformal

def raw (s : ℝ) := log 4 + log s / 2 - log (1 - s^2)

def core (R s : ℝ) := log R - 3 + s

def radialLog (R s : ℝ) :=
  core R s + rounded (if 0 < s then raw s - core R s else 0)

theorem raw_exp {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    exp (raw s) = 4 * √s / (1 - s^2) := by
  rw [raw, exp_sub, exp_add, exp_log (by norm_num : (0:ℝ) < 4), exp_half,
    exp_log hs, exp_log (by nlinarith : 0 < 1 - s^2)]

theorem radial_raw_le (R : ℝ) {s : ℝ} (hs : 0 < s) : raw s ≤ radialLog R s := by
  rw [radialLog, ite_eq_left hs]
  linarith [rounded_ge (raw s - core R s)]

theorem core_small {R s : ℝ} (hR : 0 < R) (hr : R ≤ 1) (hs : s ≤ 1) : core R s + 1 ≤ 0 := by
  unfold core
  linarith [log_nonpos hR.le hr]

theorem radial_eq_raw {R s : ℝ} (hr : 0 < R) (h : R^2 / 4 ≤ s) (hu : s < 1) :
    radialLog R s = raw s := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h
  have hy : log R ≤ raw s := by
    rw [← exp_le_exp, exp_log hr, raw_exp hs hu, le_div_iff₀ (by nlinarith : 0 < 1 - s^2)]
    have hs' : R / 2 ≤ √s := (le_sqrt (by positivity) hs.le).mpr (by linarith)
    nlinarith [mul_nonneg hr.le (sq_nonneg s)]
  rw [radialLog, ite_eq_left hs, rounded_right (by unfold core; linarith)]
  ring

theorem radial_at_zero (R : ℝ) :
    radialLog R =ᶠ[𝓝 0] (fun s => core R s + rounded 0) := by
  have hc : Continuous (fun s => (1 - s^2) * exp (core R s)) := by
    unfold core
    fun_prop
  have hd : Continuous (fun s : ℝ => 4 * √s) := by fun_prop
  have hx : (4:ℝ) * √0 < (1 - (0:ℝ)^2) * exp (core R 0) := by simp [exp_pos]
  filter_upwards [hd.continuousAt.eventually_lt hc.continuousAt hx,
    gt_mem_nhds (by norm_num : (0:ℝ) < 1)] with s h hu
  unfold radialLog
  by_cases hs : 0 < s
  · have he : raw s ≤ core R s := by
      rw [← exp_le_exp, raw_exp hs hu, div_le_iff₀ (by nlinarith : 0 < 1 - s^2),
        mul_comm (exp _)]
      exact h.le
    rw [ite_eq_left hs, rounded_left (sub_nonpos.mpr he)]
  · rw [ite_eq_right hs]

theorem radial_smooth (R : ℝ) {s : ℝ} (hs : 0 ≤ s) (hu : s < 1) :
    ContDiffAt ℝ ∞ (radialLog R) s := by
  have hy : ContDiff ℝ ∞ (core R) := by unfold core; fun_prop
  rcases hs.eq_or_lt with rfl | hp
  · exact (hy.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq (radial_at_zero R)
  have hx : ContDiffAt ℝ ∞ raw s := by
    have h₁ : s ≠ 0 := hp.ne'
    have h₂ : 1 - s^2 ≠ 0 := by nlinarith
    unfold raw
    fun_prop (disch := assumption)
  refine (hy.contDiffAt.add (rounded_smooth.contDiffAt.comp s
    (hx.sub hy.contDiffAt))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hp] with u h
  simp only [radialLog, ite_eq_left h, Function.comp_apply]

end EveryGenus37.Conformal
