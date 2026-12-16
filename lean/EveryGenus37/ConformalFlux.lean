import EveryGenus37.ConformalProfile
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! For a function of the squared radius the planar Laplacian is four
times the derivative of the radial flux s*v'(s). The singular profile's
flux has limit one half, while the regularized flux vanishes at zero. -/
open Real Set Filter
open scoped Topology ContDiff
noncomputable section
namespace EveryGenus37.Conformal

def rawFlux (s : ℝ) := 1 / 2 + 2 * s^2 / (1-s^2)
def radialFlux (R s : ℝ) := s * deriv (radialLog R) s

theorem core_deriv (R s : ℝ) : HasDerivAt (core R) 1 s :=
  (hasDerivAt_id' s).const_add (log R - 3)

theorem raw_deriv {s : ℝ} (hs : 0 < s) (hu : s < 1) :
    HasDerivAt raw (rawFlux s / s) s := by
  have hd : 1 - s^2 ≠ 0 := by nlinarith
  convert (((Real.hasDerivAt_log hs.ne').div_const 2).const_add (log 4)).sub
    ((((hasDerivAt_id' s).pow 2).const_sub 1).log hd) using 1
  · rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold rawFlux
  field_simp
  ring

theorem rawFlux_deriv {s : ℝ} (hs : 0 ≤ s) (hu : s < 1) :
    HasDerivAt rawFlux (4 * s / (1-s^2)^2) s := by
  have hd : 1 - s^2 ≠ 0 := by nlinarith
  have d := (hasDerivAt_id' s).pow 2
  convert ((d.const_mul 2).div (d.const_sub 1) hd).const_add (1/2) using 1
  · rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem radialFlux_eq {s : ℝ} (R : ℝ) (hs : 0 < s) (hu : s < 1) :
    radialFlux R s =
      s + smoothTransition (raw s - core R s) * (rawFlux s - s) := by
  have he : radialLog R =ᶠ[𝓝 s] (fun t => core R t + rounded (raw t - core R t)) := by
    filter_upwards [lt_mem_nhds hs] with u h
    exact congrArg (fun x => core R u + rounded x) (ite_eq_left h)
  have h := (core_deriv R s).add ((rounded_deriv _).comp s
    ((raw_deriv hs hu).sub (core_deriv R s)))
  rw [radialFlux, he.deriv_eq]
  change s * deriv (core R + rounded ∘ (raw - core R)) s = _
  rw [h.deriv, Pi.sub_apply]
  field_simp

theorem radialFlux_eq_zero (R : ℝ) : radialFlux R 0 = 0 := by simp [radialFlux]

theorem radialFlux_raw {R s : ℝ} (hr : 0 < R) (h : R^2 / 4 < s) (hu : s < 1) :
    radialFlux R s = rawFlux s := by
  have hs : 0 < s := lt_trans (by positivity) h
  have he : radialLog R =ᶠ[𝓝 s] raw := by
    filter_upwards [lt_mem_nhds h, gt_mem_nhds hu] with u h₁ h₂
    exact radial_eq_raw hr h₁.le h₂
  rw [radialFlux, he.deriv_eq, (raw_deriv hs hu).deriv, mul_div_cancel₀ _ hs.ne']

theorem radialFlux_at_zero (R : ℝ) : HasDerivAt (radialFlux R) 1 0 := by
  have h := (radial_at_zero R).deriv
  refine (hasDerivAt_id' 0).congr_of_eventuallyEq ?_
  filter_upwards [h] with s hs
  rw [radialFlux, hs, ((core_deriv R s).add_const (rounded 0)).deriv, mul_one]

theorem radialFlux_bound {R s : ℝ} (hR : 0 < R) (hr : R ≤ 1) (hs : 0 ≤ s) (hu : s < 1) :
    exp (2 * radialLog R s) ≤ 4 * deriv (radialFlux R) s := by
  have hy := core_small hR hr hu.le
  rcases hs.eq_or_lt with rfl | hp
  · rw [(radialFlux_at_zero R).deriv, radialLog, ite_eq_right (lt_irrefl (0:ℝ)), mul_one]
    have hh : rounded 0 ≤ 1 := by simpa using rounded_upper 0
    exact (Real.exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
  have he : radialFlux R =ᶠ[𝓝 s] (fun t =>
      t + smoothTransition (raw t - core R t) * (rawFlux t - t)) := by
    filter_upwards [lt_mem_nhds hp, gt_mem_nhds hu] with u h₁ h₂
    exact radialFlux_eq R h₁ h₂
  have ds : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := 1)).differentiable (by simp)
  have d := (hasDerivAt_id' s).add (((ds _).hasDerivAt.comp s
    ((raw_deriv hp hu).sub (core_deriv R s))).mul
      ((rawFlux_deriv hp.le hu).sub (hasDerivAt_id' s)))
  have de : HasDerivAt (fun t => t + smoothTransition (raw t - core R t) * (rawFlux t - t))
      (1 + (deriv smoothTransition (raw s - core R s) * (rawFlux s / s - 1) *
        (rawFlux s - s) + smoothTransition (raw s - core R s) *
        (4 * s / (1-s^2)^2 - 1))) s := d
  rw [he.deriv_eq, de.deriv, radialLog, ite_eq_left hp]
  refine (rounded_exp _ _ hy).trans ?_
  have hnn : 0 ≤ deriv smoothTransition (raw s - core R s) *
      (rawFlux s / s - 1) * (rawFlux s - s) := by
    rw [div_sub_one hp.ne', mul_assoc, div_mul_eq_mul_div, ← sq]
    exact mul_nonneg smoothTransition.monotone.deriv_nonneg (by positivity)
  have heq : exp (2 * raw s) = 4 * (4 * s / (1 - s^2)^2) := by
    rw [two_mul, exp_add, ← sq, raw_exp hp hu, div_pow, mul_pow, Real.sq_sqrt hp.le]
    ring
  rw [heq]
  linarith

end EveryGenus37.Conformal
