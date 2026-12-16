import EveryGenus37.ConformalTip
import EveryGenus37.ConformalChange

/-! The ordinary disk and regularized tip metrics both have curvature
at most minus one. Off the smaller disk the Laplacian formula is exact
with curvature minus one, so the curvature function agrees on overlaps. -/
open Real Metric Filter Set InnerProductSpace
open scoped ContDiff Topology
noncomputable section
namespace EveryGenus37.Conformal

private def diskRaw (s : ℝ) := log 2 - log (1 - s)

theorem disk_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < diskDensity z :=
  div_pos (by norm_num) (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide)))

theorem disk_smooth {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ diskDensity z := by
  have h : 1 - ‖z‖^2 ≠ 0 := by nlinarith [norm_nonneg z]
  exact contDiffAt_const.div (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) h

theorem disk_laplace {z : ℂ} (hz : ‖z‖ < 1) :
    Laplacian.laplacian (fun w => log (diskDensity w)) z = diskDensity z ^ 2 := by
  let s := ‖z‖^2
  have hs : s < 1 := pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have he : (fun w => log (diskDensity w)) =ᶠ[𝓝 z] (fun w : ℂ => diskRaw (‖w‖^2)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    exact log_div (by norm_num : (2:ℝ) ≠ 0)
      (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw (by decide))).ne'
  have hsm (t : ℝ) (_ : 0 ≤ t) (h : t < 1) : ContDiffAt ℝ ∞ diskRaw t := by
    exact contDiffAt_const.sub ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr h).ne')
  have hf : (fun t => t * deriv diskRaw t) =ᶠ[𝓝 s] (fun t => t / (1-t)) := by
    filter_upwards [gt_mem_nhds hs] with t ht
    have d : HasDerivAt diskRaw (1 / (1-t)) t := by
      convert ((((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht).ne').const_sub (log 2))
        using 1 <;> first | rfl | ring
    rw [d.deriv, mul_one_div]
  have hd : HasDerivAt (fun t : ℝ => t / (1-t)) (1 / (1-s)^2) s := by
    convert (hasDerivAt_id' s).div ((hasDerivAt_id' s).const_sub 1) (sub_pos.mpr hs).ne'
      using 1
    ring
  rw [(laplacian_congr_nhds he).eq_of_nhds, radial_laplacian diskRaw hsm hz, hf.deriv_eq,
    hd.deriv, diskDensity, div_pow]
  unfold s
  ring

theorem tip_laplace_outer {R : ℝ} (hr : 0 < R) {z : ℂ} (hs : R/2 < ‖z‖) (hz : ‖z‖ < 1) :
    Laplacian.laplacian (tipLog R) z = coneDensity z ^ 2 := by
  have hp := (half_pos hr).trans hs
  have hu := pow_lt_one₀ (norm_nonneg _) hz (by decide : 2 ≠ 0)
  have he : radialFlux R =ᶠ[𝓝 (‖z‖^2)] rawFlux := by
    have h : R^2/4 < ‖z‖^2 := by nlinarith
    filter_upwards [lt_mem_nhds h, gt_mem_nhds hu] with s h₁ h₂
    exact radialFlux_raw hr h₁ h₂
  rw [tip_laplacian R hz, he.deriv_eq, (rawFlux_deriv (sq_nonneg _) hu).deriv, coneDensity,
    div_pow]
  ring

def coefficient (m : ℕ) (R : ℝ) (z : ℂ) :=
  if m = 1 then diskDensity z else exp (tipLog R z)

theorem coefficient_pos (m : ℕ) (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < coefficient m R z := by
  unfold coefficient
  split
  · exact disk_pos hz
  · exact exp_pos _

theorem coefficient_smooth (m : ℕ) (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (coefficient m R) z := by
  by_cases h : m = 1
  · simpa only [show coefficient m R = diskDensity from funext fun _ => ite_eq_left h]
      using disk_smooth hz
  · rw [show coefficient m R = (fun x => exp (tipLog R x)) from funext fun _ => ite_eq_right h]
    exact (tip_smooth R hz).exp

theorem coefficient_dominates (m : ℕ) (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    density m z ≤ coefficient m R z := by
  by_cases h : m = 1
  · simp [density, coefficient, h]
  · simpa only [coefficient, density, ite_eq_right h] using cone_le_tip R hz

theorem coefficient_laplace (m : ℕ) {R : ℝ} (hr : 0 < R) (hu : R < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    coefficient m R z ^ 2 ≤ Laplacian.laplacian (fun w => log (coefficient m R w)) z := by
  by_cases h : m = 1
  · simp only [coefficient, ite_eq_left h, disk_laplace hz, le_refl]
  · simp only [coefficient, ite_eq_right h, log_exp]
    simpa only [two_mul, exp_add, sq] using tip_curvature hr hu.le hz

theorem coefficient_outer {m : ℕ} (hm : m = 1 ∨ m = 2) {R : ℝ} (hr : 0 < R)
    {z : ℂ} (hz : ‖z‖ < 1) (h : m = 2 → R/2 < ‖z‖) :
    coefficient m R z = density m z ∧
      Laplacian.laplacian (fun w => log (coefficient m R w)) z = coefficient m R z ^ 2 := by
  rcases hm with rfl | rfl
  · simp [coefficient, density, disk_laplace hz]
  · have he := cone_eq_tip hr (h rfl).le hz
    simp only [coefficient, density, show ¬ (2:ℕ) = 1 by decide, ↓reduceIte, log_exp,
      tip_laplace_outer hr (h rfl) hz, he, and_self]

end EveryGenus37.Conformal
