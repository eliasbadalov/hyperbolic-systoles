import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! The planar Laplacian in squared radial coordinates. -/
open Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace EveryGenus37.Conformal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 900000

theorem radial_laplacian (f : ℝ → ℝ)
    (hf : ∀ s : ℝ, 0 ≤ s → s < 1 → ContDiffAt ℝ ∞ f s) {z : ℂ} (hz : ‖z‖ < 1) :
    Laplacian.laplacian (fun w : ℂ => f (‖w‖ ^ 2)) z =
      4 * deriv (fun s => s * deriv f s) (‖z‖ ^ 2) := by
  have hd (w : ℂ) (h : ‖w‖ < 1) := hf (‖w‖ ^ 2) (sq_nonneg _)
    (pow_lt_one₀ (norm_nonneg _) h (by decide))
  have he : fderiv ℝ (fun w : ℂ => f (‖w‖ ^ 2)) =ᶠ[𝓝 z]
      (fun w => deriv f (‖w‖ ^ 2) • (2 • innerSL ℝ w)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    exact (((hd w hw).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt w
      (hasStrictFDerivAt_norm_sq w).hasFDerivAt).fderiv
  have hd' := ((hd z hz).derivWithin (m := 1) (by simp)).differentiableAt (by simp)
  have ha := hd'.hasDerivAt.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hb := (2 • (innerSL ℝ (E := ℂ))).hasFDerivAt (x := z)
  have hs := ha.smul hb
  have hf' : HasDerivAt (fun s => s * deriv f s)
      (1 * deriv f (‖z‖^2) + ‖z‖^2 * deriv (deriv f) (‖z‖^2)) (‖z‖^2) :=
    (hasDerivAt_id' _).mul hd'.hasDerivAt
  have hs' := hs.fderiv
  change fderiv ℝ (fun w : ℂ => deriv f (‖w‖ ^ 2) • (2 • innerSL ℝ w)) z = _ at hs'
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, he.fderiv_eq, hs', hf'.deriv]
  simp [Complex.inner]
  have hr (v : ℂ) : innerSL ℝ v (1:ℂ) = v.re := by
    change inner ℝ v (1:ℂ) = _
    simp [Complex.inner]
  have hi (v : ℂ) : innerSL ℝ v Complex.I = v.im := by
    change inner ℝ v Complex.I = _
    simp [Complex.inner]
  erw [hr z, hi z, hr 1, hi Complex.I]
  rw [Complex.one_re, Complex.I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

end EveryGenus37.Conformal
