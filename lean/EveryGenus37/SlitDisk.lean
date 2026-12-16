import Density.DiskArea
import Density.Poly.SurfaceOrbitMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Closed-ball estimates upstairs and on a fundamental domain.
The constant 128 is deliberately loose. It is independent of genus
and of the injectivity radius. The projection step counts all translates. -/

open MeasureTheory Set Real Metric UpperHalfPlane SystolicGrowth
open scoped UpperHalfPlane ENNReal MatrixGroups Pointwise

namespace EveryGenus37.Slit

attribute [local instance] Density.slInvariant

private theorem disk_at_I {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall (I : ℍ) r) ≤ ENNReal.ofReal (128 * (exp r - 1)) := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [closedBall_zero, UpperHalfPlane.volume_eq_lintegral, image_singleton]
    simp
  by_cases he : exp r ≤ 2
  · have hp : 0 < exp r - 1 := sub_pos.mpr (one_lt_exp_iff.mpr h)
    refine (Density.rectangle_area hp (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 2 by norm_num) _ ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
    intro z hz
    have hd := mem_closedBall.mp hz
    have hx := UpperHalfPlane.dist_le_iff_dist_coe_center_le.mp hd
    rw [dist_eq_norm, I_im, one_mul] at hx
    have hx' := (Complex.abs_re_le_norm _).trans hx
    rw [Complex.sub_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_re, center_re, I_re, sub_zero,
      Real.sinh_eq] at hx'
    have hu := im_le_im_mul_exp_dist z I
    have hl := im_div_exp_dist_le I z
    rw [I_im, one_mul] at hu
    rw [I_im, dist_comm] at hl
    exact ⟨by linarith [add_one_le_exp r, add_one_le_exp (-r)],
      (one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hd).trans he)).trans hl,
      hu.trans ((exp_le_exp.mpr hd).trans he)⟩
  have sub : closedBall (I : ℍ) r ⊆ Density.disk (2 * exp r) := by
    intro z hz
    have hd := mem_closedBall.mp hz
    have hc : Real.cosh (dist z I) ≤ exp r := by
      rw [Real.cosh_eq]
      linarith [exp_le_exp.mpr hd, exp_le_exp.mpr
        (show -dist z I ≤ r from (neg_nonpos.mpr dist_nonneg).trans hr)]
    rw [cosh_dist', I_re, I_im, sub_zero, one_pow, mul_one] at hc
    have hi := z.im_pos
    change z.re ^ 2 + z.im ^ 2 + 1 ≤ 2 * exp r * z.im
    linarith [(div_le_iff₀ (show 0 < 2 * z.im by positivity)).mp hc]
  exact (measure_mono sub).trans ((Density.disk_area (by positivity)).trans
    (ENNReal.ofReal_le_ofReal (by linarith)))

theorem disk_volume (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall z r) ≤ ENNReal.ofReal (128 * (exp r - 1)) := by
  have eq : (fun y : ℍ => z.toSL2R • y) ⁻¹' closedBall z r = closedBall (I : ℍ) r := by
    ext y
    rw [mem_preimage, mem_closedBall, mem_closedBall, ← dist_smul z.toSL2R y I, toSL2R_smul_I]
  rw [← measure_preimage_smul volume z.toSL2R, eq]
  exact disk_at_I hr

theorem projected_ball {p : ℕ} (X : UnmarkedQuotient p) {F : Set ℍ}
    (hf : IsFundamentalDomain X.deckGroup F volume) (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    volume ({y | X.liftOrbitDist z y ≤ r} ∩ F) ≤ ENNReal.ofReal (128 * (exp r - 1)) := by
  let : Countable X.deckGroup := X.countable
  have sub : {y | X.liftOrbitDist z y ≤ r} ∩ F ⊆
      ⋃ γ : X.deckGroup, γ • closedBall z r ∩ F := by
    rintro y ⟨hy, hF⟩
    obtain ⟨γ, he⟩ := X.exists_liftOrbitDist_eq_dist z y
    refine mem_iUnion.mpr ⟨γ⁻¹, ⟨γ • y, ?_, inv_smul_smul γ y⟩, hF⟩
    rw [mem_closedBall, dist_comm, ← he]
    exact hy
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [← hf.measure_eq_tsum]
  exact disk_volume _ hr

end EveryGenus37.Slit

