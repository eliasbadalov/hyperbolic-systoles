import Transfer.Track
import Mathlib.Analysis.Normed.Module.Convex

open Set Metric SystolicGrowth.Sewn
open scoped UpperHalfPlane
namespace Transfer

/-- The Euclidean straight interpolation stays in every hyperbolic
ball containing its endpoints. Only continuity and the displacement
bound are needed, not a speed assertion about this interpolation. -/
theorem collapse_plane (o : ℍ) {r : ℝ} (hr : 0 < r) :
    ∃ f : ℍ → ℍ, Continuous f ∧ (∀ z, dist o z ≤ r → f z = o) ∧
      (∀ z, 2*r ≤ dist o z → f z = z) ∧ (∀ z, dist (f z) z ≤ 2*r) := by
  let t (z : ℍ) := min 1 (max 0 ((dist o z-r)/r))
  have ht : Continuous t := by unfold t; fun_prop
  have hl (z) : 0 ≤ t z := le_min zero_le_one (le_max_left _ _)
  have hu (z) : t z ≤ 1 := min_le_left _ _
  let c (z : ℍ) : ℂ := (1-t z) • (o:ℂ) + t z • (z:ℂ)
  have hc : Continuous c :=
    ((continuous_const.sub ht).smul continuous_const).add (ht.smul UpperHalfPlane.continuous_coe)
  have hp (z) : 0 < (c z).im := by
    simp only [c,Complex.add_im,Complex.smul_im,smul_eq_mul]
    rcases (hl z).eq_or_lt with h|h
    · rw [← h]; simpa using o.im_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hu z)) o.im_pos.le)
      (mul_pos h z.im_pos)
  let f (z) : ℍ := ⟨c z,hp z⟩
  have fixed (z) (h : 2*r ≤ dist o z) : f z = z := by
    have ht' : t z = 1 := min_eq_left (le_max_of_le_right ((le_div_iff₀ hr).mpr (by linarith)))
    apply UpperHalfPlane.ext
    change c z = _
    simp [c,ht']
  refine ⟨f,hc.upperHalfPlaneMk hp,?_,fixed,?_⟩
  · intro z h
    have ht' : t z = 0 := by
      unfold t
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr.le),
        min_eq_right zero_le_one]
    apply UpperHalfPlane.ext
    change c z = _
    simp [c,ht']
  · intro z
    rcases le_total (dist o z) (2*r) with h|h
    · let B := closedBall (z.center (2*r) : ℂ) (z.im * Real.sinh (2*r))
      have ho : (o:ℂ) ∈ B := UpperHalfPlane.dist_le_iff_dist_coe_center_le.mp h
      have hz : (z:ℂ) ∈ B := UpperHalfPlane.dist_le_iff_dist_coe_center_le.mp
        (show dist z z ≤ 2*r by rw [dist_self]; positivity)
      apply UpperHalfPlane.dist_le_iff_dist_coe_center_le.mpr
      exact convex_closedBall _ _ ho hz (sub_nonneg.mpr (hu z)) (hl z) (sub_add_cancel _ _)
    · rw [fixed z h,dist_self]; positivity

end Transfer
