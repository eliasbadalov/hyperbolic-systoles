import Transfer.Supply
import Transfer.Bridge
import Transfer.Sew.HyperbolicBallUpperVolume
import Transfer.Sew.HyperbolicParameters

open MeasureTheory Real SystolicGrowth.Sewn
open scoped UpperHalfPlane ENNReal
namespace Transfer

/-- Choose the free real parameter after specifying the circumference. -/
noncomputable def shift (g : ℕ) (L : ℝ) : ℝ :=
  (4 / 3 : ℝ) * log g - 2 * log (log g) - L

@[simp] theorem shift_target (g : ℕ) (L : ℝ) : targetSystole (shift g L) g = L := by
  unfold targetSystole shift
  ring

@[simp] theorem shift_radius (g : ℕ) (L : ℝ) :
    gluingRadius (shift g L) g = cutRadius (2 * L) := by
  rw [gluingRadius,shift_target,cutRadius]

@[simp] theorem shift_depth (g : ℕ) (L : ℝ) : gluingDepth (shift g L) g = L/2 := by
  rw [gluingDepth,shift_target]

/-- A disk at the requested separation scale occupies strictly less
than the area of a component. This works even for sublinear genera. -/
theorem room {g h : ℕ} {L : ℝ} (hl : 0 < L)
    (hs : 2 * cutRadius (2 * L) + L/2 ≤ (7 / 10 : ℝ) * log g)
    (ha : exp (14 / 15 * log g) ≤ (h:ℝ) - 1) (o : ℍ) :
    volume (Metric.ball o (2 * cutRadius (2 * L) + L/2)) <
      ENNReal.ofReal (4 * π * ((h:ℝ) - 1)) := by
  have hr : 0 < cutRadius (2 * L) := Real.arsinh_pos_iff.mpr (by positivity)
  apply lt_of_le_of_lt (volume_ball_le_ofReal_six_mul_exp_four_thirds o (by positivity))
  have hp := (exp_pos _).trans_le ha
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr
  have he : exp (4 * (2 * cutRadius (2 * L) + L / 2) / 3) ≤ (h : ℝ) - 1 :=
    le_trans (exp_le_exp.mpr (by linarith)) ha
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith [Real.pi_gt_three]) hp)

end Transfer
