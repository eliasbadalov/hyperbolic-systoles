import EveryGenus37.ConformalDisk

/-! A disk cut along its real diameter has the prescribed two banks.
Pulling the diameter back by the square map gives the four sectors
of the two sheets meeting at a slit tip. -/
open Metric Set SystolicGrowth SystolicGrowth.Sewn
open scoped UpperHalfPlane
namespace EveryGenus37.Conformal
open Slit

theorem diskPoint_re (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    (w⁻¹ • diskPoint w t b z).re =
      -(2 * Real.exp t * (turn b z).im) / Complex.normSq (1 - turn b z) := by
  rw [diskPoint_eq w t b hz, inv_smul_smul, ← UpperHalfPlane.coe_re,
    gluingDiscChartInverse_coe, gluingCenteredCayley_eq]
  simp only [show (vertical t).re = 0 from rfl, show (vertical t).im = Real.exp t from rfl,
    Complex.ofReal_zero, zero_add, Complex.div_re, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

theorem diskPoint_nonneg (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1)
    (h : (turn b z).im ≤ 0) : 0 ≤ (w⁻¹ • diskPoint w t b z).re := by
  rw [diskPoint_re w t b hz]
  exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
    (Complex.normSq_nonneg _)

theorem diskPoint_nonpos (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1)
    (h : 0 ≤ (turn b z).im) : (w⁻¹ • diskPoint w t b z).re ≤ 0 := by
  rw [diskPoint_re w t b hz]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity) h))
    (Complex.normSq_nonneg _)

theorem diskPoint_re_zero (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    (w⁻¹ • diskPoint w t b z).re = 0 ↔ z.im = 0 := by
  have hne := SystolicGrowth.Vendored.RiemannDynamics.one_sub_ne_zero_of_mem_ball
    (turn_ball b hz)
  have hsq : Complex.normSq (1 - turn b z) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  rw [diskPoint_re w t b hz, div_eq_zero_iff, or_iff_left hsq]
  cases b <;> simp [turn, (Real.exp_pos t).ne']

theorem norm_square_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖z ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (by decide)

theorem turn_square_im (b : Bool) (z : ℂ) :
    (turn b (z ^ 2)).im = 2 * (if b then -(z.re * z.im) else z.re * z.im) := by
  cases b <;> simp [turn, sq, Complex.mul_im] <;> ring

theorem diskSquare_nonneg (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1)
    (h : (if b then -(z.re * z.im) else z.re * z.im) ≤ 0) :
    0 ≤ (w⁻¹ • diskPoint w t b (z ^ 2)).re := by
  apply diskPoint_nonneg w t b (norm_square_lt hz)
  rw [turn_square_im]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h

theorem diskSquare_nonpos (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1)
    (h : 0 ≤ (if b then -(z.re * z.im) else z.re * z.im)) :
    (w⁻¹ • diskPoint w t b (z ^ 2)).re ≤ 0 := by
  apply diskPoint_nonpos w t b (norm_square_lt hz)
  rw [turn_square_im]
  exact mul_nonneg (by norm_num) h

end EveryGenus37.Conformal
