import Density.IndexArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Matrix UpperHalfPlane MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
namespace Density

/-- The closed hyperbolic disk 2 cosh(d(z,i)) ≤ T. -/
def disk (T : ℝ) : Set ℍ := {z | z.re^2 + z.im^2 + 1 ≤ T * z.im}

theorem disk_compact (T : ℝ) : IsCompact (disk T) := by
  have hd : IsClosed (disk T) := by
    unfold disk
    exact isClosed_le (by fun_prop) (by fun_prop)
  refine (isCompact_closedBall (I:ℍ) T).of_isClosed_subset hd ?_
  intro z hz
  change z.re^2+z.im^2+1 ≤ T*z.im at hz
  have hh : Real.cosh (dist z I) ≤ T/2 := by
    rw [UpperHalfPlane.cosh_dist', I_re,I_im, sub_zero, one_pow, mul_one]
    exact (div_le_iff₀ (by have := z.im_pos; positivity)).mpr (by linarith)
  rw [Real.cosh_eq] at hh
  exact mem_closedBall.mpr (by
    linarith [Real.add_one_le_exp (dist z I),Real.exp_pos (-(dist z I))])

theorem disk_entry (g : GL (Fin 2) ℝ) {R : ℝ}
    (h : ∀ i j, |g i j| ≤ R) :
    g • (I:ℍ) ∈ disk (4 * R^2 / |g.det.val|) := by
  let z := (I : ℍ)
  have he : (g • z).re^2 + (g • z).im^2 =
      Complex.normSq (num g z) / Complex.normSq (denom g z) := by
    rw [re_smul,im_smul,sq_abs,← Complex.normSq_div]
    simp only [Complex.normSq_apply, pow_two]
  have hg : 0 < |g.det.val| := abs_pos.mpr (Units.ne_zero _)
  have hd := normSq_denom_pos g z.im_ne_zero
  change (g • z).re^2 + (g • z).im^2 + 1 ≤ _ * (g • z).im
  rw [he,UpperHalfPlane.im_smul_eq_div_normSq,show z.im = 1 from rfl,mul_one,
    div_mul_div_comm, mul_comm (4 * R^2),mul_div_mul_left _ _ hg.ne',
    div_add_one hd.ne',div_le_div_iff_of_pos_right hd]
  have hb (i j : Fin 2) : (g i j)^2 ≤ R^2 := sq_le_sq.mpr ((h i j).trans (le_abs_self R))
  simp [num,denom,z,Complex.normSq_apply]
  nlinarith [hb 0 0,hb 0 1,hb 1 0,hb 1 1]

end Density
