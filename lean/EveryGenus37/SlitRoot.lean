import EveryGenus37.ConformalDensity
import Transfer.Sew.HalfPlaneSpinMultiplier

/-!
An explicit holomorphic square root of each disk development derivative.
The orientation choice is fixed by the numerator at the disk center.
Changing the frame acts by the genuine SL₂ denominator, so even the
central sign is retained.
-/

open Metric Set SystolicGrowth.Sewn
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37.Slit
open Conformal

def diskScalar (t : ℝ) (b : Bool) : ℂ :=
  (Real.sqrt (Real.exp t) : ℂ) * (1 + Complex.I) * (if b then Complex.I else 1)

theorem diskScalar_sq (t : ℝ) (b : Bool) :
    diskScalar t b ^ 2 = (Real.exp t : ℂ) * 2 * Complex.I * Conformal.turn b 1 := by
  have hs : (Real.sqrt (Real.exp t) : ℂ)^2 = (Real.exp t : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Real.exp_pos t).le]
  have hi : (1 + Complex.I)^2 = 2 * Complex.I := by
    rw [add_sq,Complex.I_sq]
    ring
  rw [diskScalar,mul_pow,mul_pow,hs,hi]
  cases b <;> simp [Conformal.turn,Complex.I_sq] <;> ring

def diskRoot (w : Frames) (t : ℝ) (b : Bool) (z : ℂ) : ℂ :=
  diskScalar t b / (1 - Conformal.turn b z) /
    halfPlaneSpinDenominator w (diskPoint 1 t b z)

theorem diskRoot_sq (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskRoot w t b z ^ 2 = diskDeriv w t b z := by
  rw [diskRoot,div_pow,div_pow,diskScalar_sq,diskDeriv,gluingDeckComplexDeriv,
    gluingCenteredCayleyDeriv,halfPlaneSpinDenominator,diskPoint_eq 1 t b hz,one_smul,
    gluingDiscChartInverse_coe,show (vertical t).im = Real.exp t from rfl]
  ring

theorem diskRoot_deriv (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskRoot w t b z ^ 2 = deriv (fun u => (diskPoint w t b u : ℂ)) z := by
  rw [(diskPoint_deriv w t b hz).deriv,diskRoot_sq w t b hz]

theorem diskRoot_ne (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskRoot w t b z ≠ 0 := by
  intro h
  apply diskDeriv_ne w t b hz
  rw [← diskRoot_sq w t b hz,h]
  norm_num

theorem diskRoot_differentiable (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (diskRoot w t b) z := by
  have hp := (diskPoint_deriv 1 t b hz).differentiableAt
  have hd : DifferentiableAt ℂ (fun u => halfPlaneSpinDenominator w (diskPoint 1 t b u)) z :=
    ((differentiableAt_const (w 1 0 : ℂ)).mul hp).add (differentiableAt_const (w 1 1 : ℂ))
  have ht := SystolicGrowth.Vendored.RiemannDynamics.one_sub_ne_zero_of_mem_ball (turn_ball b hz)
  exact ((differentiableAt_const (diskScalar t b)).div
    ((differentiableAt_const (1:ℂ)).sub (turn_deriv b z).differentiableAt) ht).div hd
    (halfPlaneSpinDenominator_ne_zero w _)

theorem diskRoot_continuous (w : Frames) (t : ℝ) (b : Bool) :
    ContinuousOn (diskRoot w t b) (ball 0 1) :=
  fun _ h => (diskRoot_differentiable w t b (by simpa only [mem_ball,dist_zero_right] using h)
    ).continuousAt.continuousWithinAt

theorem diskRoot_mul (γ w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskRoot (γ*w) t b z =
      diskRoot w t b z / halfPlaneSpinDenominator γ (diskPoint w t b z) := by
  have h : w • diskPoint 1 t b z = diskPoint w t b z := by
    rw [diskPoint_eq 1 t b hz,one_smul,diskPoint_eq w t b hz]
  rw [diskRoot,diskRoot,halfPlaneSpinDenominator_mul,h,
    mul_comm (halfPlaneSpinDenominator γ _)]
  exact (div_div _ _ _).symm

theorem diskRoot_frame (w : Frames) (t : ℝ) (b : Bool) (z : ℂ) :
    diskRoot w t b z =
      diskRoot 1 t b z / halfPlaneSpinDenominator w (diskPoint 1 t b z) := by
  rw [diskRoot,diskRoot,halfPlaneSpinDenominator_one,div_one]

theorem diskRoot_negative (w : Frames) (t : ℝ) (b : Bool) (z : ℂ) :
    diskRoot (-w) t b z = -diskRoot w t b z := by
  rw [diskRoot,diskRoot,halfPlaneSpinDenominator_neg,div_neg]

theorem diskRoot_flip (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskRoot w t (!b) (-z) = Conformal.turn b Complex.I * diskRoot w t b z := by
  have hs : diskScalar t (!b) = Conformal.turn b Complex.I * diskScalar t b := by
    cases b <;> simp [diskScalar,Conformal.turn]
    · ring
    · linear_combination (Real.sqrt (Real.exp t) : ℂ) * (1 + Complex.I) * Complex.I_sq
  have ht : Conformal.turn (!b) (-z) = Conformal.turn b z := by
    cases b <;> simp [Conformal.turn]
  have hp : diskPoint 1 t (!b) (-z) = diskPoint 1 t b z := by
    rw [diskPoint_eq 1 t (!b) (by simpa using hz : ‖-z‖ < 1),diskPoint_eq 1 t b hz]
    exact congrArg (fun p => (1:Frames) • gluingDiscChartInverse (vertical t) p)
      (Subtype.ext ht)
  rw [diskRoot,diskRoot,hs,ht,hp]
  ring

end EveryGenus37.Slit

