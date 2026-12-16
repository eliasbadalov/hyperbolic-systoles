import EveryGenus37.ConformalBanks
import Transfer.Sew.HyperbolicMetricSegments

/-! Pullback of the hyperbolic length element by ordinary disk charts
and by the two sheets of the square map, including its derivative at 0. -/
open Metric Filter SystolicGrowth.Sewn
open scoped Topology UpperHalfPlane
noncomputable section
namespace EveryGenus37.Conformal
open Slit

def diskDensity (z : ℂ) := 2 / (1 - ‖z‖^2)
def coneDensity (z : ℂ) := 4 * ‖z‖ / (1 - ‖z‖^4)

def diskDeriv (w : Frames) (t : ℝ) (b : Bool) (z : ℂ) :=
  gluingDeckComplexDeriv w (gluingCenteredCayley (vertical t) (turn b z)) *
    (gluingCenteredCayleyDeriv (vertical t) (turn b z) * turn b 1)

theorem turn_deriv (b : Bool) (z : ℂ) : HasDerivAt (turn b) (turn b 1) z := by
  cases b
  · exact hasDerivAt_id' z
  · exact (hasDerivAt_id' z).neg

theorem diskPoint_deriv (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun u => (diskPoint w t b u : ℂ)) (diskDeriv w t b z) z := by
  have h := (gluingCenteredCayley_hasDerivAt (vertical t) (turn_ball b hz)).comp z
    (turn_deriv b z)
  let p := gluingDiscChartInverse (vertical t) ⟨turn b z, turn_ball b hz⟩
  have hi : 0 < (gluingCenteredCayley (vertical t) (turn b z)).im := p.im_pos
  refine ((gluingDeckComplex_hasDerivAt w hi).comp z h).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with u hu
  rw [diskPoint_eq w t b hu, ← gluingDeckComplex_coe, gluingDiscChartInverse_coe]
  rfl

theorem cayley_speed (o : ℍ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖gluingCenteredCayleyDeriv o z‖ / (gluingDiscChartInverse o ⟨z,hz⟩).im = diskDensity z := by
  have hp : ‖(1 : ℂ) - z‖ ≠ 0 := norm_ne_zero_iff.mpr
    (SystolicGrowth.Vendored.RiemannDynamics.one_sub_ne_zero_of_mem_ball hz)
  have hu : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
  have hn : 1 - ‖z‖^2 ≠ 0 := by nlinarith [norm_nonneg z]
  rw [gluingDiscChartInverse_im, gluingCenteredCayleyDeriv, norm_div,
    norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos o.im_pos, Complex.norm_I, Complex.norm_ofNat, diskDensity]
  field_simp [o.im_pos.ne']

theorem disk_speed (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskDeriv w t b z‖ / (diskPoint w t b z).im = diskDensity z := by
  let p := gluingDiscChartInverse (vertical t) ⟨turn b z, turn_ball b hz⟩
  have h := gluingDeckComplexDeriv_poincare_speed w p
    (gluingCenteredCayleyDeriv (vertical t) (turn b z) * turn b 1)
  rw [diskPoint_eq w t b hz]
  refine h.trans ?_
  unfold p
  rw [norm_mul, norm_turn, norm_one, mul_one, cayley_speed (vertical t) (turn_ball b hz)]
  simp only [diskDensity, norm_turn]

theorem diskDeriv_ne (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskDeriv w t b z ≠ 0 := by
  have hp : 0 < ‖diskDeriv w t b z‖ / (diskPoint w t b z).im := by
    rw [disk_speed w t b hz, diskDensity]
    exact div_pos (by norm_num) (by nlinarith [norm_nonneg z])
  intro h
  simp [h] at hp

theorem tip_deriv (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun u : ℂ => (diskPoint w t b (u^2) : ℂ))
      (diskDeriv w t b (z^2) * (2*z)) z := by
  have h := (diskPoint_deriv w t b (norm_square_lt hz)).comp z ((hasDerivAt_id' z).pow 2)
  simpa using! h

theorem tip_speed (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskDeriv w t b (z^2) * (2*z)‖ / (diskPoint w t b (z^2)).im = coneDensity z := by
  rw [norm_mul, mul_div_right_comm, disk_speed w t b (norm_square_lt hz),
    norm_mul, Complex.norm_ofNat, diskDensity, norm_pow, coneDensity]
  ring

theorem tip_deriv_zero_iff (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (fun u : ℂ => (diskPoint w t b (u^2) : ℂ)) z = 0 ↔ z = 0 := by
  rw [(tip_deriv w t b hz).deriv]
  simp [diskDeriv_ne w t b (norm_square_lt hz)]

end EveryGenus37.Conformal
