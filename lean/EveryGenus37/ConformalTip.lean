import EveryGenus37.ConformalFlux
import EveryGenus37.ConformalLaplacian
import EveryGenus37.ConformalDensity

/-! Smooth negative curvature and length comparison in the actual
coordinates of a cone chart. -/
open Real Metric
open scoped ContDiff
noncomputable section
namespace EveryGenus37.Conformal

def tipLog (R : ℝ) (z : ℂ) := radialLog R (‖z‖^2)

theorem tip_smooth (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (tipLog R) z := by
  exact (radial_smooth R (sq_nonneg _) (pow_lt_one₀ (norm_nonneg _) hz (by decide))).comp z
    (contDiff_norm_sq ℝ).contDiffAt

theorem tip_smoothOn (R : ℝ) : ContDiffOn ℝ ∞ (tipLog R) (ball 0 1) := by
  intro z hz
  exact (tip_smooth R (by simpa only [mem_ball, dist_zero_right] using hz)).contDiffWithinAt

theorem tip_laplacian (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    Laplacian.laplacian (tipLog R) z = 4 * deriv (radialFlux R) (‖z‖^2) :=
  radial_laplacian (radialLog R) (fun _ => radial_smooth R) hz

theorem tip_curvature {R : ℝ} (hr : 0 < R) (hu : R ≤ 1) {z : ℂ} (hz : ‖z‖ < 1) :
    exp (2 * tipLog R z) ≤ Laplacian.laplacian (tipLog R) z := by
  rw [tip_laplacian R hz]
  exact radialFlux_bound hr hu (sq_nonneg _) (pow_lt_one₀ (norm_nonneg _) hz (by decide))

theorem cone_eq_exp {z : ℂ} (h : 0 < ‖z‖) (hz : ‖z‖ < 1) :
    coneDensity z = exp (raw (‖z‖^2)) := by
  rw [raw_exp (sq_pos_of_pos h) (pow_lt_one₀ h.le hz (by decide)),
    sqrt_sq h.le, coneDensity, ← pow_mul]

theorem cone_le_tip (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    coneDensity z ≤ exp (tipLog R z) := by
  rcases (norm_nonneg z).eq_or_lt with h | h
  · rw [coneDensity, ← h, mul_zero, zero_div]
    exact (exp_pos _).le
  rw [cone_eq_exp h hz, exp_le_exp]
  exact radial_raw_le R (sq_pos_of_pos h)

theorem cone_eq_tip {R : ℝ} (hr : 0 < R) {z : ℂ} (hs : R / 2 ≤ ‖z‖) (hz : ‖z‖ < 1) :
    coneDensity z = exp (tipLog R z) := by
  have h := (half_pos hr).trans_le hs
  rw [cone_eq_exp h hz, tipLog, radial_eq_raw hr (by nlinarith : R^2 / 4 ≤ ‖z‖^2)
    (pow_lt_one₀ h.le hz (by decide))]

end EveryGenus37.Conformal
