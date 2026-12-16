import EveryGenus37.SlitFlow
import Transfer.Sew.GluingCayleyMetric

/-! Holomorphic disk coordinates aligned with the directed slit.
The half-turn at the terminal tip keeps the positive radius directed
into the slit and preserves the complex orientation. -/
open Metric Set SystolicGrowth SystolicGrowth.Sewn SystolicGrowth.Vendored.RiemannDynamics
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37.Conformal
open Slit

def turn (b : Bool) (z : ℂ) := if b then -z else z

@[simp] theorem turn_turn (b : Bool) (z : ℂ) : turn b (turn b z) = z := by
  cases b <;> simp [turn]

@[simp] theorem norm_turn (b : Bool) (z : ℂ) : ‖turn b z‖ = ‖z‖ := by
  cases b <;> simp [turn]

theorem turn_continuous (b : Bool) : Continuous (turn b) := by
  cases b
  · exact continuous_id
  · exact continuous_id.neg

theorem turn_ball (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) : turn b z ∈ ball (0 : ℂ) 1 := by
  simpa only [mem_ball, dist_zero_right, norm_turn] using hz

def diskPoint (w : Frames) (t : ℝ) (b : Bool) (z : ℂ) : ℍ :=
  if h : ‖z‖ < 1 then w • gluingDiscChartInverse (vertical t) ⟨turn b z, turn_ball b h⟩
  else path w t

theorem diskPoint_eq (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskPoint w t b z =
      w • gluingDiscChartInverse (vertical t) ⟨turn b z, turn_ball b hz⟩ :=
  dite_eq_left hz

theorem diskPoint_continuous (w : Frames) (t : ℝ) (b : Bool) :
    ContinuousOn (diskPoint w t b) (ball 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : ball (0 : ℂ) 1 → ball (0 : ℂ) 1 :=
    fun z => ⟨turn b z, turn_ball b (by simpa only [mem_ball, dist_zero_right] using z.property)⟩
  have hf : Continuous f :=
    ((turn_continuous b).comp continuous_subtype_val).subtype_mk _
  have hh : (ball (0 : ℂ) 1).domRestrict (diskPoint w t b) =
      (fun z => w • gluingDiscChartInverse (vertical t) (f z)) :=
    funext fun z => diskPoint_eq w t b (by simpa only [mem_ball, dist_zero_right] using z.property)
  rw [hh]
  exact continuous_const.smul ((gluingDiscChartInverse_continuous _).comp hf)

def diskCoord (w : Frames) (t : ℝ) (b : Bool) (y : ℍ) : ℂ :=
  turn b (discChart (vertical t) (w⁻¹ • y))

theorem diskCoord_norm (w : Frames) (t : ℝ) (b : Bool) (y : ℍ) :
    ‖diskCoord w t b y‖ = Real.tanh (dist (path w t) y / 2) := by
  rw [diskCoord, norm_turn, norm_discChart_eq_tanh_half_dist, path,
    ← dist_smul w (vertical t) (w⁻¹ • y), smul_inv_smul]

theorem diskCoord_lt (w : Frames) (t : ℝ) (b : Bool) (y : ℍ) :
    ‖diskCoord w t b y‖ < 1 := by
  rw [diskCoord_norm]
  exact (le_abs_self _).trans_lt (Real.abs_tanh_lt_one _)

theorem diskCoord_point (w : Frames) (t : ℝ) (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    diskCoord w t b (diskPoint w t b z) = z := by
  rw [diskCoord, diskPoint_eq w t b hz, inv_smul_smul, discChart_gluingDiscChartInverse]
  exact turn_turn b z

theorem diskPoint_coord (w : Frames) (t : ℝ) (b : Bool) (y : ℍ) :
    diskPoint w t b (diskCoord w t b y) = y := by
  rw [diskPoint_eq w t b (diskCoord_lt w t b y)]
  apply (MulAction.injective w⁻¹)
  dsimp only
  rw [inv_smul_smul]
  apply discChart_injective (vertical t)
  rw [discChart_gluingDiscChartInverse]
  exact turn_turn b _

def diskMap (w : Frames) (t : ℝ) (b : Bool) : OpenPartialHomeomorph ℂ ℍ where
  toFun := diskPoint w t b
  invFun := diskCoord w t b
  source := ball 0 1
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => by simpa using diskCoord_lt w t b y
  left_inv' := fun _ h => diskCoord_point w t b (by simpa using h)
  right_inv' := fun y _ => diskPoint_coord w t b y
  open_source := isOpen_ball
  open_target := isOpen_univ
  continuousOn_toFun := diskPoint_continuous w t b
  continuousOn_invFun := ((turn_continuous b).comp
    ((continuous_discChart _).comp (continuous_const.smul continuous_id))).continuousOn

theorem diskPoint_inj (w : Frames) (t : ℝ) (b : Bool) :
    Set.InjOn (diskPoint w t b) (ball 0 1) := (diskMap w t b).injOn

theorem diskPoint_axis (w : Frames) (t : ℝ) (b : Bool) {z : ℂ}
    (hz : ‖z‖ < 1) (h : z.im = 0) :
    diskPoint w t b z = path w (t +
      Real.log ((1 + (turn b z).re) / (1 - (turn b z).re))) := by
  have hi : (turn b z).im = 0 := by cases b <;> simp [turn, h]
  have hx := (Complex.abs_re_le_norm (turn b z)).trans_lt ((norm_turn b z).trans_lt hz)
  obtain ⟨hl, hu⟩ := abs_lt.mp hx
  have hp : 0 < (1 + (turn b z).re) / (1 - (turn b z).re) :=
    div_pos (by linarith) (sub_pos.mpr hu)
  rw [diskPoint_eq w t b hz, path]
  congr 1
  apply UpperHalfPlane.coe_injective
  rw [gluingDiscChartInverse_coe, gluingCenteredCayley_eq]
  have he (s : ℝ) : (vertical s : ℂ) = (Real.exp s : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_im, Complex.I_re, zero_mul, mul_zero, sub_zero]
      rfl
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, mul_one,
        zero_mul, add_zero]
      rfl
  simp only [show (vertical t).re = 0 from rfl, show (vertical t).im = Real.exp t from rfl,
    Complex.ofReal_zero, zero_add, he, Real.exp_add, Real.exp_log hp]
  push_cast
  have hh : ((turn b z).re : ℂ) = turn b z := by apply Complex.ext <;> simp [hi]
  rw [hh]
  ring

theorem diskPoint_zero (w : Frames) (t : ℝ) (b : Bool) :
    diskPoint w t b 0 = path w t := by
  rw [diskPoint_axis w t b (by simp : ‖(0:ℂ)‖ < 1) rfl]
  simp [turn]

end EveryGenus37.Conformal
