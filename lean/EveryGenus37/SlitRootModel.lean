import EveryGenus37.SlitRoot
import EveryGenus37.SlitRootHalf

/-!
A common choice of development root for the regular and squared charts.
The lower half has a sign depending on the bank used by the chart. The
ratio on the axis depends only on the left bank, including when crossing
the center of a squared chart. At that center both roots vanish.
-/

open Metric Set SystolicGrowth.Sewn
open scoped UpperHalfPlane
noncomputable section
namespace EveryGenus37.Slit
open Conformal

def modelFactor (d : Bool) (m : ℕ) (upper : Bool) (z : ℂ) : ℂ :=
  if m = 1 then (if upper then 1 else Conformal.turn d 1) else tipRoot d upper z

def modelRoot (w : Frames) (t : ℝ) (d : Bool) (m : ℕ) (upper : Bool) (z : ℂ) : ℂ :=
  diskRoot w t d (z^m) * modelFactor d m upper z

def axisBank (d : Bool) (m : ℕ) (z : ℂ) : Bool :=
  if m = 1 ∨ 0 ≤ z.re then d else !d

private theorem power_small {z : ℂ} {m : ℕ} (hm : m = 1 ∨ m = 2) (hz : ‖z‖ < 1) :
    ‖z^m‖ < 1 := by
  rcases hm with rfl | rfl
  · simpa only [pow_one] using hz
  exact norm_square_lt hz

theorem modelFactor_continuous (d : Bool) (m : ℕ) (upper : Bool) :
    Continuous (modelFactor d m upper) := by
  by_cases h : m = 1
  · have hm : modelFactor d m upper = fun _ => if upper then 1 else Conformal.turn d 1 := by
      ext z
      simp [modelFactor,h]
    rw [hm]
    exact continuous_const
  have hm : modelFactor d m upper = tipRoot d upper := by
    ext z
    simp [modelFactor,h]
  rw [hm]
  exact tipRoot_continuous _ _

theorem modelRoot_continuous (w : Frames) (t : ℝ) (d : Bool) (m : ℕ) (upper : Bool)
    (hm : m = 1 ∨ m = 2) :
    ContinuousOn (modelRoot w t d m upper) (ball 0 1) := by
  have h : MapsTo (fun z : ℂ => z^m) (ball 0 1) (ball 0 1) := by
    intro z hz
    simp only [mem_ball,dist_zero_right] at hz ⊢
    exact power_small hm hz
  exact ((diskRoot_continuous w t d).comp (continuous_id.pow m).continuousOn h).mul
    (modelFactor_continuous d m upper).continuousOn

private theorem halfRoot_ne_any (upper : Bool) {z : ℂ} (h : z ≠ 0) : halfRoot upper z ≠ 0 := by
  intro he
  have hx : Real.sqrt (‖z‖ + z.re) = 0 := congrArg Complex.re he
  have hy : Real.sqrt (‖z‖ - z.re) = 0 := by
    have hi := congrArg Complex.im he
    cases upper <;> simpa [halfRoot] using hi
  have ha : 0 ≤ ‖z‖ + z.re := by linarith [Complex.abs_re_le_norm z,neg_le_abs z.re]
  have hb : 0 ≤ ‖z‖ - z.re := sub_nonneg.mpr (Complex.re_le_norm z)
  have hx' := Real.sq_sqrt ha
  have hy' := Real.sq_sqrt hb
  rw [hx] at hx'
  rw [hy] at hy'
  linarith [norm_pos_iff.mpr h]

theorem modelFactor_ne (d : Bool) (m : ℕ) (upper : Bool) {z : ℂ}
    (h : m = 1 ∨ z ≠ 0) : modelFactor d m upper z ≠ 0 := by
  by_cases he : m = 1
  · cases upper <;> cases d <;> simp [modelFactor,he,Conformal.turn]
  have hn := h.resolve_left he
  cases upper
  · cases d <;> simpa [modelFactor,he,tipRoot,Conformal.turn] using halfRoot_ne_any false hn
  · simpa [modelFactor,he,tipRoot] using halfRoot_ne_any true hn

theorem modelRoot_ne (w : Frames) (t : ℝ) (d : Bool) (m : ℕ) (upper : Bool)
    (hm : m = 1 ∨ m = 2) {z : ℂ} (hz : ‖z‖ < 1) (h : m = 1 ∨ z ≠ 0) :
    modelRoot w t d m upper z ≠ 0 :=
  mul_ne_zero (diskRoot_ne w t d (power_small hm hz)) (modelFactor_ne d m upper h)

theorem modelRoot_sq_of_one (w : Frames) (t : ℝ) (d upper : Bool)
    {z : ℂ} (hz : ‖z‖ < 1) :
    modelRoot w t d 1 upper z ^ 2 =
      deriv (fun v : ℂ => (diskPoint w t d (v^1) : ℂ)) z := by
  have hs : modelFactor d 1 upper z ^ 2 = 1 := by
    cases upper <;> cases d <;> simp [modelFactor,Conformal.turn]
  simp only [modelRoot,mul_pow,hs,mul_one,pow_one,diskRoot_sq w t d hz,
    (diskPoint_deriv w t d hz).deriv]

theorem modelRoot_sq (w : Frames) (t : ℝ) (d : Bool) (m : ℕ) (upper : Bool)
    (hm : m = 1 ∨ m = 2) {z : ℂ} (hz : ‖z‖ < 1)
    (hu : if upper then 0 ≤ z.im else z.im ≤ 0) :
    modelRoot w t d m upper z ^ 2 =
      deriv (fun v : ℂ => (diskPoint w t d (v^m) : ℂ)) z := by
  rcases hm with rfl | rfl
  · exact modelRoot_sq_of_one w t d upper hz
  rw [modelRoot,mul_pow,diskRoot_sq w t d (norm_square_lt hz),(tip_deriv w t d hz).deriv,
    modelFactor,ite_eq_right (by decide : (2:ℕ) ≠ 1),tipRoot_sq d upper hu]

theorem modelRoot_mul (γ w : Frames) (t : ℝ) (d : Bool) (m : ℕ) (upper : Bool)
    (hm : m = 1 ∨ m = 2) {z : ℂ} (hz : ‖z‖ < 1) :
    modelRoot (γ*w) t d m upper z =
      modelRoot w t d m upper z / halfPlaneSpinDenominator γ (diskPoint w t d (z^m)) := by
  rw [modelRoot,modelRoot,diskRoot_mul γ w t d (power_small hm hz),div_mul_eq_mul_div]

theorem modelFactor_axis (d : Bool) (m : ℕ) {z : ℂ} (hi : z.im = 0) :
    modelFactor d m false z = Conformal.turn (axisBank d m z) (modelFactor d m true z) := by
  by_cases h : m = 1
  · simp [modelFactor,axisBank,h]
  by_cases hr : 0 ≤ z.re
  · simpa [modelFactor,h,axisBank,hr] using tipRoot_pos d hi hr
  simpa [modelFactor,h,axisBank,hr] using tipRoot_neg d hi (le_of_not_ge hr)

theorem modelRoot_axis (w : Frames) (t : ℝ) (d : Bool) (m : ℕ) {z : ℂ} (hi : z.im = 0) :
    modelRoot w t d m false z = Conformal.turn (axisBank d m z) (modelRoot w t d m true z) := by
  rw [modelRoot,modelRoot,modelFactor_axis d m hi]
  cases axisBank d m z <;> simp [Conformal.turn]

theorem modelRoot_ratio (w : Frames) (t : ℝ) (d : Bool) (m : ℕ)
    (hm : m = 1 ∨ m = 2) {z : ℂ} (hz : ‖z‖ < 1) (h : m = 1 ∨ z ≠ 0) (hi : z.im = 0) :
    modelRoot w t d m false z / modelRoot w t d m true z = Conformal.turn (axisBank d m z) 1 := by
  rw [modelRoot_axis w t d m hi,div_eq_iff (modelRoot_ne w t d m true hm hz h)]
  cases axisBank d m z <;> simp [Conformal.turn]

end EveryGenus37.Slit

