import EveryGenus37.ConformalDisk

/-!
Continuous branches of √(2z) on the two closed half-disks, equal on
the positive ray and opposite on the negative ray. The extra right-hand
sign at a terminal tip is kept explicit.
-/

open Set
noncomputable section
namespace EveryGenus37.Slit

def halfRoot (upper : Bool) (z : ℂ) : ℂ :=
  ⟨Real.sqrt (‖z‖ + z.re), if upper then Real.sqrt (‖z‖ - z.re)
    else -Real.sqrt (‖z‖ - z.re)⟩

theorem halfRoot_continuous (upper : Bool) : Continuous (halfRoot upper) := by
  have he : halfRoot upper = fun z : ℂ => (Real.sqrt (‖z‖ + z.re) : ℂ) +
      ((if upper then Real.sqrt (‖z‖ - z.re) else -Real.sqrt (‖z‖ - z.re) : ℝ) : ℂ)
        * Complex.I := funext fun z => (Complex.re_add_im (halfRoot upper z)).symm
  rw [he]
  cases upper <;> simp <;> fun_prop

theorem halfRoot_sq (upper : Bool) {z : ℂ}
    (hz : if upper then 0 ≤ z.im else z.im ≤ 0) : halfRoot upper z ^ 2 = 2*z := by
  have ha : 0 ≤ ‖z‖ + z.re := by linarith [Complex.abs_re_le_norm z,neg_le_abs z.re]
  have hb : 0 ≤ ‖z‖ - z.re := sub_nonneg.mpr (Complex.re_le_norm z)
  have hx := Real.sq_sqrt ha
  have hy := Real.sq_sqrt hb
  have hm : Real.sqrt (‖z‖ + z.re) * Real.sqrt (‖z‖ - z.re) = |z.im| := by
    rw [← Real.sqrt_mul ha,← sq_sub_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    rw [show z.re * z.re + z.im * z.im - z.re ^ 2 = z.im^2 by ring,Real.sqrt_sq_eq_abs]
  apply Complex.ext
  · cases upper <;> simp [halfRoot,sq,Complex.mul_re] <;> nlinarith
  · cases upper
    · change z.im ≤ 0 at hz
      rw [abs_of_nonpos hz] at hm
      simp [halfRoot,sq,Complex.mul_im]
      nlinarith
    · change 0 ≤ z.im at hz
      rw [abs_of_nonneg hz] at hm
      simp [halfRoot,sq,Complex.mul_im]
      nlinarith

theorem halfRoot_ne (upper : Bool) {z : ℂ}
    (hz : if upper then 0 ≤ z.im else z.im ≤ 0) (h : z ≠ 0) : halfRoot upper z ≠ 0 := by
  intro he
  have hh := halfRoot_sq upper hz
  rw [he,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
  exact mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) h hh.symm

theorem halfRoot_pos {z : ℂ} (hi : z.im = 0) (hr : 0 ≤ z.re) :
    halfRoot false z = halfRoot true z := by
  have hn : ‖z‖ = z.re := by
    have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hi]
    calc
      ‖z‖ = ‖(z.re:ℂ)‖ := congrArg norm he
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  simp [halfRoot,hn]

theorem halfRoot_neg {z : ℂ} (hi : z.im = 0) (hr : z.re ≤ 0) :
    halfRoot false z = -halfRoot true z := by
  have hn : ‖z‖ = -z.re := by
    have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hi]
    calc
      ‖z‖ = ‖(z.re:ℂ)‖ := congrArg norm he
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos hr]
  apply Complex.ext <;> simp [halfRoot,hn]

def tipRoot (d upper : Bool) (z : ℂ) : ℂ :=
  if upper then halfRoot true z else Conformal.turn d (halfRoot false z)

theorem tipRoot_continuous (d upper : Bool) : Continuous (tipRoot d upper) := by
  cases upper
  · exact (Conformal.turn_continuous d).comp (halfRoot_continuous false)
  · exact halfRoot_continuous true

theorem tipRoot_sq (d upper : Bool) {z : ℂ} (hz : if upper then 0 ≤ z.im else z.im ≤ 0) :
    tipRoot d upper z ^ 2 = 2*z := by
  cases upper
  · cases d <;> simpa [tipRoot,Conformal.turn] using halfRoot_sq false hz
  · exact halfRoot_sq true hz

theorem tipRoot_ne (d upper : Bool) {z : ℂ} (hz : if upper then 0 ≤ z.im else z.im ≤ 0)
    (h : z ≠ 0) : tipRoot d upper z ≠ 0 := by
  cases upper
  · cases d <;> simpa [tipRoot,Conformal.turn] using halfRoot_ne false hz h
  · exact halfRoot_ne true hz h

theorem tipRoot_pos (d : Bool) {z : ℂ} (hi : z.im = 0) (hr : 0 ≤ z.re) :
    tipRoot d false z = Conformal.turn d (tipRoot d true z) := by
  simp [tipRoot,halfRoot_pos hi hr]

theorem tipRoot_neg (d : Bool) {z : ℂ} (hi : z.im = 0) (hr : z.re ≤ 0) :
    tipRoot d false z = Conformal.turn (!d) (tipRoot d true z) := by
  cases d <;> simp [tipRoot,halfRoot_neg hi hr,Conformal.turn]

end EveryGenus37.Slit

