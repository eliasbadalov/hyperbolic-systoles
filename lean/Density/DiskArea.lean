import Density.OrbitDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open UpperHalfPlane MeasureTheory
open scoped UpperHalfPlane ENNReal NNReal
namespace Density

theorem rectangle_area {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (S : Set ℍ) (h : ∀ z ∈ S, |z.re| ≤ a ∧ b ≤ z.im ∧ z.im ≤ c) :
    volume S ≤ ENNReal.ofReal ((1/b)^2 * (2*a*c)) := by
  have hvol : volume (UpperHalfPlane.coe '' S) ≤ ENNReal.ofReal (2*a*c) := by
    let B := Set.Icc (-a) a ×ˢ Set.Icc 0 c
    have he : UpperHalfPlane.coe '' S ⊆ Complex.measurableEquivRealProd ⁻¹' B := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨hx,_,hy⟩ := h z hz
      exact ⟨abs_le.mp hx,z.im_pos.le,hy⟩
    refine (measure_mono he).trans_eq ?_
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet),
      Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,sub_zero,
      ← ENNReal.ofReal_mul (by linarith),sub_neg_eq_add,two_mul]
  rw [UpperHalfPlane.volume_eq_lintegral,ENNReal.ofReal_mul (by positivity)]
  refine le_trans (setLIntegral_mono (g := fun _ => ENNReal.ofReal ((1/b)^2))
    measurable_const ?_) ?_
  · rintro _ ⟨z,hz,rfl⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    simp only [NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,coe_nnnorm,
      UpperHalfPlane.coe_im,Real.norm_eq_abs,abs_of_pos z.im_pos]
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hb (h z hz).2.1) _
  rw [setLIntegral_const]
  exact mul_le_mul_right hvol _

theorem disk_area {T : ℝ} (hT : 0 < T) : volume (disk T) ≤ ENNReal.ofReal (32*T) := by
  let B (j : ℕ) := {z : ℍ | |z.re| ≤ 2^(j+1) ∧ 4^j / T ≤ z.im ∧ z.im ≤ 4^(j+1) / T}
  have hcover : disk T ⊆ ⋃ j, B j := by
    intro z hz
    change z.re^2 + z.im^2 + 1 ≤ T*z.im at hz
    obtain ⟨j,hj,hk⟩ := exists_nat_pow_near
      (show 1 ≤ T*z.im by nlinarith [sq_nonneg z.re,sq_nonneg z.im]) (by norm_num : (1:ℝ)<4)
    refine Set.mem_iUnion.mpr ⟨j,?_, (div_le_iff₀ hT).mpr (by linarith),
      (le_div_iff₀ hT).mpr (by linarith)⟩
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,← pow_mul,mul_comm (j+1),pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    nlinarith [sq_nonneg z.im]
  have hb (j : ℕ) : volume (B j) ≤ ENNReal.ofReal (16*T) * (2:ℝ≥0∞)⁻¹ ^ j := by
    refine (rectangle_area (a := 2^(j+1)) (b := 4^j/T) (c := 4^(j+1)/T)
      (by positivity) (by positivity) (by positivity) (B j) (fun _ h => h)).trans_eq ?_
    have he : (1/(4^j/T))^2 * (2*2^(j+1)*(4^(j+1)/T)) = 16*T*((2:ℝ)⁻¹)^j := by
      rw [pow_succ (2:ℝ) j,pow_succ (4:ℝ) j,inv_pow,
        show (4:ℝ)^j = ((2:ℝ)^j)^2 by
          rw [← pow_mul,mul_comm j,pow_mul]; norm_num]
      have hj : 0 < (2:ℝ)^j := by positivity
      generalize (2:ℝ)^j = u at hj ⊢
      field_simp
      ring
    rw [he,ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  refine (measure_mono hcover).trans ((measure_iUnion_le B).trans
    ((ENNReal.tsum_le_tsum hb).trans_eq ?_))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Density
