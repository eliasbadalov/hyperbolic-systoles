import Density.RootWeight

open Finset
noncomputable section
namespace Density.Average

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    5*y^4*x ≤ x^5+4*y^5 := by
  rw [← sub_nonneg,show x^5+4*y^5-5*y^4*x =
    (x-y)^2*(x^3+2*x^2*y+3*x*y^2+4*y^3) by ring]
  positivity

theorem fifth_mean {ι : Type} (s : Finset ι) (w x : ι → ℝ) {M : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hp : 0 < M) (hm : ∑ i ∈ s, w i ≤ M) :
    (∑ i ∈ s, w i * x i)^5 ≤ M^4 * ∑ i ∈ s, w i * (x i)^5 := by
  let y := ∑ i ∈ s, w i * x i
  have hy : 0 ≤ y := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi)
  have h (i : ι) (hi : i ∈ s) :
      5*y^4*M * (w i*x i) ≤ M^5 * (w i*(x i)^5) + 4*y^5*w i := by
    have ht := mul_le_mul_of_nonneg_left (tangent (mul_nonneg hp.le (hx i hi)) hy) (hw i hi)
    linarith only [ht]
  have he := sum_le_sum h
  rw [← mul_sum, sum_add_distrib,← mul_sum,← mul_sum] at he
  have hv := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*y^5 by positivity)
  apply (mul_le_mul_iff_right₀ hp).mp
  change M * y^5 ≤ _
  change 5*y^4*M * y ≤ _ at he
  linarith only [he,hv]

end Density.Average
