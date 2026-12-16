import Density.FifthMean
import Density.WeightedZeta
import Density.QOrbitBound

open NumberField Module Finset
open scoped NumberField Classical
noncomputable section
namespace Density.Average
open Ideals

variable {E : Type} [Field E] [NumberField E] {A B I : Ideal (𝓞 E)}

def limit (n : ℕ) : ℝ := 2*26^n

theorem limit_pos (n : ℕ) : 0 < limit n := by unfold limit; positivity

theorem expand_damp (hb : B ≠ ⊥) (hi : I ≠ ⊥) :
    damp B I * root I.absNorm =
      1/(I.absNorm:ℝ) + ((I ⊔ B).absNorm:ℝ)/I.absNorm / tau B := by
  have hp : (0:ℝ) < I.absNorm := by exact_mod_cast pos hi
  have hr := root_pos hp
  have ht := tau_pos hb
  unfold damp term
  field_simp

theorem cost_mean (ha : A ≠ ⊥) (b : 𝓞 E) (hb : Ideal.span {2*b} ≠ ⊥) :
    Quat.cost b A ≤ tau (Ideal.span {2*b}) * limit (finrank ℚ E)^4 *
      ∑ I ∈ divisors A, damp (Ideal.span {2*b}) I * (root I.absNorm)^5 := by
  let B := Ideal.span {2*b}
  have hi (I : Ideal (𝓞 E)) (h : I ∈ divisors A) := ne_bot ha ((mem_divisors ha).mp h)
  have ht : 0 < tau B := tau_pos hb
  let y := ∑ I ∈ divisors A, damp B I * root I.absNorm
  have he : y = Quat.reciprocalSum A + Fourier.factorSum b A / tau B := by
    unfold y Quat.reciprocalSum Fourier.factorSum
    rw [sum_div,← sum_add_distrib]
    exact sum_congr rfl fun I h => expand_damp hb (hi I h)
  have hs := Quat.reciprocalSum_nonneg A
  have hw := Fourier.factorSum_nonneg b A
  have h1 : Quat.reciprocalSum A ≤ y := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  have h2 : Fourier.factorSum b A ≤ y * tau B :=
    (div_le_iff₀ ht).mp (by rw [he]; exact le_add_of_nonneg_left hs)
  have hm : y^5 ≤ limit (finrank ℚ E)^4 *
      ∑ I ∈ divisors A, damp B I * (root I.absNorm)^5 :=
    fifth_mean _ (damp B) (fun I => root I.absNorm) (fun _ _ => damp_nonneg _ _)
      (fun _ _ => root_nonneg (by positivity)) (limit_pos _) (damp_sum hb _ hi)
  refine (mul_le_mul (pow_le_pow_left₀ hs h1 4) h2 hw (by positivity)).trans ?_
  rw [show y^4 * (y*tau B) = tau B * y^5 by ring, mul_assoc (tau _)]
  exact mul_le_mul_of_nonneg_left hm ht.le

end Density.Average
