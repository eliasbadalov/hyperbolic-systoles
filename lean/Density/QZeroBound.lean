import Density.QDivisors

open NumberField Finset Module
open scoped NumberField Classical
noncomputable section
namespace Density.Fourier
open Ideals Quat

variable {E : Type} [Field E] [NumberField E] {A I : Ideal (𝓞 E)}

def weight (b : 𝓞 E) (I : Ideal (𝓞 E)) : ℝ :=
  ((I ⊔ Ideal.span {2*b}).absNorm : ℝ) / I.absNorm

def factorSum (b : 𝓞 E) (A : Ideal (𝓞 E)) : ℝ := ∑ I ∈ divisors A, weight b I

theorem factorSum_nonneg (b : 𝓞 E) (A : Ideal (𝓞 E)) : 0 ≤ factorSum b A :=
  sum_nonneg fun _ _ => by unfold weight; positivity

theorem one_conductor [Fintype (𝓞 E ⧸ A)] (b : 𝓞 E) (hi : I ≠ ⊥) :
    ∑ ψ : AddChar (𝓞 E ⧸ A) ℂ with conductor ψ = I,
      (count ψ 1:ℝ) * count ψ (-Ideal.Quotient.mk A b) ≤
    (A.absNorm:ℝ)^2 * 2^(finrank ℚ E) * weight b I := by
  let : Finite (𝓞 E ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (pos hi).ne'
  have hc := conductor_card (I := I) A
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
  change _ ≤ I.absNorm at hc
  refine (sum_le_sum (fun ψ h => count_bound ψ b (mem_filter.mp h).2 hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) (by positivity)).trans_eq
  have hp := pos hi
  unfold weight
  field_simp

theorem zero_bound (ha : A ≠ ⊥) (b : 𝓞 E) :
    (Nat.card (Zeros (Ideal.Quotient.mk A (-1)) (Ideal.Quotient.mk A b)) : ℝ) ≤
    (A.absNorm:ℝ)^3 * 2^(finrank ℚ E) * factorSum b A := by
  let : Finite (𝓞 E ⧸ A) := (Ideal.absNorm_ne_zero_iff A).mp (pos ha).ne'
  let := Fintype.ofFinite (𝓞 E ⧸ A)
  have hn : Fintype.card (𝓞 E ⧸ A) = A.absNorm := by rw [← Nat.card_eq_fintype_card]; rfl
  have he := zero_count (a := Ideal.Quotient.mk A (-1)) (by simp) (Ideal.Quotient.mk A b)
  rw [hn] at he
  have hl := Nat.cast_le (α := ℝ) |>.mpr he
  push_cast at hl
  have hc (ψ : AddChar (𝓞 E ⧸ A) ℂ) (_ : ψ ∈ univ) :
      conductor ψ ∈ divisors A := (mem_divisors ha).mpr (le_conductor ψ)
  rw [← sum_fiberwise_of_maps_to hc] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun I h =>
    one_conductor (A := A) b (ne_bot ha ((mem_divisors ha).mp h))) (by positivity)).trans_eq ?_)
  rw [← mul_sum, factorSum]
  ring

end Density.Fourier
