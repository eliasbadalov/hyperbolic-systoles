import Density.QFactor

open NumberField Finset
open scoped NumberField Classical
noncomputable section
namespace Density
namespace Ideals

variable {E : Type} [Field E] [NumberField E] {A I : Ideal (𝓞 E)}

theorem pos (h : A ≠ ⊥) : 0 < A.absNorm :=
  Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h)

theorem le_norm (h : A ≠ ⊥) (hi : A ≤ I) : I.absNorm ≤ A.absNorm :=
  Nat.le_of_dvd (pos h) (Ideal.absNorm_dvd_absNorm_of_le hi)

def divisors (A : Ideal (𝓞 E)) : Finset (Ideal (𝓞 E)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 E) A.absNorm).toFinset.filter (A ≤ ·)

theorem mem_divisors (h : A ≠ ⊥) : I ∈ divisors A ↔ A ≤ I := by
  simp only [divisors,mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  exact and_iff_right_of_imp (le_norm h)

omit [NumberField E] in
theorem ne_bot (h : A ≠ ⊥) (hi : A ≤ I) : I ≠ ⊥ :=
  fun he => h (bot_unique (hi.trans_eq he))

end Ideals
namespace Fourier
open Ideals

variable {E : Type} [Field E] [NumberField E] {A I : Ideal (𝓞 E)}

theorem quotient_count (ψ : AddChar (𝓞 E ⧸ A) ℂ) (c : 𝓞 E)
    (he : conductor ψ = I) (hi : I ≠ ⊥) :
    (count ψ (Ideal.Quotient.mk A c):ℝ) =
      A.absNorm * ((I ⊔ Ideal.span {2*c}).absNorm:ℝ) / I.absNorm := by
  have h := count_formula ψ c
  rw [he] at h
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (pos hi).ne')).mpr
  exact_mod_cast (show count ψ (Ideal.Quotient.mk A c) * I.absNorm =
    A.absNorm * (I ⊔ Ideal.span {2*c}).absNorm from h)

theorem count_bound (ψ : AddChar (𝓞 E ⧸ A) ℂ) (b : 𝓞 E)
    (he : conductor ψ = I) (hi : I ≠ ⊥) :
    (count ψ 1:ℝ) * count ψ (-Ideal.Quotient.mk A b) ≤
      (A.absNorm:ℝ)^2 * 2^(Module.finrank ℚ E) *
        (I ⊔ Ideal.span {2*b}).absNorm / (I.absNorm:ℝ)^2 := by
  have ht : (I ⊔ Ideal.span {(2:𝓞 E)}).absNorm ≤ 2^(Module.finrank ℚ E) := by
    have h := le_norm (A := Ideal.span {((2:ℕ):𝓞 E)}) (I := I ⊔ Ideal.span {((2:ℕ):𝓞 E)})
      (by rw [ne_eq,Ideal.span_singleton_eq_bot]; norm_num) le_sup_right
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Nat.cast_ofNat] at h
    exact h
  have hx := quotient_count ψ 1 he hi
  have hy := quotient_count ψ (-b) he hi
  rw [map_one,mul_one] at hx
  rw [map_neg,mul_neg,Ideal.span_singleton_neg] at hy
  rw [hx,hy]
  calc
    _ ≤ (A.absNorm * (2:ℝ)^(Module.finrank ℚ E) / I.absNorm) *
        (A.absNorm * ((I ⊔ Ideal.span {2*b}).absNorm:ℝ) / I.absNorm) := by
      gcongr
      exact_mod_cast ht
    _ = _ := by ring

end Fourier
end Density
