import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Linarith

open NumberField Finset Module
namespace Density

variable {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra K E] [FiniteDimensional K E]
open scoped Classical

omit [FiniteDimensional K E] in
theorem house_automorphism_le (σ : E ≃ₐ[K] E) (z : E) : house (σ z) ≤ house z := by
  apply (canonicalEmbedding.norm_le_iff _ _).mpr
  intro φ
  exact norm_embedding_le_house z (φ.comp σ.toRingEquiv.toRingHom)

/-- Trace in the top field. The group need not be normal over ℚ. -/
noncomputable def groupTrace (H : Subgroup (E ≃ₐ[K] E)) (z : E) : E :=
  ∑ σ ∈ (H : Set (E ≃ₐ[K] E)).toFinset, σ z

theorem house_groupTrace_le (H : Subgroup (E ≃ₐ[K] E)) (z : E) :
    house (groupTrace H z) ≤ Nat.card H * house z := by
  refine (house_sum_le_sum_house _ (fun σ : E ≃ₐ[K] E => σ z)).trans ?_
  calc
    _ ≤ ∑ _σ ∈ (H : Set (E ≃ₐ[K] E)).toFinset, house z :=
      sum_le_sum (fun σ _ => house_automorphism_le σ z)
    _ = _ := by simp [Nat.card_eq_fintype_card]

theorem house_trace_le [IsGalois K E] (z : E) :
    house (algebraMap K E (Algebra.trace K E z)) ≤ (finrank K E : ℝ) * house z := by
  rw [trace_eq_sum_automorphisms]
  refine (house_sum_le_sum_house _ (fun σ : E ≃ₐ[K] E => σ z)).trans ?_
  calc
    _ ≤ ∑ _σ : E ≃ₐ[K] E, house z :=
      sum_le_sum (fun σ _ => house_automorphism_le σ z)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank]

theorem cleared_trace_zero [IsGalois K E]
    (z : E) (D : ℕ) (hint : IsIntegral ℤ ((D:E)^2 * algebraMap K E (Algebra.trace K E z)))
    (hsmall : (D:ℝ)^2 * ((finrank K E:ℝ) * house z) < 1) :
    (D:E)^2 * algebraMap K E (Algebra.trace K E z) = 0 := by
  by_contra h
  have hw := one_le_house_of_isIntegral hint h
  rw [← Nat.cast_pow, house_nat_mul, Nat.cast_pow] at hw
  exact hsmall.not_ge (hw.trans (mul_le_mul_of_nonneg_left (house_trace_le z) (sq_nonneg _)))

/-- At the largest j with a negative sign (the earliest step i), all
other denominators must already have disappeared. This implication
isolates exactly the integrality and detection obligations. -/
theorem first_negative {r : ℕ} (S : Finset ℕ) (hr : S ⊆ range r)
    (z : E) (D : ℕ → ℕ) (H : ℕ → Subgroup (E ≃ₐ[K] E))
    (card : ∀ j < r, Nat.card (H j) = 2 ^ j)
    (small : ∀ j < r, (D j:ℝ)^2 * ((2:ℝ)^j * house z) < 1)
    (positive : S = ∅ → IsIntegral ℤ z)
    (clear : ∀ j ∈ S, (∀ k ∈ S, k ≤ j) →
      IsIntegral ℤ ((D j:E)^2 * groupTrace (H j) z))
    (detect : ∀ j ∈ S, (D j:E)^2 * groupTrace (H j) z ≠ 0)
    (hz : house z < 1) : z = 0 := by
  by_cases he : S = ∅
  · by_contra h
    exact hz.not_ge (one_le_house_of_isIntegral (positive he) h)
  have hne := nonempty_iff_ne_empty.mpr he
  let j := S.max' hne
  have hj : j ∈ S := max'_mem _ _
  have hjr := mem_range.mp (hr hj)
  have hw := one_le_house_of_isIntegral (clear j hj (fun k hk => le_max' _ _ hk)) (detect j hj)
  rw [← Nat.cast_pow, house_nat_mul, Nat.cast_pow] at hw
  have ht := house_groupTrace_le (H j) z
  rw [card j hjr, Nat.cast_pow, Nat.cast_ofNat] at ht
  exact False.elim ((small j hjr).not_ge
    (hw.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))))

end Density
