import Density.Pisot
import Density.Level

open NumberField Module Finset
open scoped NumberField Classical
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

omit [NumberField E] in
theorem norm_eq_eval (φ : E →+* ℂ) (x : 𝓞 E) : ‖φ x‖ = |evalInt φ x| := by
  rw [← (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply,
    Complex.norm_real, Real.norm_eq_abs]
  rfl

theorem signed_small (σ : E →+* ℂ) (h : ∃ τ : E →+* ℂ, τ ≠ σ) :
    ∃ x : 𝓞 E, 1 < evalInt σ x ∧ evalInt σ x < Real.sqrt (discr E).natAbs + 1 ∧
      ∀ τ : E →+* ℂ, τ ≠ σ → |evalInt τ x| < 1 := by
  obtain ⟨x,hx,hs,ho⟩ := small_others σ
  have hbig : 1 < ‖σ x‖ := by
    by_contra! hh
    have hne : (x:E) ≠ 0 := fun he => hx (RingOfIntegers.ext he)
    have hl (τ : E →+* ℂ) (_ : τ ∈ univ) : ‖τ x‖ ≤ 1 := by
      by_cases h : τ = σ
      · exact h ▸ hh
      exact (ho τ h).le
    obtain ⟨τ,hτ⟩ := h
    have ht := prod_lt_prod₀ (fun φ _ => norm_pos_iff.mpr ((map_ne_zero φ).mpr hne)) hl ⟨τ,mem_univ _,ho τ hτ⟩
    rw [← absNorm_embedding_product,prod_const_one] at ht
    have hz : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
    exact ht.not_ge (by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hz))
  simp_rw [norm_eq_eval] at hs ho hbig
  rcases le_total 0 (evalInt σ x) with hp|hp
  · rw [abs_of_nonneg hp] at hs hbig
    exact ⟨x,hbig,hs,ho⟩
  rw [abs_of_nonpos hp] at hs hbig
  exact ⟨-x,by rwa [map_neg],by rwa [map_neg],fun τ hτ => by rw [map_neg,abs_neg]; exact ho τ hτ⟩

/-- Explicit coefficients of an order in a quaternion division algebra,
split at the selected real embedding and definite everywhere else. -/
theorem parameter (σ : E →+* ℂ) (hn : 2 ≤ finrank ℚ E) :
    ∃ b : 𝓞 E, Signature σ (-1) b ∧
      ((Ideal.span {b}).absNorm:ℝ) ≤ 2^(finrank ℚ E) * Real.sqrt (discr E).natAbs := by
  have h : ∃ τ : E →+* ℂ, τ ≠ σ := by
    have : Nontrivial (E →+* ℂ) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [Embeddings.card]; exact hn)
    exact exists_ne σ
  obtain ⟨x,hx,hu,ho⟩ := signed_small σ h
  let b := x-1
  have hs : 0 < evalInt σ b := by unfold b; rw [map_sub,map_one]; linarith
  have ht (τ : E →+* ℂ) (ht : τ ≠ σ) : -2 < evalInt τ b ∧ evalInt τ b < 0 := by
    unfold b
    rw [map_sub,map_one]
    obtain ⟨_,_⟩ := abs_lt.mp (ho τ ht)
    constructor <;> linarith
  refine ⟨b,⟨h,hs,fun τ hτ => ⟨by simp,(ht τ hτ).2⟩⟩,?_⟩
  rw [absNorm_embedding_product, ← prod_erase_mul _ _ (mem_univ σ)]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · have hl (τ : E →+* ℂ) (hτ : τ ∈ univ.erase σ) : ‖τ b‖ ≤ 2 := by
      rw [norm_eq_eval, abs_of_neg (ht τ (mem_erase.mp hτ).1).2]
      linarith [(ht τ (mem_erase.mp hτ).1).1]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) hl).trans ?_
    rw [prod_const]
    apply pow_le_pow_right₀ (by norm_num)
    rw [← Embeddings.card E ℂ, ← card_univ]
    exact card_le_card (erase_subset _ _)
  · rw [norm_eq_eval,abs_of_pos hs]
    unfold b
    rw [map_sub,map_one]
    linarith

end Density.Quat
