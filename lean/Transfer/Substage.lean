import Density.Stages
import Mathlib.GroupTheory.Nilpotent

open NumberField IntermediateField Module Density
open scoped NumberField
namespace Transfer

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

/-- Complete splitting descends through every intermediate field,
including those selected to realize an exact absolute degree. -/
theorem split_below (M : IntermediateField k L) {p : ℕ}
    (hs : MarkedSplit k L p) : MarkedSplit k M p := by
  intro Q hQ hqp
  obtain ⟨R,hR,hr⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) Q
  obtain ⟨he,hf⟩ := hs R hR (Ideal.LiesOver.trans R Q (primeIdealOf k p))
  rw [Ideal.ramificationIdx_tower (R := 𝓞 k) Q R] at he
  rw [Ideal.inertiaDeg_tower (R := 𝓞 k) Q R] at hf
  exact ⟨Nat.eq_one_of_dvd_one ⟨_,he.symm⟩,Nat.eq_one_of_dvd_one ⟨_,hf.symm⟩⟩

/-- Selecting a normal subgroup preserves the Galois hypothesis in
the signed layout. No bound on the gaps in the input tower is needed. -/
theorem exact_substage [IsGalois k L] [IsTotallyReal L] {a b : ℕ}
    (hab : a ≤ b) (hd : finrank k L = 2^b) :
    ∃ M : IntermediateField k L, IsTotallyReal M ∧ IsGalois k M ∧ finrank k M = 2^a := by
  have hcard := (IsGalois.card_aut_eq_finrank k L).trans hd
  have hp : IsPGroup 2 (L ≃ₐ[k] L) := IsPGroup.of_card hcard
  have := hp.isNilpotent
  have hdvd : 2^a ∣ Nat.card (L ≃ₐ[k] L) := by
    rw [hcard]
    exact pow_dvd_pow 2 hab
  obtain ⟨H,hi,hH⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  refine ⟨fixedField H,IsTotallyReal.of_algebra (fixedField H) L,inferInstance,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (finrank_pos (R := fixedField H) (M := L))
  rw [finrank_mul_finrank,finrank_fixedField_eq_card,mul_comm,← hi,H.card_mul_index,
    IsGalois.card_aut_eq_finrank]

end Transfer
