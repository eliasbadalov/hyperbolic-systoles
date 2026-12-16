import Density.FieldSupply

open NumberField Module
open scoped NumberField
namespace Density

/-- All arithmetic data are chosen once before the lower degree m. -/
def SplitStages : Prop :=
  ∃ (a : ℕ) (s : Primes.Lists a) (k : Type) (_ : Field k) (_ : NumberField k)
    (T : Finset ℕ), SuitableBase a s k T ∧
    ∀ m : ℕ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra k E),
      IsTotallyReal E ∧ IsGalois k E ∧
      m < finrank ℚ E ∧ Even (finrank ℚ E) ∧
      differentIdeal (𝓞 k) (𝓞 E) = ⊤ ∧
      (discr E).natAbs ≤ 2^(C*finrank ℚ E) ∧
      (∀ p ∈ s.all, MarkedSplit k E p) ∧
      ∃ H : ℕ → Subgroup (E ≃ₐ[k] E), H 0 = ⊥ ∧
        (∀ j ≤ r, Nat.card (H j) = 2^j) ∧
        (∀ j < r, H j ≤ H (j+1)) ∧
        (∀ j ≤ r, finrank (IntermediateField.fixedField (H j)) E = 2^j)

set_option exponentiation.threshold 500000 in
theorem split_stages_of_real_tower (tower : RealTowerInput) : SplitStages := by
  obtain ⟨a,s,k,kf,kn,T,hbase⟩ := field_supply
  refine ⟨a,s,k,kf,kn,T,hbase,?_⟩
  obtain ⟨hreal,hk,hδ,hdis,hp,hq,hcount⟩ := hbase
  intro m
  obtain ⟨E,ef,en,ea,ht,hg,⟨e,he,hd⟩,hu,hs⟩ :=
    tower k hk s.all T hdis hp hq hcount (max m r)
  have hdeg : finrank ℚ E = 2*finrank k E := by
    rw [← finrank_mul_finrank ℚ k E, hk]
  have hbig : m < finrank ℚ E := by
    have h : e < 2^e := Nat.lt_two_pow_self
    rw [hdeg, hd]
    omega
  have hdvd : 2^r ∣ Nat.card (E ≃ₐ[k] E) := by
    rw [IsGalois.card_aut_eq_finrank, hd]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨H,h0,hcard,hle⟩ := binary_chain r hdvd
  refine ⟨E,ef,en,ea,ht,hg,hbig,⟨finrank k E, by omega⟩,hu,?_,hs,H,h0,hcard,hle,?_⟩
  · rw [discr_unramified k E hu, hdeg, ← mul_assoc, pow_mul]
    exact Nat.pow_le_pow_left hδ _
  · intro j hj
    exact (IntermediateField.finrank_fixedField_eq_card (H j)).trans (hcard j hj)

end Density
