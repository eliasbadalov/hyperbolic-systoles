import Density.Tower
import Mathlib.NumberTheory.RamificationInertia.Galois

open NumberField Module Finset
open scoped Classical NumberField Pointwise
noncomputable section
namespace Density

variable (k E : Type) [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]

/-- The coordinate indexed by g tests whether g(w) lies in Q. -/
structure SplitOrbit (p : ℕ) where
  Q : Ideal (𝓞 E)
  maximal : ∀ g : E ≃ₐ[k] E, (g⁻¹ • Q).IsMaximal
  mem : (p : 𝓞 E) ∈ Q
  norm : Q.absNorm = p^2
  separate : Function.Injective fun g : E ≃ₐ[k] E => g⁻¹ • Q
  factor : ∏ g : E ≃ₐ[k] E, g⁻¹ • Q = primeIdealOf E p

variable {k E}

theorem split_orbit [IsGalois k E] {p : ℕ} (hp : p.Prime)
    (hk : finrank ℚ k = 2) (hi : (primeIdealOf k p).IsPrime)
    (hs : MarkedSplit k E p) : Nonempty (SplitOrbit k E p) := by
  let P := primeIdealOf k p
  have h0 : P ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hM : P.IsMaximal := hi.isMaximal h0
  have hc : Fintype.card (P.primesOver (𝓞 E)) = Nat.card (E ≃ₐ[k] E) := by
    rw [← Ideal.sum_ramification_inertia_eq_card P (𝓞 E) (G := E ≃ₐ[k] E)]
    change Fintype.card _ = ∑ Q : P.primesOver (𝓞 E), _
    have he (Q : P.primesOver (𝓞 E)) :
        Q.val.ramificationIdx (𝓞 k) * Q.val.inertiaDeg (𝓞 k) = 1 := by
      obtain ⟨he,hf⟩ := hs Q.val (Ideal.primesOver.isMaximal Q) Q.prop.2
      rw [he,hf,one_mul]
    simp only [he, sum_const, card_univ, smul_eq_mul, mul_one]
  have hn (Q : P.primesOver (𝓞 E)) : Q.val.absNorm = p^2 := by
    rw [← Ideal.absNorm_pow_inertiaDeg P Q.val,
      (hs Q.val (Ideal.primesOver.isMaximal Q) Q.prop.2).2, pow_one]
    unfold P primeIdealOf
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hk]
  have hm (Q : P.primesOver (𝓞 E)) : (p : 𝓞 E) ∈ Q.val := by
    rw [← map_natCast (algebraMap (𝓞 k) (𝓞 E)), ← Ideal.mem_of_liesOver Q.val P]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨Q⟩ : Nonempty (P.primesOver (𝓞 E)) := Fintype.card_pos_iff.mp (by rw [hc]; exact Nat.card_pos)
  let label (g : E ≃ₐ[k] E) : P.primesOver (𝓞 E) := Ideal.primesOver.mk P (g⁻¹ • Q.val)
  have hb : Function.Bijective label := by
    rw [Fintype.bijective_iff_surjective_and_card, hc, Nat.card_eq_fintype_card]
    refine ⟨?_,rfl⟩
    intro R
    obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P Q.val R.val (E ≃ₐ[k] E)
    exact ⟨g⁻¹, Subtype.ext (show (g⁻¹)⁻¹ • Q.val = R.val by rwa [inv_inv])⟩
  have hinj : Function.Injective fun g => (label g).val :=
    fun _ _ h => hb.injective (Subtype.ext h)
  refine ⟨⟨Q.val,fun g => Ideal.primesOver.isMaximal (label g),hm Q,hn Q,hinj,?_⟩⟩
  change ∏ g, (label g).val = primeIdealOf E p
  have hle : primeIdealOf E p ≤ ∏ g, (label g).val := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · exact le_iInf₂ fun g _ => (Ideal.span_singleton_le_iff_mem _).mpr (hm (label g))
    intro g _ h _ hne
    have hg : (label g).val.IsMaximal := Ideal.primesOver.isMaximal _
    have hh : (label h).val.IsMaximal := Ideal.primesOver.isMaximal _
    exact Ideal.isCoprime_of_isMaximal (I := (label g).val) (J := (label h).val) (hinj.ne hne)
  have hprod : Ideal.absNorm (∏ g, (label g).val) = p^finrank ℚ E := by
    rw [map_prod]
    simp only [hn, prod_const, card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, ← pow_mul]
    rw [← finrank_mul_finrank ℚ k E, hk]
  have hnorm : (primeIdealOf E p).absNorm = p^finrank ℚ E := by
    rw [primeIdealOf, Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  obtain ⟨J,he⟩ := Ideal.dvd_iff_le.mpr hle
  rw [he, map_mul, hprod] at hnorm
  have hJ : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
    (hnorm.trans (mul_one _).symm)
  rw [he, Ideal.absNorm_eq_one_iff.mp hJ, ← Ideal.one_eq_top, mul_one]

end Density
