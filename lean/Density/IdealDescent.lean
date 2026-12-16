import Density.Support

open NumberField UniqueFactorizationMonoid
open scoped NumberField Pointwise nonZeroDivisors
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

theorem squarefree_under {D : Ideal (𝓞 L)} (hD : Squarefree D) :
    Squarefree (D.under (𝓞 k)) := by
  apply IsRadical.squarefree (Ideal.under_ne_bot _ hD.ne_zero)
  intro n I hI
  rw [Ideal.dvd_iff_le,Ideal.under,← Ideal.map_le_iff_le_comap] at hI ⊢
  rw [Ideal.map_pow] at hI
  exact Ideal.dvd_iff_le.mp (hD.isRadical n _ (Ideal.dvd_iff_le.mpr hI))

theorem over_support [IsGalois k L] {D : Ideal (𝓞 L)}
    (hs : ∀ g : L ≃ₐ[k] L, g • D = D) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    (hle : D.under (𝓞 k) ≤ Q.under (𝓞 k)) : D ≤ Q := by
  let P := Q.under (𝓞 k)
  obtain ⟨Q',hQ',hp,h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P D hle
  have hl : Q'.LiesOver P := ⟨h.symm⟩
  obtain ⟨g,hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup P Q' Q (L ≃ₐ[k] L)
  rw [← hg,← hs g,Ideal.pointwise_smul_def,Ideal.pointwise_smul_def]
  exact Ideal.map_mono hQ'

theorem ideal_descent [IsGalois k L] (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    {D : Ideal (𝓞 L)} (hd : Squarefree D) (hs : ∀ g : L ≃ₐ[k] L, g • D = D) :
    (D.under (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 L)) = D := by
  let I := D.under (𝓞 k)
  have hi : I ≠ ⊥ := Ideal.under_ne_bot _ hd.ne_zero
  have hn : I.map (algebraMap (𝓞 k) (𝓞 L)) ≠ ⊥ :=
    mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp hi
  refine le_antisymm Ideal.map_comap_le (Ideal.dvd_iff_le.mp ?_)
  apply (dvd_iff_emultiplicity_le hn).mpr
  intro Q hQ
  let P := Q.under (𝓞 k)
  have hq := Ideal.isPrime_of_prime hQ
  have hp : P ≠ ⊥ := Ideal.under_ne_bot _ hQ.ne_zero
  have hpr := Ideal.prime_of_isPrime hp inferInstance
  have he : P.ramificationIdx' Q = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx P Q hp,Ideal.ramificationIdx_eq_one_iff,
      ← not_dvd_differentIdeal_iff,hu,Ideal.dvd_iff_le]
    exact fun h => hq.ne_top (top_unique h)
  rw [Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hi
    hpr.irreducible hQ.irreducible hQ.ne_zero,he,Nat.cast_one,one_mul]
  by_cases h : P ∣ I
  · have hle := over_support hs Q (Ideal.dvd_iff_le.mp h)
    have hh := (squarefree_iff_emultiplicity_le_one I).mp (squarefree_under hd) P
    apply (hh.resolve_right hpr.not_isUnit).trans
    simpa using (pow_dvd_iff_le_emultiplicity.mp
      (show Q^1 ∣ D by rw [pow_one]; exact Ideal.dvd_iff_le.mpr hle))
  rw [emultiplicity_eq_zero.mpr h]
  exact bot_le

theorem base_support [IsGalois k L] (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    {a : 𝓞 L} (hn : a ≠ 0) (hs : Stable k (a:L)) :
    ∃ (I : (Ideal (𝓞 k))⁰) (J : Ideal (𝓞 L)),
      Ideal.span {a} = J^2 * I.val.map (algebraMap (𝓞 k) (𝓞 L)) := by
  obtain ⟨J,D,hJ,hD⟩ := exists_sq_mul_squarefree (Ideal.span {a})
  have he := ideal_descent hu hD (invariant_support hn hs hD hJ)
  refine ⟨⟨D.under (𝓞 k),mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.under_ne_bot _ hD.ne_zero)⟩,J,?_⟩
  rw [← hJ,he]

end Density.Tower
