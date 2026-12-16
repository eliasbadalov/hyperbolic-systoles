import Density.OutsideLift

open NumberField Module IntermediateField UniqueFactorizationMonoid IsDedekindDomain
open scoped NumberField Pointwise
namespace Density.Tower

variable {k L M : Type} [Field k] [NumberField k] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra k M] [IsGalois k M] [Algebra k L] [IsGalois k L]

theorem ideal_norm_of_even (hm : finrank k M = 2) {I : Ideal (𝓞 k)} (hn : I ≠ 0)
    (he : ∀ (P : Ideal (𝓞 k)) [P.IsMaximal] (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver P],
      Q.inertiaDeg (𝓞 k) = 2 → Even (multiplicity P I)) :
    ∃ J : Ideal (𝓞 M), Ideal.relNorm (𝓞 k) J = I := by
  classical
  let _ : Algebra (FractionRing (𝓞 k)) (FractionRing (𝓞 M)) := FractionRing.liftAlgebra _ _
  have step (P : Ideal (𝓞 k)) (hp : P ∈ (normalizedFactors I).toFinset) :
      ∃ B : Ideal (𝓞 M), Ideal.relNorm (𝓞 k) B = P ^ (normalizedFactors I).count P := by
    have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
    have hP : P.IsMaximal := (Ideal.isPrime_of_prime hpr).isMaximal hpr.ne_zero
    obtain ⟨Q,hQ,hqp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) P
    have hu := Ideal.relNorm_eq_pow_of_isMaximal Q P
    let v : HeightOneSpectrum (𝓞 k) := ⟨P,hP.isPrime,hpr.ne_zero⟩
    have hv : (normalizedFactors I).count P = multiplicity P I :=
      v.count_normalizedFactors_eq_multiplicity hn
    rw [hv]
    rcases inertia_small hm P Q with hf|hf
    · exact ⟨Q ^ multiplicity P I,by rw [map_pow,hu,hf,pow_one]⟩
    obtain ⟨m,hm'⟩ := he P Q hf
    exact ⟨Q^m,by rw [map_pow,hu,hf,← pow_mul,two_mul,← hm']⟩
  choose! B hB using step
  refine ⟨∏ P ∈ (normalizedFactors I).toFinset, B P,?_⟩
  rw [map_prod,Finset.prod_congr rfl hB]
  refine (Finset.prod_multiset_map_count (normalizedFactors I) id).symm.trans ?_
  rw [Multiset.map_id,Ideal.prod_normalizedFactors_eq_self hn]

def InertEven (H : Subgroup (L ≃ₐ[k] L)) (x : Lˣ) : Prop :=
  ∀ Q : HeightOneSpectrum (𝓞 L), ∀ g ∉ H,
    Descent.Preserves (ord Q) g → Even (ord Q x)

set_option maxHeartbeats 800000 in
theorem even_ideal (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    {H : Subgroup (L ≃ₐ[k] L)} (hi : H.index = 2) {x : Lˣ} (he : InertEven H x)
    (y : Lˣ) (a : 𝓞 k) (ha : (↑(x*y^2) : L) = algebraMap k L (a:k)) :
    ∃ J : Ideal (𝓞 (fixedField H)), Ideal.relNorm (𝓞 k) J = Ideal.span {a} := by
  have hN : H.Normal := Subgroup.normal_of_index_eq_two hi
  have hn : Ideal.span {a} ≠ 0 := by
    intro hz
    exact (x*y^2).ne_zero (ha.trans (by rw [Ideal.span_singleton_eq_bot.mp hz]; simp))
  apply ideal_norm_of_even (fixed_degree hi) hn
  intro P hP Q hQ hQP hf
  obtain ⟨R,hR,hr⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) Q
  have hrp : R.LiesOver P := Ideal.LiesOver.trans R Q P
  obtain ⟨g,hg,hg'⟩ := outside_lift H P Q R hf
  let v : HeightOneSpectrum (𝓞 L) := ⟨R,hR.isPrime,Ideal.IsMaximal.ne_bot_of_isIntegral_int R⟩
  have ho : Even (ord v (x*y^2)) := by
    rw [pow_two,ord_mul,ord_mul]
    exact (he v g hg (fixed_order v g hg')).add ⟨_,rfl⟩
  have ha' : (↑(x*y^2) : L) = (algebraMap (𝓞 k) (𝓞 L) a : L) := ha
  have ht := unramified_multiplicity hu P R hn
  rw [Ideal.map_span,Set.image_singleton] at ht
  rw [ord_int _ _ _ ha'] at ho
  change Even ((multiplicity R (Ideal.span {algebraMap (𝓞 k) (𝓞 L) a})):ℤ) at ho
  rwa [ht,Int.even_coe_nat] at ho

end Density.Tower
