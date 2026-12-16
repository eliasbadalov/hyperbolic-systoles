import EveryGenus37.TraceSlots
import Density.SplitOrbit
import Mathlib.NumberTheory.RamificationInertia.Ramification

open NumberField Module
open scoped NumberField Classical
namespace EveryGenus37

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K] [Algebra F K]
    (P : Ideal (𝓞 F)) (Q : Ideal (𝓞 K)) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P]

theorem contract_power (e : Q.ramificationIdx (𝓞 F) = 1) (m : ℕ) :
    (Q ^ m).comap (algebraMap (𝓞 F) (𝓞 K)) = P ^ m := by
  have hp := Ideal.IsMaximal.ne_bot_of_isIntegral_int P
  have hq := Ideal.IsMaximal.ne_bot_of_isIntegral_int Q
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have h := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
    (mt Ideal.span_singleton_eq_bot.mp hx)
    (Ideal.prime_of_isPrime hp inferInstance).irreducible
    (Ideal.prime_of_isPrime hq inferInstance).irreducible hq
  rw [Ideal.ramificationIdx'_eq_ramificationIdx P Q hp,e,Nat.cast_one,one_mul,
    Ideal.map_span,Set.image_singleton] at h
  rw [Ideal.mem_comap,← Ideal.span_singleton_le_iff_mem,← Ideal.span_singleton_le_iff_mem,
    ← Ideal.dvd_iff_le,← Ideal.dvd_iff_le,pow_dvd_iff_le_emultiplicity,
    pow_dvd_iff_le_emultiplicity,h]

theorem power_equiv (e : Q.ramificationIdx (𝓞 F) = 1)
    (f : Q.inertiaDeg (𝓞 F) = 1) (m : ℕ) :
    ∃ φ : (𝓞 K ⧸ Q^m) ≃+* (𝓞 F ⧸ P^m), ∀ x,
      φ (Ideal.Quotient.mk (Q^m) (algebraMap (𝓞 F) (𝓞 K) x)) = Ideal.Quotient.mk (P^m) x := by
  have eq := contract_power P Q e m
  let u := Ideal.quotientMap (Q^m) (algebraMap (𝓞 F) (𝓞 K)) eq.ge
  have hi : Function.Injective u := Ideal.quotientMap_injective' eq.le
  have hc : (P^m).absNorm = (Q^m).absNorm := by
    rw [map_pow,map_pow,← Ideal.absNorm_pow_inertiaDeg P Q,f,pow_one]
  have hn := Ideal.IsMaximal.ne_bot_of_isIntegral_int Q
  have hf : Finite (𝓞 K ⧸ Q^m) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp (pow_ne_zero m hn))
  have := Finite.of_injective u hi
  let := Fintype.ofFinite (𝓞 K ⧸ Q^m)
  let := Fintype.ofFinite (𝓞 F ⧸ P^m)
  have bij : Function.Bijective u := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,?_⟩
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact hc
  let φ := RingEquiv.ofBijective u bij
  exact ⟨φ.symm,fun x => φ.symm_apply_apply (Ideal.Quotient.mk (P^m) x)⟩

theorem slot_maps {ι : Type} [Fintype ι] (q : ι → Ideal (𝓞 K))
    [∀ i, (q i).IsMaximal] [∀ i, (q i).LiesOver P] (m : ℕ)
    (sep : Function.Injective q)
    (ef : ∀ i, (q i).ramificationIdx (𝓞 F) = 1 ∧ (q i).inertiaDeg (𝓞 F) = 1)
    (hcard : Fintype.card ι = finrank (𝓞 F) (𝓞 K)) :
    ∃ σ : ι → 𝓞 K →+* (𝓞 F ⧸ P^m), Trace.SplitSlots P m σ ∧
      (∀ i, RingHom.ker (σ i) = q i ^ m) ∧ (∀ i, Function.Surjective (σ i)) ∧
      Pairwise (fun i j => IsCoprime (RingHom.ker (σ i)) (RingHom.ker (σ j))) := by
  choose φ hφ using fun i => power_equiv P (q i) (ef i).1 (ef i).2 m
  have hc : Pairwise (fun i j => IsCoprime (q i ^ m) (q j ^ m)) :=
    fun _ _ hij => (Ideal.isCoprime_of_isMaximal (sep.ne hij)).pow
  refine ⟨_,Trace.split_of_crt P m (fun i => q i ^ m) hc φ hφ hcard,
    fun i => Trace.split_ker _ (φ i),?_,?_⟩
  · exact fun i => (φ i).surjective.comp Ideal.Quotient.mk_surjective
  · intro i j hij
    rw [Trace.split_ker,Trace.split_ker]
    exact hc hij

end EveryGenus37
