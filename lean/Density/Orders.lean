import Density.IdealDescent
import Density.QuadraticNorms
import Mathlib.RingTheory.Ideal.Norm.RelNorm

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped NumberField Pointwise Classical nonZeroDivisors
noncomputable section
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

theorem ord_int (Q : HeightOneSpectrum (𝓞 L)) (x : Lˣ) (a : 𝓞 L) (ha : (x:L) = a) :
    ord Q x = (multiplicity Q.asIdeal (Ideal.span {a}) : ℤ) := by
  have hn : Ideal.span {a} ≠ 0 := by
    intro hz
    rw [Ideal.span_singleton_eq_bot.mp hz] at ha
    exact x.ne_zero ha
  rw [ord,ha,show (a:L) = algebraMap (𝓞 L) L a from rfl,
    ← FractionalIdeal.coeIdeal_span_singleton,FractionalIdeal.count_coe L Q hn]
  congr 1
  have hp : 1 < Q.asIdeal.absNorm := by
    have h0 := mt Ideal.absNorm_eq_zero_iff.mp Q.ne_bot
    have h1 := mt Ideal.absNorm_eq_one_iff.mp Q.isPrime.ne_top
    omega
  have h := congrArg Ideal.absNorm (Q.maxPowDividing_eq_pow_multiplicity hn)
  rw [HeightOneSpectrum.maxPowDividing,map_pow,map_pow] at h
  exact (Nat.pow_right_injective hp) h

omit [NumberField k] in
theorem fixed_order (Q : HeightOneSpectrum (𝓞 L)) (g : L ≃ₐ[k] L)
    (hg : g • Q.asIdeal = Q.asIdeal) : Descent.Preserves (ord Q) g := by
  have step (x : Lˣ) (a : 𝓞 L) (ha : (x:L) = a) : ord Q (g • x) = ord Q x := by
    have hga : (↑(g • x) : L) = (act g a:L) := congrArg g ha
    have hn (u : Lˣ) (b : 𝓞 L) (h : (u:L) = b) : Ideal.span {b} ≠ 0 := by
      intro hz
      rw [Ideal.span_singleton_eq_bot.mp hz] at h
      exact u.ne_zero h
    rw [ord_int _ _ _ hga,ord_int _ _ _ ha]
    congr 1
    suffices h : ∀ n, n ≤ multiplicity Q.asIdeal (Ideal.span {act g a}) ↔
        n ≤ multiplicity Q.asIdeal (Ideal.span {a}) from
      le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
    intro n
    rw [← (FiniteMultiplicity.of_prime_left Q.irreducible.prime (hn _ _ hga)).pow_dvd_iff_le_multiplicity,
      ← (FiniteMultiplicity.of_prime_left Q.irreducible.prime (hn _ _ ha)).pow_dvd_iff_le_multiplicity,
      Ideal.dvd_iff_le,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,Ideal.span_singleton_le_iff_mem]
    simpa only [smul_pow',hg] using act_mem (Q.asIdeal ^ n) g a
  intro x
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 L) (x:L)
  have hn : (b:L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  let y := Units.mk0 (b:L) hn
  have hxy : (↑(x*y) : L) = a := ((div_eq_iff hn).mp he).symm
  have h := step (x*y) a hxy
  rw [smul_mul',ord_mul,ord_mul,step y b rfl] at h
  exact add_right_cancel h

theorem unramified_multiplicity (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤)
    (P : Ideal (𝓞 k)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]
    {I : Ideal (𝓞 k)} (hI : I ≠ 0) :
    multiplicity Q (I.map (algebraMap (𝓞 k) (𝓞 L))) = multiplicity P I := by
  have hp := Ideal.IsMaximal.ne_bot_of_isIntegral_int P
  have hq := Ideal.IsMaximal.ne_bot_of_isIntegral_int Q
  have hpr := Ideal.prime_of_isPrime hp inferInstance
  have hqr := Ideal.prime_of_isPrime hq inferInstance
  have he : P.ramificationIdx' Q = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx P Q hp,Ideal.ramificationIdx_eq_one_iff,
      ← not_dvd_differentIdeal_iff,hu,Ideal.dvd_iff_le]
    exact fun h => Ideal.IsPrime.ne_top inferInstance (top_unique h)
  have hn : I.map (algebraMap (𝓞 k) (𝓞 L)) ≠ 0 :=
    mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)).mp hI
  have h := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hI
    hpr.irreducible hqr.irreducible hq
  rw [he,Nat.cast_one,one_mul,(FiniteMultiplicity.of_prime_left hqr hn).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hpr hI).emultiplicity_eq_multiplicity] at h
  exact_mod_cast h

end Density.Tower
