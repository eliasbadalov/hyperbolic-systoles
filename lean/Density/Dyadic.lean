import Density.Slack

open NumberField Module
open scoped NumberField Pointwise
namespace Density.Tower

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [IsGalois L M]

open Polynomial in
theorem half_integral (x δ b : 𝓞 M) (he : δ^2 - x^2 = 8*b) :
    ∃ t : 𝓞 M, 2*t = x + δ ∧ t*(x-t) = -(2*b) := by
  let t := ((x:M)+(δ:M))/2
  have he' : (δ:M)^2 - (x:M)^2 = 8*(b:M) := by
    simpa only [map_sub,map_pow,map_mul,map_ofNat] using congrArg (algebraMap (𝓞 M) M) he
  have ht : IsIntegral (𝓞 M) t := by
    refine ⟨X^2 - (Polynomial.C x * X + Polynomial.C (2*b)), monic_X_pow_sub ?_,?_⟩
    · exact lt_of_le_of_lt (degree_add_le_of_degree_le (degree_C_mul_X_le _)
        (degree_C_le.trans (by norm_num))) (by norm_num)
    · simp [t,map_ofNat]
      linear_combination he' / 4
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht
  refine ⟨u,?_,?_⟩
  · apply RingOfIntegers.ext
    change (2:M)*(algebraMap (𝓞 M) M u) = (x:M)+(δ:M)
    rw [hu]
    unfold t
    ring
  · apply RingOfIntegers.ext
    change algebraMap (𝓞 M) M u * ((x:M) - algebraMap (𝓞 M) M u) = -(2*(b:M))
    rw [hu]
    unfold t
    linear_combination -he' / 4

theorem dyadic_sign (τ : (𝓞 M) →+* (𝓞 M)) (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (x δ : 𝓞 M) (hδ : τ δ = -δ) (hx : τ x = x)
    (hQ : ∀ z ∈ Q, τ z ∈ Q) (h : (8:𝓞 M) ∣ δ^2 - x^2)
    (h₂ : (2:𝓞 M) ∈ Q) (hn : δ ∉ Q) : False := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨t,ht,hm⟩ := half_integral x δ b hb
  have ht' : τ t = x-t := by
    have hu := congrArg τ ht
    rw [map_mul,map_ofNat,map_add,hx,hδ] at hu
    apply mul_left_cancel₀ (two_ne_zero : (2:𝓞 M) ≠ 0)
    linear_combination hu + ht
  have hp : t * (x-t) ∈ Q := by rw [hm]; exact Q.neg_mem (Q.mul_mem_right _ h₂)
  have hmem : x ∈ Q := by
    rcases Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› hp with h1|h2
    · have h2 := hQ _ h1
      rw [ht'] at h2
      simpa using Q.add_mem h2 h1
    · have h1 := hQ _ h2
      rw [map_sub,hx,ht',sub_sub_cancel] at h1
      simpa using Q.add_mem h2 h1
  apply hn
  have hh := Q.sub_mem (Q.mul_mem_right t h₂) hmem
  rwa [ht,add_sub_cancel_left] at hh

end Density.Tower
