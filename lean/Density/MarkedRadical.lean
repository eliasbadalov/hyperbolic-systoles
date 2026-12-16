import Density.UnramifiedRoot
import Density.Lift

open NumberField Module
open scoped NumberField Pointwise
namespace Density.Tower

theorem square_in_quadratic_residue {F : Type} [Field F] [Fintype F] {p : ℕ}
    [CharP F p] (hp : p.Prime) (ho : 2 < p) (hcard : Fintype.card F = p^2)
    (a : ℕ) (ha : ¬p ∣ a) : IsSquare (a:F) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : (a:F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p a).mp ha
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; exact ho.ne'
  rw [FiniteField.isSquare_iff hF hne, hcard]
  have hh : (a:F)^p = a := map_natCast (frobenius F p) a
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two ho.ne'
  rw [hk] at hh ⊢
  rw [pow_succ] at hh
  have he := mul_right_cancel₀ hne (hh.trans (one_mul _).symm)
  have hex : (2*k+1)^2 / 2 = (2*k)*(k+1) := by
    rw [show (2*k+1)^2 = (2*k)*(k+1)*2+1 by ring]
    omega
  rw [hex,pow_mul,he,one_pow]

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra L M] [IsGalois L M]

theorem residue_representative (P : Ideal (𝓞 L)) [P.IsMaximal]
    {p : ℕ} (hp : p.Prime) (ho : 2 < p) (hm : (p:𝓞 L) ∈ P) (hn : P.absNorm = p^2)
    (a : ℕ) (ha : ¬p ∣ a) : ∃ x : 𝓞 L, x^2 - a ∈ P := by
  let F := 𝓞 L ⧸ P
  let : Field F := Ideal.Quotient.field P
  let : Finite F := (Ideal.absNorm_ne_zero_iff P).mp (hn ▸ pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite F
  let : CharP F p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast (Ideal.Quotient.mk P),Ideal.Quotient.eq_zero_iff_mem]
    exact hm
  have hc : Fintype.card F = p^2 := Nat.card_eq_fintype_card.symm.trans hn
  obtain ⟨u,hu⟩ := square_in_quadratic_residue hp ho hc a ha
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨x,?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_pow,map_natCast,pow_two,← hu,sub_self]

theorem sign_not_stable {S : Type} [CommRing S]
    (τ : S →+* S) (Q : Ideal S) [Q.IsPrime]
    (δ x : S) (hδ : τ δ = -δ) (hx : τ x = x)
    (hQ : ∀ z ∈ Q, τ z ∈ Q) (h : δ^2 - x^2 ∈ Q) (hn : (2:S)*δ ∉ Q) : False := by
  rw [sq_sub_sq] at h
  apply hn
  rcases Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› h with he|he
  · have hg := hQ _ he
    rw [map_add,hδ,hx] at hg
    rw [show 2*δ = (δ+x)-(-δ+x) by ring]
    exact Q.sub_mem he hg
  · have hg := hQ _ he
    rw [map_sub,hδ,hx] at hg
    rw [show 2*δ = (δ-x)-(-δ-x) by ring]
    exact Q.sub_mem he hg

theorem split_radical (hdeg : finrank L M = 2) {a : ℕ} (ha : ¬ IsSquare (a:L))
    (δ : 𝓞 M) (hδ : δ^2 = a)
    (P : Ideal (𝓞 L)) [P.IsMaximal] (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver P]
    {p : ℕ} (hp : p.Prime) (ho : 2 < p) (hm : (p:𝓞 L) ∈ P) (hn : P.absNorm = p^2)
    (hpa : ¬p ∣ a) : Q.ramificationIdx (𝓞 L) = 1 ∧ Q.inertiaDeg (𝓞 L) = 1 := by
  obtain ⟨x,hx⟩ := residue_representative P hp ho hm hn a hpa
  let G := M ≃ₐ[L] M
  have hs : MulAction.stabilizer G Q = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 1
    by_contra h
    have hfix : act g (algebraMap (𝓞 L) (𝓞 M) x) = algebraMap (𝓞 L) (𝓞 M) x := by
      apply RingOfIntegers.ext
      exact g.commutes (x:L)
    have hst (z : 𝓞 M) (hz : z ∈ Q) : act g z ∈ Q := by
      change g • z ∈ Q
      have he : g • Q = Q := hg
      rw [← he,Ideal.mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul]
      exact hz
    refine sign_not_stable (act g) Q _ _ (flip_of_quadratic L M hdeg ha δ hδ g h)
      hfix hst ?_ ?_
    · have hh := Ideal.sub_mem _ (show (0:𝓞 L) ∈ P from P.zero_mem) hx
      rw [zero_sub,neg_sub] at hh
      have ht := (Ideal.mem_of_liesOver Q P _).mp hh
      rwa [map_sub,map_pow,map_natCast,← hδ] at ht
    · let F := 𝓞 M ⧸ Q
      let : Field F := Ideal.Quotient.field Q
      let : CharP F p := by
        apply (CharP.charP_iff_prime_eq_zero hp).mpr
        rw [← map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem,
          ← map_natCast (algebraMap (𝓞 L) (𝓞 M)),← Ideal.mem_of_liesOver Q P]
        exact hm
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_mul,map_ofNat]
      apply mul_ne_zero
      · exact_mod_cast (mt (CharP.cast_eq_zero_iff F p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) ho))
      intro he
      have he' := congrArg (Ideal.Quotient.mk Q) hδ
      rw [map_pow,he,zero_pow (by decide),map_natCast] at he'
      exact hpa ((CharP.cast_eq_zero_iff F p a).mp he'.symm)
  have hc := Ideal.card_stabilizer_eq (G := G) P Q
  rw [hs,show Nat.card (⊥ : Subgroup G) = 1 by simp,Ideal.ramificationIdxIn_eq_ramificationIdx P Q G,
    Ideal.inertiaDegIn_eq_inertiaDeg P Q G] at hc
  exact ⟨Nat.eq_one_of_mul_eq_one_right hc.symm,Nat.eq_one_of_mul_eq_one_left hc.symm⟩

end Density.Tower
