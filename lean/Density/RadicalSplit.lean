import Density.Dyadic
import Density.StableRadical

open NumberField Module
open scoped NumberField Pointwise
namespace Density.Tower

theorem inertia_odd {R S : Type} [CommRing R] [CommRing S] [IsDedekindDomain S] 
    (f : R →+* S) (τ : S →+* S) (hf : ∀ x, τ (f x) = f x)
    (J : Ideal R) (δ : S) (hd : δ ≠ 0)
    (hj : (J.map f)^2 = Ideal.span {δ^2}) (ht : τ δ = -δ)
    (Q : Ideal S) [Q.IsPrime] (h₂ : (2:S) ∉ Q) (hq : ∀ x, τ x - x ∈ Q) : False := by
  let D := Ideal.span ({δ} : Set S)
  have hh : J.map f ≤ D * Q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have hb' : f b ∈ J.map f := Ideal.mem_map_of_mem f hb
    have hdiv : δ ∣ f b := by
      rw [← IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0),← Ideal.mem_span_singleton,← hj]
      exact Ideal.pow_mem_pow hb' _
    obtain ⟨x,hx⟩ := hdiv
    have ht' : τ x = -x := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr hd)
      rw [neg_mul_neg,← ht,← map_mul,← hx,hf]
    have hmem := hq x
    rw [ht',show -x-x = -(2*x) by ring,neg_mem_iff] at hmem
    change f b ∈ D * Q
    rw [hx]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self δ)
      ((Ideal.IsPrime.mem_or_mem ‹Q.IsPrime› hmem).resolve_left h₂)
  have hsq : D^2 = (J.map f)^2 := by rw [hj]; exact Ideal.span_singleton_pow δ 2
  have hle : D^2 ≤ D^2 * Q^2 := by
    rw [← mul_pow]
    exact hsq.le.trans (Ideal.pow_right_mono hh _)
  obtain ⟨B,hB⟩ := Ideal.dvd_iff_le.mpr hle
  have hn : D ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hd
  have hone : 1 = Q^2 * B := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_one,← mul_assoc]
    exact hB
  have htop : (1 : Ideal S) ≤ Q := by
    rw [hone]
    exact Ideal.mul_le_left.trans (Ideal.pow_le_self (by decide : 2 ≠ 0))
  rw [Ideal.one_eq_top] at htop
  exact Ideal.IsPrime.ne_top ‹Q.IsPrime› (top_unique htop)

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [IsGalois L M]

omit [NumberField L] [NumberField M] [IsGalois L M] in
theorem act_fix (σ : M ≃ₐ[L] M) (x : 𝓞 L) :
    act σ (algebraMap (𝓞 L) (𝓞 M) x) = algebraMap (𝓞 L) (𝓞 M) x := by
  apply RingOfIntegers.ext
  exact σ.commutes (x:L)

theorem flip (hdeg : finrank L M = 2) {a : 𝓞 L} (ha : ¬ IsSquare (a:L))
    (δ : 𝓞 M) (hδ : δ^2 = algebraMap (𝓞 L) (𝓞 M) a)
    (σ : M ≃ₐ[L] M) (hne : σ ≠ 1) : act σ δ = -δ := by
  have hs : (act σ δ)^2 = δ^2 := by rw [← map_pow,hδ,act_fix]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left ?_
  intro hfix
  obtain ⟨τ,_,hu⟩ := (Nat.card_eq_two_iff' (1 : M ≃ₐ[L] M)).mp
    ((IsGalois.card_aut_eq_finrank L M).trans hdeg)
  have hu' : (δ:M) ∈ Set.range (algebraMap L M) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    by_cases h : g = 1
    · rw [h]; rfl
    rw [(hu g h).trans (hu σ hne).symm]
    exact congrArg Subtype.val hfix
  obtain ⟨x,hx⟩ := hu'
  apply ha
  refine ⟨x,?_⟩
  apply (algebraMap L M).injective
  rw [map_mul,hx,← pow_two]
  exact congrArg (algebraMap (𝓞 M) M) hδ.symm

def EightAt (P : Ideal (𝓞 L)) (a : 𝓞 L) : Prop :=
  a ∉ P ∧ ∃ x z : 𝓞 L, z ∉ P ∧ (8:𝓞 L) ∣ z^2 * a - x^2

def SquareAt (P : Ideal (𝓞 L)) (a : 𝓞 L) : Prop :=
  a ∉ P ∧ ∃ x : 𝓞 L, a - x^2 ∈ P

theorem radical_split (hdeg : finrank L M = 2) {a : 𝓞 L} (ha : ¬ IsSquare (a:L))
    (δ : 𝓞 M) (hδ : δ^2 = algebraMap (𝓞 L) (𝓞 M) a)
    (P : Ideal (𝓞 L)) [P.IsMaximal] (Q : Ideal (𝓞 M)) [Q.IsMaximal] [Q.LiesOver P]
    (hlocal : ((2:𝓞 L) ∈ P ∧ EightAt P a) ∨ ((2:𝓞 L) ∉ P ∧ SquareAt P a)) :
    Q.ramificationIdx (𝓞 L) = 1 ∧ Q.inertiaDeg (𝓞 L) = 1 := by
  let G := M ≃ₐ[L] M
  let f := algebraMap (𝓞 L) (𝓞 M)
  have h₂ : (2:𝓞 L) ∈ P ↔ (2:𝓞 M) ∈ Q := by
    rw [Ideal.mem_of_liesOver Q P,map_ofNat]
  have hd : δ ∉ Q := by
    intro hh
    have hm : δ ^ 2 ∈ Q := by rw [pow_two]; exact Q.mul_mem_right _ hh
    rw [hδ,← Ideal.mem_of_liesOver Q P] at hm
    exact hlocal.elim (fun h => h.2.1 hm) (fun h => h.2.1 hm)
  have hs : MulAction.stabilizer G Q = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 1
    by_contra h
    have hst (z : 𝓞 M) (hz : z ∈ Q) : act g z ∈ Q := by
      change g • z ∈ Q
      have he : g • Q = Q := hg
      rw [← he,Ideal.mem_pointwise_smul_iff_inv_smul_mem,inv_smul_smul]
      exact hz
    have ht := flip hdeg ha δ hδ g h
    rcases hlocal with ⟨hm,_,x,z,hz,hdiv⟩ | ⟨hm,_,x,hx⟩
    · refine dyadic_sign (act g) Q (f x) (f z * δ) ?_ (act_fix _ _) hst ?_ (h₂.mp hm) ?_
      · rw [map_mul,ht,act_fix,mul_neg]
      · have hh := map_dvd f hdiv
        rw [map_ofNat,map_sub,map_mul,map_pow,map_pow] at hh
        rw [mul_pow,hδ]
        exact hh
      · intro hh
        exact hz ((Ideal.mem_of_liesOver Q P z).mpr
          ((Ideal.IsPrime.mem_or_mem inferInstance hh).resolve_right hd))
    · refine sign_not_stable (act g) Q _ (f x) ht (act_fix _ _) hst ?_ ?_
      · have hh := (Ideal.mem_of_liesOver Q P _).mp hx
        rwa [map_sub,map_pow,← hδ] at hh
      · intro hh
        exact hm (h₂.mpr ((Ideal.IsPrime.mem_or_mem inferInstance hh).resolve_right hd))
  have hc := Ideal.card_stabilizer_eq (G := G) P Q
  rw [hs,show Nat.card (⊥ : Subgroup G) = 1 by simp,Ideal.ramificationIdxIn_eq_ramificationIdx P Q G,
    Ideal.inertiaDegIn_eq_inertiaDeg P Q G] at hc
  exact ⟨Nat.eq_one_of_mul_eq_one_right hc.symm,Nat.eq_one_of_mul_eq_one_left hc.symm⟩

end Density.Tower
