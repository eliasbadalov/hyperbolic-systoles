import Density.InertiaSquare
import Density.RamifiedSquare
import Density.Local

open NumberField Module
open scoped NumberField Pointwise

namespace Density.Tower

variable (L M : Type) [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra L M] [IsGalois L M]

theorem flip_of_quadratic (hdeg : finrank L M = 2) {a : ℕ} (ha : ¬ IsSquare (a:L))
    (δ : 𝓞 M) (hδ : δ^2 = a) (σ : M ≃ₐ[L] M) (hne : σ ≠ 1) :
    act σ δ = -δ := by
  have hs : (act σ δ)^2 = δ^2 := by rw [← map_pow,hδ,map_natCast]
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
  rw [map_natCast,map_mul,hx,← pow_two]
  simpa using congrArg (algebraMap (𝓞 M) M) hδ.symm

theorem different_of_trivial_inertia
    (h : ∀ Q : Ideal (𝓞 M), Q.IsMaximal → ∀ g : M ≃ₐ[L] M,
      g ∈ Q.inertia (M ≃ₐ[L] M) → g = 1) :
    differentIdeal (𝓞 L) (𝓞 M) = ⊤ := by
  by_contra hn
  obtain ⟨Q,hQ,hle⟩ := Ideal.exists_le_maximal _ hn
  let P := Q.under (𝓞 L)
  have he : Nat.card (Q.inertia (M ≃ₐ[L] M)) = 1 := by
    rw [show Q.inertia (M ≃ₐ[L] M) = ⊥ from
      eq_bot_iff.mpr fun g hg => h Q hQ g hg]
    simp
  rw [Ideal.card_inertia_eq_ramificationIdxIn P Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx P Q (M ≃ₐ[L] M),
    Ideal.ramificationIdx_eq_one_iff] at he
  exact (not_dvd_differentIdeal_iff.mpr he) (Ideal.dvd_iff_le.mpr hle)

theorem different_of_root (hdeg : finrank L M = 2) {a : ℕ} (ha : ¬ IsSquare (a:L))
    (J : Ideal (𝓞 L)) (hJ : J^2 = primeIdealOf L a)
    (δ y : 𝓞 M) (hδ : δ^2 = a) (hy : 2*y = 1+δ) :
    differentIdeal (𝓞 L) (𝓞 M) = ⊤ := by
  apply different_of_trivial_inertia
  intro Q hQ σ hσ
  by_contra hn
  have hne : a ≠ 0 := by
    rintro rfl
    exact ha (by simp)
  have hd : δ ≠ 0 := fun he => Nat.cast_ne_zero.mpr hne
    (hδ.symm.trans (by rw [he]; simp))
  have hfix (x : 𝓞 L) : act σ (algebraMap (𝓞 L) (𝓞 M) x) = algebraMap (𝓞 L) (𝓞 M) x := by
    apply RingOfIntegers.ext
    exact σ.commutes (x : L)
  refine inertia_square _ (act σ) hfix J δ y hd hy ?_
    (flip_of_quadratic L M hdeg ha δ hδ σ hn) Q (Ideal.mem_inertia.mp hσ)
  rw [← Ideal.map_pow,hJ,primeIdealOf,Ideal.map_span,Set.image_singleton,map_natCast,hδ]

end Density.Tower
