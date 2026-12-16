import Transfer.Scaled
import Density.QPlaces

open Finset Module NumberField Density
open scoped Classical NumberField
namespace Transfer

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E]
    [Algebra k E]

/-- At least one orbit of real embeddings avoids the split place.
We use that the automorphisms fix a quadratic field. -/
theorem away_orbit [IsGalois k E] (hk : finrank ℚ k = 2) (σ : E →+* ℂ) :
    ∃ φ : E →+* ℂ, ∀ τ : E ≃ₐ[k] E, φ.comp τ.toRingEquiv.toRingHom ≠ σ := by
  let f : (E ≃ₐ[k] E) → (E →+* ℂ) := fun τ => σ.comp τ.toRingEquiv.toRingHom
  have hn : ¬ Function.Surjective f := by
    intro h
    have hc := Fintype.card_le_of_surjective f h
    rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      ← finrank_mul_finrank ℚ k E,hk] at hc
    have := finrank_pos (R := k) (M := E)
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨φ,hφ⟩ := hn
  refine ⟨φ,fun τ he => hφ τ.symm ?_⟩
  ext1 x
  have h := DFunLike.congr_fun he (τ.symm x)
  change φ (τ (τ.symm x)) = σ (τ.symm x) at h
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

/-- The numerator has one sign at every definite place. The trace
is a sum with strictly positive denominators over a definite orbit.
We only need this one orbit, even if the split trace is positive. -/
theorem zero_on_orbit [IsTotallyReal E] [IsGalois k E] (hk : finrank ℚ k = 2)
    (σ : E →+* ℂ) (H : Subgroup (E ≃ₐ[k] E)) (x z N : E)
    (he : z*N^2 = x-2) (hd : ∀ φ : E →+* ℂ, φ ≠ σ → 0 < ‖φ N‖ ∧ ‖φ x‖ ≤ 2)
    (ht : groupTrace H z = 0) : z = 0 := by
  obtain ⟨φ,hφ⟩ := away_orbit (E := E) hk σ
  let f := Quat.realPlace φ
  have hn (τ : E ≃ₐ[k] E) : f (τ z) ≤ 0 := by
    let ψ := φ.comp τ.toRingEquiv.toRingHom
    obtain ⟨hp,hx⟩ := hd ψ (hφ τ)
    have hu : f (τ x) ≤ 2 := (Complex.re_le_norm (ψ x)).trans hx
    have hne : N ≠ 0 := fun h => by rw [h,map_zero,norm_zero] at hp; exact lt_irrefl _ hp
    have ht' := congrArg f (congrArg τ he)
    simp only [map_mul,map_pow,map_sub,map_ofNat] at ht'
    exact nonpos_of_mul_nonpos_left (ht'.trans_le (sub_nonpos.mpr hu))
      (sq_pos_of_ne_zero ((map_ne_zero f).mpr ((map_ne_zero τ).mpr hne)))
  have hsum := congrArg f ht
  rw [groupTrace,map_sum,map_zero] at hsum
  have hid := (sum_eq_zero_iff_of_nonpos (fun τ _ => hn τ)).mp hsum 1 (by simp)
  apply f.injective
  rw [map_zero]
  exact hid

/-- Cancellation at every marked prime is inherited by the total
relative trace. This uses no first negative index and no counting
bound on subsets of a fiber. -/
theorem integral_orbit {a : ℕ} (s : Primes.Lists a)
    (H : ℕ → Subgroup (E ≃ₐ[k] E))
    (hc : ∀ j ≤ r, Nat.card (H j) = 2^j) (hm : ∀ j < r, H j ≤ H (j+1))
    (y : ℕ) (hy : s.level.Coprime y) (w : 𝓞 E) (z : E)
    (hw : (w:E) = (s.level:E)^2*z)
    (loc : ∀ j < r, ∀ p ∈ s.primes j, ∃ c : ReductionAt k E p,
      Nonempty (Pairing c (H j) (H (j+1)) ((y:𝓞 E)^2*w) (s.level / p))) :
    IsIntegral ℤ (groupTrace (H r) z) := by
  have hall : ∀ p ∈ s.all, p.Prime ∧ 2 < p ∧ ∃ i < r, p ∈ s.primes i := by
    have aux (n : ℕ) (hn : n ≤ r) : ∀ p ∈ (range n).biUnion s.primes,
        p.Prime ∧ 2 < p ∧ ∃ i < r, p ∈ s.primes i := by
      intro p hp
      obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
      have hir := (mem_range.mp hi).trans_le hn
      have h := s.spec i hir p hp
      have hu := (width_bounds hir).1
      have hl := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 30 ≤ width i-1)).trans_lt h.2.1
      exact ⟨h.1, by omega, i, hir, hp⟩
    unfold Primes.Lists.all
    exact aux r le_rfl
  have hd := s.level_all
  generalize s.all = M at hall hd
  have hmono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) : H i ≤ H j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hm j (by omega))
  apply clear_integral M (integralTrace (H r) w) _ (fun p hp => (hall p hp).1)
  · rw [integralTrace_factor _ w z s.level hw,hd]
  intro p hp
  obtain ⟨pp,ho,i,hi,hpi⟩ := hall p hp
  have hunit : IsCoprime ((p:𝓞 E)^2) ((y:𝓞 E)^2) := by
    apply IsCoprime.pow
    apply coprime_cast
    exact Nat.Coprime.of_dvd_left (by rw [hd]; exact dvd_prod_of_mem (fun q => q) hp) hy
  obtain ⟨c,⟨q⟩⟩ := loc i hi p hpi
  have hq := q.cancel
  rw [scale_trace] at hq
  exact pass_parent (hmono hi le_rfl) w pp ho (hc (i+1) hi) (hunit.dvd_of_dvd_mul_left hq)

end Transfer
