import Density.Conjugates
import Mathlib.RingTheory.Coprime.Lemmas

open Finset NumberField
open scoped Classical NumberField
noncomputable section
namespace Density

theorem coprime_cast {R : Type*} [CommRing R] {a b : ℕ} (h : a.Coprime b) :
    IsCoprime (a:R) (b:R) := by
  simpa only [map_natCast] using h.isCoprime.map (Int.castRingHom R)

theorem square_product_dvd {R : Type*} [CommRing R] (S : Finset ℕ) (x : R)
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, (p:R)^2 ∣ x) :
    (↑(∏ p ∈ S, p) : R)^2 ∣ x := by
  rw [Nat.cast_prod, ← prod_pow]
  refine prod_dvd_of_coprime ?_ hd
  intro p h q h' he
  exact (coprime_cast ((Nat.coprime_primes (hp p h) (hp q h')).mpr he)).pow

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]

def integralTrace (H : Subgroup (E ≃ₐ[k] E)) (w : 𝓞 E) : 𝓞 E :=
  ∑ σ : H, RingOfIntegers.mapRingHom (σ.val.toRingEquiv.toRingHom) w

theorem integralTrace_coe (H : Subgroup (E ≃ₐ[k] E)) (w : 𝓞 E) :
    (integralTrace H w : E) = groupTrace H (w:E) := by
  change algebraMap (𝓞 E) E _ = _
  rw [integralTrace, map_sum, groupTrace]
  exact (sum_subtype (p := fun σ => σ ∈ H) (H : Set (E ≃ₐ[k] E)).toFinset
    (by simp) (fun σ => σ (w:E))).symm

theorem integralTrace_factor (H : Subgroup (E ≃ₐ[k] E)) (w : 𝓞 E)
    (z : E) (D : ℕ) (hw : (w:E) = (D:E)^2 * z) :
    (integralTrace H w : E) = (D:E)^2 * groupTrace H z := by
  rw [integralTrace_coe, hw]
  simp only [groupTrace, map_mul, map_pow, map_natCast, mul_sum]

theorem integralTrace_dvd (H : Subgroup (E ≃ₐ[k] E)) (w : 𝓞 E)
    (p : ℕ) (hd : (p : 𝓞 E)^2 ∣ w) : (p : 𝓞 E)^2 ∣ integralTrace H w := by
  refine dvd_sum fun σ _ => ?_
  simpa only [map_pow, map_natCast] using
    map_dvd (RingOfIntegers.mapRingHom σ.val.toRingEquiv.toRingHom) hd

theorem integralTrace_trans (H K : Subgroup (E ≃ₐ[k] E)) (h : H ≤ K) (w : 𝓞 E) :
    integralTrace K (integralTrace H w) = (Nat.card H : 𝓞 E) * integralTrace K w := by
  unfold integralTrace
  simp only [map_sum]
  rw [sum_comm, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun τ _ => ?_
  let t : K := ⟨τ.val, h τ.prop⟩
  exact Equiv.sum_comp (Equiv.mulRight t)
    (fun σ : K => RingOfIntegers.mapRingHom σ.val.toRingEquiv.toRingHom w)

/-- Propagate a vanishing parent residue down the tower. The
multiplicity is a power of two, hence cancellable at every odd marker. -/
theorem pass_parent {H K : Subgroup (E ≃ₐ[k] E)} (h : H ≤ K) (w : 𝓞 E)
    {p j : ℕ} (hp : p.Prime) (ho : 2 < p) (hc : Nat.card H = 2^j)
    (hd : (p:𝓞 E)^2 ∣ integralTrace H w) :
    (p:𝓞 E)^2 ∣ integralTrace K w := by
  have hx := integralTrace_dvd K _ p hd
  rw [integralTrace_trans H K h, hc] at hx
  have hn := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  have hcop : IsCoprime ((p:𝓞 E)^2) (↑(2^j:ℕ) : 𝓞 E) := by
    rw [← Nat.cast_pow]
    exact coprime_cast ((hn.pow_left 2).pow_right j)
  exact hcop.dvd_of_dvd_mul_left hx

end Density
