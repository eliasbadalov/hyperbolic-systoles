import Density.PrimePower
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open NumberField
open scoped NumberField
noncomputable section
namespace Density

theorem lift_iota {R : Type*} [CommRing R] (h2 : IsUnit (2:R))
    (x : R) (hx : (x^2+1)^2 = 0) : ∃ y : R, y^2 = -1 := by
  obtain ⟨t,ht⟩ := h2.exists_right_inv
  refine ⟨x + x*t*(x^2+1), ?_⟩
  linear_combination (1+x^2*t^2) * hx + x^2*(x^2+1)*ht

theorem crt_elements {R ι : Type*} [CommRing R] [Finite ι] (I : ι → Ideal R)
    (hc : Pairwise fun i j => IsCoprime (I i) (I j)) (x : ι → R) :
    ∃ y : R, ∀ i, y - x i ∈ I i := by
  obtain ⟨y,hy⟩ := Ideal.pi_quotient_surjective (I := I) hc
    (fun i => Ideal.Quotient.mk (I i) (x i))
  exact ⟨y, fun i => Ideal.Quotient.eq.mp (hy i)⟩

namespace SplitOrbit

variable {k E : Type} [Field k] [NumberField k] [Field E] [NumberField E] [Algebra k E]
  {p : ℕ} (o : SplitOrbit k E p)

theorem root (hp : p.Prime) (hodd : 2 < p) :
    ∃ t : o.reduction.R, t^2 = -1 := by
  have hM : o.Q.IsMaximal := by simpa using o.maximal 1
  let F := 𝓞 E ⧸ o.Q
  let : Field F := Ideal.Quotient.field o.Q
  let : Finite F := (Ideal.absNorm_ne_zero_iff o.Q).mp (o.norm ▸ pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite F
  have hc : Fintype.card F = p^2 := Nat.card_eq_fintype_card.symm.trans o.norm
  have hsq : IsSquare (-1:F) := by
    rw [FiniteField.isSquare_neg_one_iff, hc, Nat.pow_mod]
    have h := Nat.mod_lt p (show 0 < 4 by decide)
    interval_cases p % 4 <;> decide
  obtain ⟨u,hu⟩ := hsq
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  have hx : x^2+1 ∈ o.Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one, map_pow, pow_two, ← hu]
    exact neg_add_cancel _
  have h2 : IsUnit (2 : o.reduction.R) := by
    simpa using unit_mod_square (R := o.reduction.R) hp
      (Nat.not_dvd_of_pos_of_lt (show 0 < 2 by decide) hodd)
  apply lift_iota h2 (o.reduction.ρ x)
  rw [← map_one o.reduction.ρ, ← map_pow, ← map_add, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx 2)

theorem crt (j : ℕ) (x : (E ≃ₐ[k] E) → 𝓞 E) :
    ∃ y : 𝓞 E, ∀ g, act g y - x g ∈ o.Q ^ j := by
  obtain ⟨y,hy⟩ := crt_elements (fun g => o.atPrime g ^ j)
    (fun _ _ h => (o.distinct h).pow) (fun g => act g⁻¹ (x g))
  refine ⟨y,fun g => ?_⟩
  have h := (o.translated g _ j).mp (hy g)
  rw [map_sub, show act g (act g⁻¹ (x g)) = x g from smul_inv_smul g (x g)] at h
  exact h

theorem components_onto (x : (E ≃ₐ[k] E) → o.reduction.R) :
    ∃ y : 𝓞 E, ∀ g, component o.reduction g y = x g := by
  choose v hv using fun g => Ideal.Quotient.mk_surjective (I := o.Q^2) (x g)
  obtain ⟨y,hy⟩ := o.crt 2 v
  exact ⟨y,fun g => (Ideal.Quotient.eq.mpr (hy g)).trans (hv g)⟩

end SplitOrbit
end Density
