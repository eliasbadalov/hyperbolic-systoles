import Density.BinaryNorm
import Density.Lift

/-! Square root of minus one at arbitrary positive depth. The older
SplitOrbit.root stops at depth two, so the lifting step is carried out
with square_correction. -/
namespace EveryGenus37.Bounds
open NumberField
open scoped NumberField

theorem local_iota {F : Type} [Field F] [NumberField F] (P : Ideal (𝓞 F)) [P.IsMaximal]
    {p k : ℕ} (hp : p.Prime) (hn : P.absNorm = p ^ 2) (h2 : (2 : 𝓞 F) ∉ P)
    (hk : 0 < k) :
    (2 : 𝓞 F ⧸ P ^ k) ≠ 0 ∧ ∃ i : 𝓞 F ⧸ P ^ k, i ^ 2 = -1 := by
  have hne : (2 : 𝓞 F ⧸ P ^ k) ≠ 0 := by
    intro h
    apply h2
    refine Ideal.pow_le_self hk.ne' ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    exact h
  refine ⟨hne, ?_⟩
  let K := 𝓞 F ⧸ P
  let : Field K := Ideal.Quotient.field P
  let : Finite K := (Ideal.absNorm_ne_zero_iff P).mp (hn ▸ pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite K
  have hc : Fintype.card K = p ^ 2 := Nat.card_eq_fintype_card.symm.trans hn
  have hsq : IsSquare (-1 : K) := by
    rw [FiniteField.isSquare_neg_one_iff, hc, Nat.pow_mod]
    have h := Nat.mod_lt p (show 0 < 4 by decide)
    interval_cases p % 4 <;> decide
  obtain ⟨u,hu⟩ := hsq
  have hnu : u ≠ 0 := by
    intro e
    simp [e] at hu
  have htwo : (2 : K) ≠ 0 := by
    intro h
    apply h2
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_ofNat]
    exact h
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (I := P) u
  obtain ⟨c,hc'⟩ := Ideal.Quotient.mk_surjective (I := P) ((2 * u)⁻¹)
  have e : x ^ 2 - (-1) ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_neg, map_one, map_pow, hx]
    exact sub_eq_zero.mpr ((pow_two _).trans hu.symm)
  have d : 2 * x * c - 1 ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, map_mul,
      map_ofNat, hx, hc']
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (mul_ne_zero htwo hnu))
  obtain ⟨y,_,hy⟩ := Density.Quat.square_correction P e d k
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_neg, map_one, map_pow, sub_eq_zero] at hy
  exact ⟨_,hy⟩

end EveryGenus37.Bounds
