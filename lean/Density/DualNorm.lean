import Density.Level
import Mathlib.NumberTheory.NumberField.Discriminant.Different

open NumberField Module FractionalIdeal
open scoped NumberField nonZeroDivisors Classical
noncomputable section
namespace Density.Box

variable {E : Type} [Field E] [NumberField E]

/-- A trace-dual point y gives an integral ideal y I 𝔇, where 𝔇 is
the different. Its norm is a positive integer if y is nonzero. -/
theorem dual_norm {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) {y : E}
    (hy : y ∈ dual ℤ ℚ (I : FractionalIdeal (𝓞 E)⁰ E)) (hn : y ≠ 0) :
    (1:ℝ) ≤ (discr E).natAbs * (I.absNorm:ℝ) * |(Algebra.norm ℚ y:ℝ)| := by
  let J : FractionalIdeal (𝓞 E)⁰ E := I
  let A : FractionalIdeal (𝓞 E)⁰ E := spanSingleton (𝓞 E)⁰ y
  let D : FractionalIdeal (𝓞 E)⁰ E := differentIdeal ℤ (𝓞 E)
  have hJ : J ≠ 0 := by simpa [J] using hI
  have hA : A ≠ 0 := spanSingleton_ne_zero_iff.mpr hn
  have hD : D ≠ 0 := by rw [show D = _ from coeIdeal_differentIdeal ℤ ℚ E (𝓞 E)]; simp
  have he : D * J * dual ℤ ℚ J = 1 := by
    rw [mul_assoc, self_mul_dual ℤ ℚ hJ, show D = _ from coeIdeal_differentIdeal ℤ ℚ E (𝓞 E),
      inv_mul_cancel₀ (by simp)]
  have hle : D * J * A ≤ 1 :=
    (mul_le_mul_right (spanSingleton_le_iff_mem.mpr hy) (D * J)).trans_eq he
  obtain ⟨B,hB⟩ := le_one_iff_exists_coeIdeal.mp hle
  have hb : B ≠ ⊥ := by
    intro hb
    have hz : D*J*A ≠ 0 := mul_ne_zero (mul_ne_zero hD hJ) hA
    apply hz
    rw [← hB,hb]
    simp
  have hpos : (1:ℚ) ≤ FractionalIdeal.absNorm (D*J*A) := by
    rw [← hB, coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hb)
  unfold D J A at hpos
  rw [map_mul,map_mul,coeIdeal_absNorm,coeIdeal_absNorm,
    FractionalIdeal.absNorm_span_singleton,absNorm_differentIdeal E] at hpos
  exact_mod_cast hpos

theorem ideal_basis (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) :
    ∃ b : Basis (E →+* ℂ) ℚ E, ((I : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E).restrictScalars ℤ =
      Submodule.span ℤ (Set.range b) := by
  let J : (FractionalIdeal (𝓞 E)⁰ E)ˣ := Units.mk0 I (by simpa using hI)
  let b := basisOfFractionalIdeal E J
  let e := Fintype.equivOfCardEq (α := Free.ChooseBasisIndex ℤ J) (β := E →+* ℂ)
    (by rw [Embeddings.card, finrank_eq_card_basis b])
  refine ⟨b.reindex e,?_⟩
  rw [Basis.coe_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  ext x
  exact (mem_span_basisOfFractionalIdeal E (I := J)).symm

end Density.Box
