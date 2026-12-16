import Density.StableRadical

open NumberField Module
open scoped NumberField Classical
noncomputable section
namespace Density.Tower

variable {k L : Type} [Field k] [Field L] [Algebra k L] [NumberField L] [IsTotallyReal L]

def place (φ : L →+* ℂ) : L →+* ℝ := (IsTotallyReal.complexEmbedding_isReal φ).embedding

def archBit (x : L) (ρ : k →+* ℂ) : Bool :=
  decide (∃ φ : L →+* ℂ, φ.comp (algebraMap k L) = ρ ∧ 0 < place φ x)

variable [IsGalois k L]

theorem archBit_iff {x : L} (hx : Stable k x) (φ : L →+* ℂ) :
    archBit x (φ.comp (algebraMap k L)) = true ↔ 0 < place φ x := by
  rw [archBit,decide_eq_true_iff]
  refine ⟨?_,fun h => ⟨φ,rfl,h⟩⟩
  rintro ⟨ψ,he,hp⟩
  obtain ⟨g,rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ ψ he.symm
  obtain ⟨b,hb⟩ := hx g.symm
  change 0 < place φ (g.symm x) at hp
  rw [hb,map_mul,map_pow] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

theorem arch_product {x y : L} (hx : Stable k x) (hy : Stable k y)
    (h : ∀ ρ : k →+* ℂ, archBit x ρ = archBit y ρ) : AllPositive (x*y) := by
  intro φ
  have he : 0 < place φ x ↔ 0 < place φ y := by
    rw [← archBit_iff hx,← archBit_iff hy,h]
  have hp : 0 ≤ place φ (x*y) := by
    rw [map_mul]
    by_cases hpos : 0 < place φ x
    · exact (mul_pos hpos (he.mp hpos)).le
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hpos) (le_of_not_gt (mt he.mpr hpos))
  refine ⟨Real.sqrt (place φ (x*y)),?_⟩
  rw [← Complex.ofReal_pow,Real.sq_sqrt hp,place,ComplexEmbedding.IsReal.coe_embedding_apply]

end Density.Tower
