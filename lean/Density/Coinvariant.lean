import Density.AugSimple
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace Density.GS
open Module Submodule

variable (G : Type) [Group G] (M : Type) [AddCommGroup M] [Module (GroupRing G) M]

def augPart : Submodule (GroupRing G) M := aug G • (⊤ : Submodule (GroupRing G) M)

variable [Module F₂ M] [IsScalarTower F₂ (GroupRing G) M]

/-- Dimension over F₂ of the quotient M / I M. -/
def coinrank := finrank F₂ (M ⧸ augPart G M)

variable {G M}
theorem quotient_smul (x : GroupRing G) (v : M) :
    (augPart G M).mkQ (x • v) = augmentation G x • (augPart G M).mkQ v := by
  have h : x - algebraMap F₂ (GroupRing G) (augmentation G x) ∈ aug G :=
    RingHom.mem_ker.mpr (by rw [map_sub, AlgHom.commutes]; exact sub_self _)
  have hm : (x - algebraMap F₂ (GroupRing G) (augmentation G x)) • v ∈ augPart G M :=
    Submodule.smul_mem_smul h mem_top
  rw [← Submodule.ker_mkQ (augPart G M), LinearMap.mem_ker] at hm
  have he := hm
  rw [sub_smul, map_sub, map_smul, map_smul, IsScalarTower.algebraMap_smul, sub_eq_zero] at he
  rw [map_smul]
  exact he

structure Cover (G : Type) [Group G] (M : Type) [AddCommGroup M] [Module (GroupRing G) M]
    (d : ℕ) where
  f : (Fin d → GroupRing G) →ₗ[GroupRing G] M
  onto : Function.Surjective f
  minimal : LinearMap.ker f ≤ layer (aug G) d

theorem exists_cover (M : Type) [AddCommGroup M] [Module (GroupRing G) M]
    [Module F₂ M] [IsScalarTower F₂ (GroupRing G) M] [Finite M] (hG : IsPGroup 2 G) :
    Nonempty (Cover G M (coinrank G M)) := by
  have : Finite (M ⧸ augPart G M) :=
    Finite.of_surjective _ (augPart G M).mkQ_surjective
  let b : Basis (Fin (coinrank G M)) F₂ (M ⧸ augPart G M) := Module.finBasis _ _
  choose v hv using fun i => (augPart G M).mkQ_surjective (b i)
  let L := Fintype.linearCombination (GroupRing G) v
  have hl (x : Fin (coinrank G M) → GroupRing G) :
      (augPart G M).mkQ (L x) = b.equivFun.symm (fun i => augmentation G (x i)) := by
    unfold L
    rw [Basis.equivFun_symm_apply, Fintype.linearCombination_apply, map_sum]
    simp_rw [quotient_smul, hv]
  refine ⟨L, LinearMap.range_eq_top.mp (generate_of_coinvariants hG _ ?_), ?_⟩
  · apply top_unique
    intro m _
    let x : Fin (coinrank G M) → GroupRing G :=
      fun i => algebraMap F₂ (GroupRing G) (b.equivFun ((augPart G M).mkQ m) i)
    have h : (augPart G M).mkQ (L x) = (augPart G M).mkQ m := by
      rw [hl]
      simp only [x, AlgHom.commutes]
      exact b.equivFun.symm_apply_apply _
    refine Submodule.mem_sup.mpr ⟨L x,⟨x,rfl⟩,m - L x,?_,add_sub_cancel _ _⟩
    change m - L x ∈ augPart G M
    rw [← Submodule.ker_mkQ (augPart G M), LinearMap.mem_ker, map_sub, h, sub_self]
  · intro x hx
    have he := hl x
    rw [LinearMap.mem_ker.mp hx,map_zero] at he
    have hz := b.equivFun.symm.injective (he.symm.trans (map_zero _).symm)
    exact layer_mem.mpr fun i => RingHom.mem_ker.mpr (congrFun hz i)

end Density.GS
