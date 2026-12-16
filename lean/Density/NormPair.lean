import Density.DualPair

open NumberField Module
open scoped NumberField Pointwise nonZeroDivisors
noncomputable section
namespace Density.Norms

variable {k M : Type} [Field k] [Field M] [NumberField k] [NumberField M]
    [Algebra k M] [IsGalois k M]

theorem int_degree : finrank (𝓞 k) (𝓞 M) = finrank k M := by
  rw [← IsGaloisGroup.card_eq_finrank' (M ≃ₐ[k] M) (𝓞 k) (𝓞 M),
    IsGalois.card_aut_eq_finrank]

theorem norm_extend (hd : finrank k M = 2) (x : Cl k) :
    normCl k M (extend k M x) = x^2 := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  rw [extend_mk,norm_mk,← map_pow]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change Ideal.relNorm (𝓞 k) (I.val.map (algebraMap (𝓞 k) (𝓞 M))) = I.val^2
  rw [Ideal.relNorm_algebraMap,int_degree,hd]

theorem norm_pair (hd : finrank k M = 2) (h : 2 < (normCl k M).range.index) :
    ∃ χ ψ : SignChar (Cl k), χ ≠ 1 ∧ ψ ≠ 1 ∧ χ * ψ ≠ 1 ∧
      (∀ y, χ (normCl k M y) = 1) ∧ (∀ y, ψ (normCl k M y) = 1) := by
  let N := (normCl k M).range
  let p := QuotientGroup.mk' N
  have hp := QuotientGroup.mk'_surjective N
  have hn (y : Cl M) : p (normCl k M y) = 1 := QuotientGroup.eq_one_iff _ |>.mpr ⟨y,rfl⟩
  have he (x : Cl k ⧸ N) : x^2 = 1 := by
    obtain ⟨a,rfl⟩ := hp x
    rw [← map_pow,← norm_extend hd,hn]
  obtain ⟨a,b,ha,hb,hab⟩ := dual_pair _ he h
  have hj : Function.Injective (fun χ : SignChar (Cl k ⧸ N) => χ.comp p) := by
    intro χ ψ h
    apply MonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := hp x
    exact DFunLike.congr_fun h x
  refine ⟨a.comp p,b.comp p,hj.ne ha,hj.ne hb,?_,fun y => ?_,fun y => ?_⟩
  · intro heq
    apply hab
    apply hj
    have hh : b.comp p * b.comp p = 1 := by
      apply MonoidHom.ext
      intro x
      change b (p x) * b (p x) = 1
      rw [← pow_two,← map_pow,he,map_one]
    exact mul_right_cancel (heq.trans hh.symm)
  · rw [MonoidHom.comp_apply,hn,map_one]
  rw [MonoidHom.comp_apply,hn,map_one]

end Density.Norms
