import Density.Orders
import Mathlib.GroupTheory.IndexNormal

open NumberField IntermediateField Module
open scoped NumberField Pointwise
namespace Density.Tower

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] [IsGalois k L]

theorem fixed_degree {H : Subgroup (L ≃ₐ[k] L)} (hi : H.index = 2) :
    finrank k (fixedField H) = 2 := by
  apply Nat.eq_of_mul_eq_mul_right (finrank_pos (R := fixedField H) (M := L))
  rw [finrank_mul_finrank,finrank_fixedField_eq_card,mul_comm,← hi,H.card_mul_index,
    IsGalois.card_aut_eq_finrank]

omit [IsGalois k L] in
theorem different_below (M : IntermediateField k L) (hu : differentIdeal (𝓞 k) (𝓞 L) = ⊤) :
    differentIdeal (𝓞 k) (𝓞 M) = ⊤ := by
  let _ : Algebra (FractionRing (𝓞 k)) (FractionRing (𝓞 M)) := FractionRing.liftAlgebra _ _
  let _ : Algebra (FractionRing (𝓞 k)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  let _ : Algebra (FractionRing (𝓞 M)) (FractionRing (𝓞 L)) := FractionRing.liftAlgebra _ _
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 k) (𝓞 M) (𝓞 L)] at hu
  apply (Ideal.map_eq_top_iff (algebraMap (𝓞 M) (𝓞 L))
    (FaithfulSMul.algebraMap_injective _ _) (algebraMap_isIntegral_iff.mpr inferInstance)).mp
  exact top_unique (hu.ge.trans Ideal.mul_le_right)

theorem stab_size (P : Ideal (𝓞 k)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] :
    Nat.card (MulAction.stabilizer (L ≃ₐ[k] L) Q) =
      Q.ramificationIdx (𝓞 k) * Q.inertiaDeg (𝓞 k) := by
  rw [Ideal.card_stabilizer_eq P Q,Ideal.ramificationIdxIn_eq_ramificationIdx P Q (L ≃ₐ[k] L),
    Ideal.inertiaDegIn_eq_inertiaDeg P Q (L ≃ₐ[k] L)]

theorem inertia_small (hk : finrank k L = 2) (P : Ideal (𝓞 k)) [P.IsMaximal]
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P] :
    Q.inertiaDeg (𝓞 k) = 1 ∨ Q.inertiaDeg (𝓞 k) = 2 := by
  have hn := Nat.card_le_card_of_injective (MulAction.stabilizer (L ≃ₐ[k] L) Q).subtype
    (Subgroup.subtype_injective _)
  rw [stab_size P Q,IsGalois.card_aut_eq_finrank,hk] at hn
  have h := (Nat.le_mul_of_pos_left _ (Q.ramificationIdx_pos (𝓞 k))).trans hn
  have := Q.inertiaDeg_pos (𝓞 k)
  omega

/-- An inert prime in the quadratic factor has an outside lift in the
stabilizer. Compare orders in the two decomposition groups. -/
theorem outside_lift (H : Subgroup (L ≃ₐ[k] L)) (P : Ideal (𝓞 k)) [P.IsMaximal]
    (Q : Ideal (𝓞 (fixedField H))) [Q.IsMaximal] [Q.LiesOver P]
    (R : Ideal (𝓞 L)) [R.IsMaximal] [R.LiesOver Q] (hf : Q.inertiaDeg (𝓞 k) = 2) :
    ∃ g ∉ H, g • R = R := by
  have hrp : R.LiesOver P := Ideal.LiesOver.trans R Q P
  by_contra! h
  let D := MulAction.stabilizer (L ≃ₐ[k] L) R
  let D' := MulAction.stabilizer (L ≃ₐ[fixedField H] L) R
  have hm (g : D) : g.val ∈ H := by
    by_contra hn
    exact h g.val hn g.prop
  let i : D → H := fun g => ⟨g.val,hm g⟩
  let e := subgroupEquivAlgEquiv H
  have hd (g : D) : e (i g) ∈ D' := by
    change e (i g) • R = R
    exact g.prop
  let f : D → D' := fun g => ⟨_,hd g⟩
  have hi : Function.Injective f := by
    intro a b he
    have he' : e (i a) = e (i b) := congrArg Subtype.val he
    exact Subtype.ext (congrArg (fun z : H => z.val) (e.injective he'))
  have hn := Nat.card_le_card_of_injective f hi
  unfold D D' at hn
  rw [stab_size P R,stab_size Q R,Ideal.ramificationIdx_tower (R := 𝓞 k) Q R,
    Ideal.inertiaDeg_tower (R := 𝓞 k) Q R,hf,mul_mul_mul_comm] at hn
  have hpos := Nat.mul_pos (R.ramificationIdx_pos (𝓞 (fixedField H)))
    (R.inertiaDeg_pos (𝓞 (fixedField H)))
  have ht := Nat.le_of_mul_le_mul_right (hn.trans (one_mul _).ge) hpos
  have := Q.ramificationIdx_pos (𝓞 k)
  omega

end Density.Tower
