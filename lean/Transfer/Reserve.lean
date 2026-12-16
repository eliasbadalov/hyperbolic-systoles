import Transfer.Levels
import Density.FromCover

open Density Density.Quat NumberField Module
open scoped NumberField MatrixGroups
namespace Transfer.Congruence

variable {E : Type} [Field E] [NumberField E]

theorem finite_residue {z : 𝓞 E} (h : z ≠ 0) : Finite (Residue z) := by
  refine (Ideal.absNorm_ne_zero_iff (Ideal.span {z})).mp ?_
  rwa [ne_eq,Ideal.absNorm_eq_zero_iff,Ideal.span_singleton_eq_bot]

theorem card_residue (E : Type) [Field E] [NumberField E] (p : ℕ) :
    Nat.card (Residue (p:𝓞 E)) = p^finrank ℚ E := by
  change Ideal.absNorm (Ideal.span {(p:𝓞 E)}) = _
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]

theorem principal_index (a b t : 𝓞 E) (ht : t ≠ 0) :
    (principal a b t).FiniteIndex ∧
      (principal a b t).index ≤ (Nat.card (Residue t))^4 := by
  let f := intoUnits (red t) a b
  let F := fun x : f.range => (QuaternionAlgebra.equivProd _ _ _) x.val.val
  have hi : Function.Injective F := by
    intro x y h
    exact Subtype.ext (Units.ext ((QuaternionAlgebra.equivProd _ _ _).injective h))
  have := finite_residue ht
  have := Finite.of_injective F hi
  constructor
  · exact ⟨by rw [principal,Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
  · rw [principal,Subgroup.index_ker]
    apply (Nat.card_le_card_of_injective F hi).trans
    rw [Nat.card_prod,Nat.card_prod,Nat.card_prod]
    exact le_of_eq (by ring)

theorem reserve (a b : 𝓞 E) {G : Type} [Group G] (e : G ≃* Ones a b)
    (J : Subgroup G) [J.FiniteIndex] :
    let H := (principal a b 15).comap e.toMonoidHom ⊓ J
    H.FiniteIndex ∧ H.index ≤ (15^finrank ℚ E)^4 * J.index := by
  obtain ⟨hfin,hidx⟩ := principal_index a b 15 (by norm_num)
  have hcard : Nat.card (Residue (15:𝓞 E)) = 15^finrank ℚ E := by
    simpa using card_residue E 15
  rw [hcard] at hidx
  refine ⟨inferInstance, Subgroup.index_inf_le.trans ?_⟩
  exact Nat.mul_le_mul_right _ ((Subgroup.index_comap_of_surjective
    (H := principal a b 15) (f := e.toMonoidHom) e.surjective).trans_le hidx)

end Transfer.Congruence
