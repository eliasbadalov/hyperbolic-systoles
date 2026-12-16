import Density.IndexArea
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

open Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
namespace Density

theorem acts_trivially (A : SL(2,ℝ)) :
    (∀ z : ℍ, A • z = z) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro ha
    have hc : SpecialLinearGroup.toGL A ∈ Subgroup.center _ :=
      forall_smul_eq_self_iff_mem_center.mp ha
    have hs : A ∈ Subgroup.center _ := by
      apply Subgroup.mem_center_iff.mpr
      intro B
      have he := Subgroup.mem_center_iff.mp hc (SpecialLinearGroup.toGL B)
      exact Subtype.ext (congrArg Units.val he)
    obtain ⟨r,hr,he⟩ := SpecialLinearGroup.mem_center_iff.mp hs
    rw [Fintype.card_fin, sq_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · left
      rw [map_one] at he
      exact Subtype.ext he.symm
    · right
      rw [map_neg,map_one] at he
      exact Subtype.ext he.symm
  · rintro (rfl|rfl) z
    · exact one_smul _ z
    · change (-(1 : GL (Fin 2) ℝ)) • z = z
      rw [UpperHalfPlane.neg_smul, one_smul]

theorem projective_two {G : Type} [Group G] (f : G →* SL(2,ℝ))
    (hi : Function.Injective f) (hn : ∃ y, f y = -1) :
    Nat.card (projective f).ker = 2 := by
  obtain ⟨y,hy⟩ := hn
  have hk : y ∈ (projective f).ker := by
    apply MonoidHom.mem_ker.mpr
    ext z : 1
    exact (acts_trivially (f y)).mpr (.inr hy) z
  have hne : y ≠ 1 := by
    intro h
    rw [h,map_one] at hy
    have he := congrArg (fun A : SL(2,ℝ) => A 0 0) hy
    norm_num at he
  rw [Nat.card_eq_two_iff' 1]
  refine ⟨⟨y,hk⟩, fun h => hne (congrArg Subtype.val h), ?_⟩
  intro x hx
  have he : ∀ z : ℍ, f x.val • z = z :=
    fun z => DFunLike.congr_fun (MonoidHom.mem_ker.mp x.prop) z
  rcases (acts_trivially _).mp he with h | h
  · exact (hx (Subtype.ext (hi (h.trans (map_one f).symm)))).elim
  · exact Subtype.ext (hi (h.trans hy.symm))

end Density
