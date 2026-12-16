/- Adapted from SystolicGrowth Core/SystolicCore.lean (Apache-2.0).
Pass the action through an arbitrary representation into SL₂(ℝ). -/
import Density.Statement
import Mathlib.GroupTheory.CosetCover

open scoped MatrixGroups UpperHalfPlane Pointwise
namespace Density

/-- A compact set meeting every orbit gives a compact orbit-space quotient. -/
theorem isCompact_orbitRel_quotient_of_compact_cover
    {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    (K : Set X) (hK : IsCompact K) (hcover : ∀ x : X, ∃ g : G, g • x ∈ K) :
    IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient G X)) := by
  let := MulAction.orbitRel G X
  have himage : Quotient.mk' '' K =
      (Set.univ : Set (MulAction.orbitRel.Quotient G X)) := by
    apply Set.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn'
    rename_i x
    obtain ⟨g, hg⟩ := hcover x
    refine ⟨g • x, hg, ?_⟩
    apply Quotient.sound
    exact ⟨g, rfl⟩
  rw [← himage]
  exact hK.image continuous_quotient_mk'


theorem compact_subgroup_image {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (f : G →* SL(2,ℝ)) (K : Set ℍ) (hK : IsCompact K)
    (cover : ∀ x : ℍ, ∃ g : G, f g • x ∈ K) :
    IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient (H.map f) ℍ)) := by
  obtain ⟨t, -, ht⟩ :=
    Subgroup.exists_leftTransversal_of_FiniteIndex (D := H) (H := ⊤) le_top
  let C := ⋃ r ∈ t, (fun z : ℍ => (f r)⁻¹ • z) '' K
  have hC : IsCompact C :=
    t.isCompact_biUnion fun r _ => hK.image (continuous_const_smul (f r)⁻¹)
  apply isCompact_orbitRel_quotient_of_compact_cover C hC
  intro x
  obtain ⟨g,hg⟩ := cover x
  have he : g ∈ ⋃ r ∈ t, (r:G) • (H : Set G) := by rw [ht]; exact Subgroup.mem_top g
  obtain ⟨r,hr,h,hh,heq⟩ : ∃ r ∈ t, ∃ h ∈ H, (r:G)*h = g := by simpa using! he
  refine ⟨⟨f h, h, hh, rfl⟩, ?_⟩
  simp only [C, Set.mem_iUnion]
  refine ⟨r, hr, f g • x, hg, ?_⟩
  change (f r)⁻¹ • (f g • x) = f h • x
  rw [← heq, map_mul, mul_smul, inv_smul_smul]

end Density
