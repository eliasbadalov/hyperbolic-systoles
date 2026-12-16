import Density.AreaMarking
import Mathlib.Topology.Covering.Basic

/-! A finite measurable section of a covering with prescribed local
area formula. This gives an exact fundamental domain in the plane. -/
open Set MeasureTheory Density
open scoped MatrixGroups UpperHalfPlane
namespace EveryGenus37
variable {M : Type} [TopologicalSpace M] [MeasurableSpace M]

def LocalArea (F : ℍ → M) (μ : Measure M) : Prop :=
  ∀ b : M, ∃ U : Set M, IsOpen U ∧ b ∈ U ∧
    ∀ S : Set M, MeasurableSet S → S ⊆ U →
      ∃ D : Set ℍ, MeasurableSet D ∧ BijOn F D S ∧ volume D = μ S

theorem LocalArea.global [OpensMeasurableSpace M] [CompactSpace M]
    {F : ℍ → M} {μ : Measure M} (h : LocalArea F μ) :
    ∃ D : Set ℍ, MeasurableSet D ∧ BijOn F D univ ∧ volume D = μ univ := by
  classical
  choose U op mem lift using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op
    (fun b _ => mem_iUnion.mpr ⟨b,mem b⟩)
  suffices h' : ∀ t : Finset M, ∀ S : Set M, MeasurableSet S → S ⊆ ⋃ b ∈ t, U b →
      ∃ D : Set ℍ, MeasurableSet D ∧ BijOn F D S ∧ volume D = μ S from
    h' s univ MeasurableSet.univ hs
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro S _ hs
    have he : S = ∅ := by simpa using hs
    subst S
    exact ⟨∅,MeasurableSet.empty,bijOn_empty _,by simp⟩
  | @insert b t _ ih =>
    intro S hS hc
    rw [Finset.set_biUnion_insert] at hc
    obtain ⟨A,hA,hFA,mA⟩ := lift b (S ∩ U b)
      (hS.inter (op b).measurableSet) inter_subset_right
    obtain ⟨B,hB,hFB,mB⟩ := ih (S \ U b) (hS.diff (op b).measurableSet)
      (fun x hx => (hc hx.1).resolve_left hx.2)
    have dd : Disjoint (S ∩ U b) (S \ U b) := disjoint_left.mpr fun _ x y => y.2 x.2
    have d : Disjoint A B := disjoint_left.mpr fun _ x y =>
      disjoint_left.mp dd (hFA.mapsTo x) (hFB.mapsTo y)
    have he : (S ∩ U b) ∪ (S \ U b) = S := by ext; simp
    refine ⟨A ∪ B,hA.union hB,?_,?_⟩
    · conv_rhs => rw [← he]
      refine hFA.union hFB ((injOn_union d).mpr ⟨hFA.injOn,hFB.injOn,?_⟩)
      intro x hx y hy hxy
      exact disjoint_left.mp dd (hFA.mapsTo hx) (hxy.symm ▸ hFB.mapsTo hy)
    · rw [measure_union d hB,mA,mB,← measure_union dd (hS.diff (op b).measurableSet),he]

theorem local_fundamental [OpensMeasurableSpace M] [CompactSpace M]
    {F : ℍ → M} {μ : Measure M} (h : LocalArea F μ) (Γ : Subgroup SL(2,ℝ))
    (hdeck : ∀ γ : Γ, ∀ x : ℍ, F (γ • x) = F x)
    (hfull : ∀ x y, F x = F y → ∃ γ : Γ, γ • x = y)
    (hfree : ∀ γ : Γ, ∀ x : ℍ, γ • x = x → γ = 1) :
    ∃ D : Set ℍ, IsFundamentalDomain Γ D volume ∧ volume D = μ univ := by
  obtain ⟨D,hD,hF,m⟩ := h.global
  refine ⟨D,IsFundamentalDomain.mk' hD.nullMeasurableSet ?_,m⟩
  intro x
  obtain ⟨y,hy,he⟩ := hF.surjOn (mem_univ (F x))
  obtain ⟨γ,hγ⟩ := hfull x y he.symm
  refine ⟨γ,by change γ • x ∈ D; rwa [hγ],?_⟩
  intro δ hδ
  have eq := hF.injOn hδ hy ((hdeck δ x).trans he.symm)
  apply inv_mul_eq_one.mp
  apply hfree _ x
  rw [mul_smul,hγ,← eq,inv_smul_smul]

omit [MeasurableSpace M] in
theorem compact_from_cover [CompactSpace M] {F : ℍ → M}
    (hc : IsCoveringMap F) (hs : Function.Surjective F) (Γ : Subgroup SL(2,ℝ))
    (hfull : ∀ x y, F x = F y → ∃ γ : Γ, γ • x = y) :
    IsCompact (univ : Set (MulAction.orbitRel.Quotient Γ ℍ)) := by
  let p : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk _
  let f := p ∘ Function.surjInv hs
  have eq : f ∘ F = p := by
    funext x
    apply Quotient.sound
    exact hfull x _ (Function.surjInv_eq hs (F x)).symm
  have hf : Continuous f := (hc.isQuotientMap hs).continuous_iff.mpr
    (by rw [eq]; exact continuous_quotient_mk')
  have surj : Function.Surjective f := fun y => by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep y
    exact ⟨F x,congrFun eq x⟩
  simpa only [image_univ,surj.range_eq] using isCompact_univ.image hf

end EveryGenus37
