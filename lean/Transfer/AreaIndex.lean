import Density.SmallCover
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open MeasureTheory Density
open scoped MatrixGroups UpperHalfPlane Pointwise ENNReal
namespace Transfer

attribute [local instance] Density.slInvariant

/-- Reindex by a left transversal with a specified inverse formula. -/
noncomputable def cosets {G : Type*} [Group G] (H : Subgroup G) : (G ⧸ H) × H ≃ G where
  toFun u := u.1.out * u.2.val
  invFun x := (QuotientGroup.mk x, ⟨_,QuotientGroup.eq.mp (Quotient.out_eq' (QuotientGroup.mk x))⟩)
  left_inv := by
    rintro ⟨u,h⟩
    have he : QuotientGroup.mk (u.out * h.val) = u := by
      exact (QuotientGroup.mk_mul_of_mem u.out h.property).trans (Quotient.out_eq' u)
    simp only [he, inv_mul_cancel_left, Subtype.coe_eta]
  right_inv := by
    intro x
    exact mul_inv_cancel_left _ _

/-- Exact change of area for a subgroup, with no normality assumption. -/
theorem area_index {Γ : Subgroup SL(2,ℝ)} [Countable Γ]
    (H : Subgroup Γ) [H.FiniteIndex] {F E : Set ℍ}
    (hf : IsFundamentalDomain Γ F volume)
    (he : IsFundamentalDomain (H.map Γ.subtype) E volume) :
    volume E = H.index * volume F := by
  let e := H.equivMapOfInjective Γ.subtype Γ.subtype_injective
  let : Countable (H.map Γ.subtype) := Function.Surjective.countable e.surjective
  let := Fintype.ofFinite (Γ ⧸ H)
  rw [hf.measure_eq_tsum E,← (cosets H).tsum_eq (fun g : Γ => volume (g • E ∩ F)),
    ENNReal.tsum_prod']
  have step (q : Γ ⧸ H) :
      (∑' h : H, volume (cosets H (q,h) • E ∩ F)) = volume F := by
    conv_rhs => rw [← measure_smul volume q.out⁻¹ F,he.measure_eq_tsum']
    rw [← e.toEquiv.tsum_eq]
    apply tsum_congr
    intro h
    change volume ((q.out * h.val) • E ∩ F) = volume (q.out⁻¹ • F ∩ h.val • E)
    rw [← measure_smul volume q.out⁻¹ ((q.out * h.val) • E ∩ F),
      Set.smul_set_inter,mul_smul,inv_smul_smul,Set.inter_comm]
  simp only [step,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Subgroup.index,Nat.card_eq_fintype_card]

end Transfer
