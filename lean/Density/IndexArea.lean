import Density.Statement
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.GroupTheory.Index

open MeasureTheory Matrix
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
noncomputable section
namespace Density

variable {G P : Type} [Group G] [Group P]

theorem sum_cosets (H : Subgroup G) (F : G → ℝ≥0∞) :
    ∑' g, F g = ∑' q : G ⧸ H, ∑' h : H, F (q.out * h.val) := by
  let f : (G ⧸ H) × H → G := fun p => p.1.out * p.2.val
  have hf (p : (G ⧸ H) × H) : (QuotientGroup.mk (f p) : G ⧸ H) = p.1 :=
    (QuotientGroup.mk_mul_of_mem _ p.2.prop).trans (QuotientGroup.out_eq' _)
  have hi : Function.Injective f := by
    rintro ⟨x,h⟩ ⟨y,k⟩ he
    have hxy : x = y := (hf (x,h)).symm.trans
      ((congrArg (fun g : G => (QuotientGroup.mk g : G ⧸ H)) he).trans (hf (y,k)))
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  have hs : Function.Surjective f := by
    intro g
    let q : G ⧸ H := QuotientGroup.mk g
    have h : q.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    exact ⟨(q,⟨_,h⟩),mul_inv_cancel_left _ _⟩
  rw [← (Equiv.ofBijective f ⟨hi,hs⟩).tsum_eq F, ENNReal.tsum_prod']
  rfl

theorem sum_over_hom (φ : G →* P) (hφ : Function.Surjective φ)
    [Finite φ.ker] (F : P → ℝ≥0∞) :
    ∑' g, F (φ g) = Nat.card φ.ker * ∑' p, F p := by
  let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  let _ := Fintype.ofFinite φ.ker
  rw [sum_cosets φ.ker, ← e.toEquiv.tsum_eq F, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  have he : φ q.out = e q := by
    change e (QuotientGroup.mk q.out) = e q
    rw [QuotientGroup.out_eq']
  simp only [map_mul, MonoidHom.mem_ker.mp (Subtype.prop _), mul_one, he,
    tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  rfl

local instance slInvariant : SMulInvariantMeasure SL(2,ℝ) ℍ volume where
  measure_preimage_smul g _ hs :=
    SMulInvariantMeasure.measure_preimage_smul (SpecialLinearGroup.toGL g) hs

/-- The effective action of the full norm-one group. -/
def projective (f : G →* SL(2,ℝ)) := (MulAction.toPermHom SL(2,ℝ) ℍ).comp f

variable (f : G →* SL(2,ℝ))

theorem full_area [Countable G] (hk : Nat.card (projective f).ker = 2)
    {F : Set ℍ} (hf : IsFundamentalDomain (projective f).range F volume) (A : Set ℍ) :
    ∑' g, volume (A ∩ f g • F) = 2 * volume A := by
  let π := projective f
  let : Countable π.range := Function.Surjective.countable π.rangeRestrict_surjective
  let : Finite π.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact Nat.finite_of_card_ne_zero (by rw [show Nat.card π.ker = 2 from hk]; decide)
  let : MeasurableConstSMul π.range ℍ := ⟨by
    intro p
    obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective p
    exact measurable_const_smul (f g)⟩
  let : SMulInvariantMeasure π.range ℍ volume := ⟨by
    intro p s hs
    obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective p
    exact SMulInvariantMeasure.measure_preimage_smul (f g) hs⟩
  have he := sum_over_hom π.rangeRestrict π.rangeRestrict_surjective
    (fun r => volume (A ∩ r • F))
  rw [MonoidHom.ker_rangeRestrict, show Nat.card π.ker = 2 from hk, Nat.cast_ofNat,
    ← hf.measure_eq_tsum'] at he
  exact he

theorem area_index [Countable G] (hi : Function.Injective f)
    (hk : Nat.card (projective f).ker = 2) {F : Set ℍ}
    (hf : IsFundamentalDomain (projective f).range F volume)
    (H : Subgroup G) [H.FiniteIndex] {A : Set ℍ}
    (ha : IsFundamentalDomain (H.map f) A volume) :
    2 * volume A = H.index * volume F := by
  let e := H.equivMapOfInjective f hi
  let : Countable (H.map f) := Function.Surjective.countable e.surjective
  let _ := Fintype.ofFinite (G ⧸ H)
  have hq (q : G ⧸ H) : ∑' h : H, volume (A ∩ f (q.out * h.val)⁻¹ • F) = volume F := by
    let T := f q.out⁻¹ • F
    have he := ha.measure_eq_tsum T
    rw [← e.toEquiv.tsum_eq, ← (Equiv.inv H).tsum_eq] at he
    have ht : volume T = volume F := measure_smul volume _ _
    rw [← ht, he]
    refine tsum_congr fun h => ?_
    change volume (A ∩ f (q.out * h.val)⁻¹ • F) =
      volume (f h.val⁻¹ • (f q.out⁻¹ • F) ∩ A)
    rw [_root_.mul_inv_rev,map_mul,mul_smul,Set.inter_comm]
  rw [← full_area f hk hf, ← (Equiv.inv G).tsum_eq, sum_cosets H]
  change ∑' q : G ⧸ H, ∑' h : H, volume (A ∩ f (q.out * h.val)⁻¹ • F) = _
  simp only [hq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Subgroup.index, Nat.card_eq_fintype_card]

end Density
