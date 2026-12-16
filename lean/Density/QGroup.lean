import Density.QPlaces
import Density.SmallCover

open NumberField Module MeasureTheory
open scoped NumberField MatrixGroups UpperHalfPlane
noncomputable section
namespace Density.Quat

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {σ : E →+* ℂ} {a b : 𝓞 E}

def Signature.group (s : Signature σ a b) (K : Set ℍ) (hc : IsCompact K)
    (horb : ∀ z : ℍ, ∃ x, s.action x • z ∈ K) : FullGroup σ where
  Q := rational a b
  division := s.div
  algebra := inferInstanceAs (Algebra E (Q (a:E) (b:E)))
  dimension := QuaternionAlgebra.finrank_eq_four _ _ _
  units := orderUnits a b
  split := s.action.comp (identify a b).symm.toMonoidHom
  minus := by
    refine ⟨identify a b (minus a b),?_⟩
    change s.action ((identify a b).symm _) = _
    rw [MulEquiv.symm_apply_apply]
    exact rep_minus _ s.eqn
  tr y := 2*((identify a b).symm y).val.re
  characteristic y := by
    obtain ⟨x,rfl⟩ := (identify a b).surjective y
    rw [MulEquiv.symm_apply_apply]
    exact order_char x
  splitTrace y := s.trace ((identify a b).symm y)
  definite y := s.bound ((identify a b).symm y)
  compact_cover := by
    refine ⟨K, hc, fun z => ?_⟩
    obtain ⟨x,hx⟩ := horb z
    refine ⟨identify a b x,?_⟩
    change s.action ((identify a b).symm _) • z ∈ K
    rwa [MulEquiv.symm_apply_apply]

theorem Signature.control_of_region (s : Signature σ a b) (K : Set ℍ) (hc : IsCompact K)
    (horb : ∀ z : ℍ, ∃ x, s.action x • z ∈ K)
    (hb : (volume K).toReal ≤ (2:ℝ)^(coverBits * finrank ℚ E)) :
    AreaControl (s.group K hc horb) := by
  apply SmallCover.control
  refine ⟨K,hc,fun z => ?_,hb⟩
  obtain ⟨x,hx⟩ := horb z
  refine ⟨identify a b x,?_⟩
  change s.action ((identify a b).symm _) • z ∈ K
  rwa [MulEquiv.symm_apply_apply]

omit [NumberField E] in
theorem Signature.reduction (s : Signature σ a b) (K : Set ℍ) (hc : IsCompact K)
    (horb : ∀ z : ℍ, ∃ x, s.action x • z ∈ K)
    (I : Ideal (𝓞 E)) {u v : 𝓞 E ⧸ I^2}
    (h : u^2 - Ideal.Quotient.mk _ a*v^2 = Ideal.Quotient.mk _ b) :
    let o := s.group K hc horb
    ∃ f : o.units →* SL(2,𝓞 E ⧸ I^2),
      ∀ y : o.units, Ideal.Quotient.mk _ (o.tr y) = Matrix.trace (f y).val := by
  let f := Ideal.Quotient.mk (I^2)
  exact ⟨(rep f h).comp (identify a b).symm.toMonoidHom,fun y =>
    (rep_trace f h ((identify a b).symm y)).symm⟩

theorem Signature.group_data (s : Signature σ a b) (K : Set ℍ) (hc : IsCompact K)
    (horb : ∀ z : ℍ, ∃ x, s.action x • z ∈ K)
    (hb : (volume K).toReal ≤ (2:ℝ)^(coverBits * finrank ℚ E))
    (I : Ideal (𝓞 E)) {u v : 𝓞 E ⧸ I^2}
    (h : u^2 - Ideal.Quotient.mk _ a*v^2 = Ideal.Quotient.mk _ b) :
    let o := s.group K hc horb
    SmallCover o ∧ ∃ f : o.units →* SL(2,𝓞 E ⧸ I^2),
      ∀ y : o.units, Ideal.Quotient.mk _ (o.tr y) = Matrix.trace (f y).val := by
  constructor
  · refine ⟨K,hc,fun z => ?_,hb⟩
    obtain ⟨x,hx⟩ := horb z
    refine ⟨identify a b x,?_⟩
    change s.action ((identify a b).symm _) • z ∈ K
    rwa [MulEquiv.symm_apply_apply]
  · exact s.reduction K hc horb I h

end Density.Quat
