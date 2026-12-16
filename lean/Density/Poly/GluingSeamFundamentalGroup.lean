/- Adapted for DensityLean from SystolicGrowth, Geometry/GluingSeamFundamentalGroup.lean.
   Local imports and compatibility edits. The quotient is unmarked throughout. -/
module

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
-/
public import Density.Poly.GluingPolarCollar
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# The based fundamental group of an actual seam neighborhood

The native radial homotopy fixes the included circle, so the induced
retraction and inclusion are inverse based group maps, without a change of
basepoint. Mathlib's real exponential quotient covering identifies the
circle group with the opposite of `Multiplicative ℤ`; its positive one-turn
loop maps to the positive generator. The native generator is the original
outgoing polar boundary, and the identified incoming boundary has inverse
angular coordinate. No surface genus or van Kampen conclusion is assumed.
-/

open Set
open scoped ContinuousMap unitInterval

namespace SystolicGrowth

noncomputable section

def Internal.GluingSeamFundamentalGroupHelpers.circleDeckIntegerEquiv : AddSubgroup.zmultiples (2 * Real.pi) ≃+ ℤ :=
  (AddEquiv.ofBijective
    ((zmultiplesHom ℝ (2 * Real.pi)).codRestrict _
      (AddSubgroup.zsmul_mem_zmultiples (2 * Real.pi))) (by
        constructor
        · intro m n h
          have h' : (m : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) := by
            have hv := congrArg Subtype.val h
            change m • (2 * Real.pi) = n • (2 * Real.pi) at hv
            simpa only [zsmul_eq_mul] using hv
          have h'' : (m : ℝ) = (n : ℝ) := (mul_left_inj' Real.two_pi_pos.ne').mp h'
          exact_mod_cast h''
        · rintro ⟨x, n, hn⟩
          exact ⟨n, Subtype.ext hn⟩)).symm

/-- The actual exponential covering gives the circle's based fundamental
group its integer marking. The opposite records Mathlib's loop convention. -/
def circleFundamentalGroupEquivIntegers (θ : Circle) :
    FundamentalGroup Circle θ ≃* (Multiplicative ℤ)ᵐᵒᵖ :=
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    ⟨(θ : ℂ).arg, Circle.exp_arg θ⟩).trans
      (MulEquiv.op (AddEquiv.toMultiplicative Internal.GluingSeamFundamentalGroupHelpers.circleDeckIntegerEquiv))

/-- The genuine positively oriented one-turn loop, based at the given angle. -/
def circleOneTurnLoop (θ : Circle) : Path θ θ :=
  ((Path.segment (θ : ℂ).arg ((θ : ℂ).arg + 2 * Real.pi)).map Circle.exp.continuous).cast
    (Circle.exp_arg θ).symm (by rw [Circle.exp_add_two_pi, Circle.exp_arg])

/-- The loop follows the actual angle `arg θ + 2πt`. -/
theorem circleOneTurnLoop_apply (θ : Circle) (t : unitInterval) :
    circleOneTurnLoop θ t = Circle.exp ((θ : ℂ).arg + 2 * Real.pi * (t : ℝ)) := by
  change Circle.exp (AffineMap.lineMap (θ : ℂ).arg
    ((θ : ℂ).arg + 2 * Real.pi) (t : ℝ)) = _
  congr 1
  simp only [AffineMap.lineMap_apply, smul_eq_mul, vsub_eq_sub, vadd_eq_add]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The real lift ends exactly one positive period above its initial point. -/
theorem circleFundamentalGroupEquivIntegers_oneTurn (θ : Circle) :
    circleFundamentalGroupEquivIntegers θ (FundamentalGroup.fromPath ⟦circleOneTurnLoop θ⟧) =
      MulOpposite.op (Multiplicative.ofAdd (1 : ℤ)) := by
  let e : Circle.exp ⁻¹' {θ} := ⟨(θ : ℂ).arg, Circle.exp_arg θ⟩
  let e' : Circle.exp ⁻¹' {θ} :=
    ⟨(θ : ℂ).arg + 2 * Real.pi, by
      change Circle.exp ((θ : ℂ).arg + 2 * Real.pi) = θ
      rw [Circle.exp_add_two_pi, Circle.exp_arg]⟩
  let γ : FundamentalGroup Circle θ := (FundamentalGroup.fromPath ⟦circleOneTurnLoop θ⟧)
  have hmono : Circle.isCoveringMap_exp.monodromy γ.asHom e = e' :=
    Circle.isCoveringMap_exp.monodromy_eq_of_map_eq ⟦Path.segment e.1 e'.1⟧ rfl
  let period : AddSubgroup.zmultiples (2 * Real.pi) :=
    ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩
  have hcover : Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e γ =
      MulOpposite.op (Multiplicative.ofAdd period) := by
    change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite e γ = _
    rw [IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_iff, hmono]
    change (2 * Real.pi) + (θ : ℂ).arg = (θ : ℂ).arg + 2 * Real.pi
    exact add_comm _ _
  have hperiod : Internal.GluingSeamFundamentalGroupHelpers.circleDeckIntegerEquiv period = 1 := by
    apply Internal.GluingSeamFundamentalGroupHelpers.circleDeckIntegerEquiv.symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Subtype.ext
    change 2 * Real.pi = (1 : ℤ) • (2 * Real.pi)
    simp
  change (MulEquiv.op (AddEquiv.toMultiplicative Internal.GluingSeamFundamentalGroupHelpers.circleDeckIntegerEquiv))
    (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e γ) = _
  rw [hcover]
  change MulOpposite.op (Multiplicative.ofAdd (Internal.GluingSeamFundamentalGroupHelpers.circleDeckIntegerEquiv period)) = _
  rw [hperiod]

/-- The inverse angular parametrization of the positive one-turn based at
`1` is precisely its reverse path. -/
theorem circleOneTurnLoop_one_inverse_eq_symm :
    (circleOneTurnLoop (1 : Circle)).map
        (continuous_inv : Continuous fun z : Circle => z⁻¹) =
      (circleOneTurnLoop 1).symm.cast (by simp) (by simp) := by
  apply Path.ext
  funext t
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.symm_apply]
  rw [circleOneTurnLoop_apply, circleOneTurnLoop_apply]
  have harg : ((1 : Circle) : ℂ).arg = 0 := by norm_num
  rw [harg, zero_add]
  rw [unitInterval.coe_symm_eq t]
  rw [← Circle.exp_neg]
  rw [show 2 * Real.pi * (1 - (t : ℝ)) = -(2 * Real.pi * (t : ℝ)) + 2 * Real.pi by ring,
    zero_add, Circle.exp_add_two_pi]

end
end SystolicGrowth
