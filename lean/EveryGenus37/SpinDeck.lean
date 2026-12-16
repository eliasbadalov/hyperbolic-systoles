import EveryGenus37.SpinProjective
import EveryGenus37.SpinLift

open Set Topology Filter SystolicGrowth.Sewn
open scoped UpperHalfPlane MatrixGroups
namespace EveryGenus37.Spin.Differential

variable {M ι : Type} {F : ℍ → M} (P : Differential F ι)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem derivative_action (σ : ℂ ≃+* ℂ)
    (hs : ∀ i z, F z ∈ P.region i → ∀ v, P.T i z v = σ v * P.T i z 1)
    (A : SL(2,ℝ)) (h : Deck F A) (i : ι) (z : ℍ) (hi : F z ∈ P.region i) :
    P.T i (A • z) 1 = σ (halfPlaneSpinDenominator A z) ^ 2 * P.T i z 1 := by
  have hj : F (A • z) ∈ P.region i := by rwa [h z]
  let r (x : ℂ) := P.read i (F (UpperHalfPlane.ofComplex x))
  have hr : HasFDerivAt r (P.T i (A • z)) (gluingDeckComplex A z) := by
    rw [gluingDeckComplex_coe]
    exact P.deriv _ _ hj
  have he : r ∘ gluingDeckComplex A =ᶠ[𝓝 (z:ℂ)] r := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    let x : ℍ := ⟨w,hw⟩
    change P.read i (F (UpperHalfPlane.ofComplex (gluingDeckComplex A x))) =
      P.read i (F (UpperHalfPlane.ofComplex (x:ℂ)))
    rw [gluingDeckComplex_coe,UpperHalfPlane.ofComplex_apply,UpperHalfPlane.ofComplex_apply,h x]
  have heq := ((hr.comp (z:ℂ) (gluingDeckComplex_hasFDerivAt_equiv A z.im_pos)).congr_of_eventuallyEq
    he.symm).unique (P.deriv i z hi)
  have hv : P.T i (A • z) ((1 / halfPlaneSpinDenominator A z ^ 2) * 1) = P.T i z 1 :=
    DFunLike.congr_fun heq 1
  rw [mul_one,hs _ _ hj,map_div₀,map_one,map_pow,one_div] at hv
  rw [← hv,mul_inv_cancel_left₀ (pow_ne_zero _ ((map_ne_zero σ).mpr (halfPlaneSpinDenominator_ne_zero _ _)))]

variable [TopologicalSpace M]
include P

theorem lifted (cov : IsCoveringMap F) : LiftedDeck F := by
  obtain ⟨σ,hσ,hs⟩ := P.orientation
  refine deck_lift cov (P.transitive cov) P.data σ hσ ?_ ?_ (P.derivative_action σ hs)
  · intro A h i z hz
    change F (A • z) ∈ P.region i
    rwa [h z]
  · intro A h i j z _ _
    change P.c i j (F (A • z)) = _
    exact congrArg (P.c i j) (h z)

end EveryGenus37.Spin.Differential
