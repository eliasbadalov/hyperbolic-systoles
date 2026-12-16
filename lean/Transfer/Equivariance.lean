import Transfer.Track
import Mathlib.Topology.Covering.Basic

open SystolicGrowth.Sewn
open scoped UpperHalfPlane
namespace Transfer

variable {g : ℕ} (X : ClosedHyperbolicSurface g)
    {M G : Type*} [TopologicalSpace M] [Group G]
    (ρ : G → M → M) (F : M → ℍ)

theorem cancel_action (z : ℍ) {a b : X.deckGroup} (h : a • z = b • z) :
    a = b := by
  have h' : b⁻¹ * a = 1 := X.free _ z (by rw [mul_smul,h,inv_smul_smul])
  exact inv_mul_eq_one.mp h' |>.symm

theorem equivariant [PreconnectedSpace M] (x : M)
    (hc : IsCoveringMap (project X))
    (h₁ : ∀ y, ρ 1 y = y) (hm : ∀ a b y, ρ (a*b) y = ρ a (ρ b y))
    (hr : ∀ a, Continuous (ρ a)) (hf : Continuous F)
    (he : ∀ a y, project X (F (ρ a y)) = project X (F y)) :
    ∃ f : G →* X.deckGroup, ∀ a y, F (ρ a y) = f a • F y := by
  choose k hk using fun a => MulAction.mem_orbit_iff.mp
    (MulAction.orbitRel_apply.mp (Quotient.exact (he a x)))
  have h (a : G) : F ∘ ρ a = fun y => k a • F y := by
    apply hc.eq_of_comp_eq (hf.comp (hr a)) (hf.const_smul _) _ x (hk a).symm
    funext y
    exact (he a y).trans (project_smul X _ _).symm
  have hall (a : G) (y : M) : F (ρ a y) = k a • F y := congrFun (h a) y
  refine ⟨{ toFun := k, map_one' := ?_, map_mul' := ?_ },hall⟩
  · apply cancel_action X (F x)
    rw [← hall,h₁,one_smul]
  · intro a b
    apply cancel_action X (F x)
    rw [← hall,hm,mul_smul,← hall,← hall]

end Transfer
