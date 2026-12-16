import Transfer.Equivariance
import Mathlib.Analysis.Normed.Module.Connected

open Set SystolicGrowth.Sewn
open scoped UpperHalfPlane
namespace Transfer

theorem avoid (e : ℂ ≃ₜ ℍ) {g : ℕ} (X : ClosedHyperbolicSurface g) (o : ℍ) :
    IsPathConnected {w | project X w ≠ project X o} := by
  let : Countable (SurfaceGroup g) := by
    change Countable (Quotient (QuotientGroup.leftRel
      (Subgroup.normalClosure ({surfaceRelator g} : Set (FreeGroup (SurfaceGenerator g))))))
    infer_instance
  let : Countable X.deckGroup := (Equiv.countable_iff X.marking.toEquiv).mpr inferInstance
  let s := range (fun a : X.deckGroup => e.symm (a • o))
  have he : {w | project X w ≠ project X o} = e.symm ⁻¹' sᶜ := by
    ext w
    change (project X w ≠ project X o) ↔ e.symm w ∉ s
    apply not_congr
    constructor
    · intro h
      obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
      exact ⟨a,congrArg e.symm ha⟩
    · rintro ⟨a,ha⟩
      rw [← e.symm.injective ha,project_smul]
  rw [he,e.symm.isPathConnected_preimage]
  exact (countable_range _).isPathConnected_compl_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; norm_num))

end Transfer
