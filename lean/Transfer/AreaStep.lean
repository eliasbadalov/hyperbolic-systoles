import Transfer.NativeStep
import Transfer.Sew.ExerciseGeometryFoundation

open Filter SystolicGrowth.Sewn
namespace Transfer

theorem sewn_area : MarkedArea := by
  intro g hg X
  exact exercise_covolume_eq_genus_area hg X

/-- The exact integer-quantified goal, with the chain theorem and
the comparison for marked doubles as the two geometric inputs. -/
theorem transfer_of_marked_sewing (chain : PreparedChain)
    (realized : ∀ᶠ g : ℕ in atTop, ∀ {h : ℕ} (X : Density.Surface (h+1))
      (P : TwoPrep g h X), Nonempty (Realization P)) :
    TransferTheorem :=
  upgrade le_rfl (gain_of_marked_doubles sewn_area chain realized)

end Transfer
