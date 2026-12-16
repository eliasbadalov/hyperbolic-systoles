/- Adapted locally from SystolicGrowth, Core/Reduction.lean.
   Imports, namespace, scope and Lean 4.35 compatibility edited for TransferLean. -/
module
public import Transfer.Sew.SystolicCore
@[expose] public section
namespace SystolicGrowth.Sewn
noncomputable def targetSystole (C : ℝ) (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) * Real.log g - 2 * Real.log (Real.log g) - C
end SystolicGrowth.Sewn
