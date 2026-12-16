/- Adapted locally from SystolicGrowth, Geometry/GluingCenterParameters.lean.
   Imports, namespace, scope and Lean 4.35 compatibility edited for TransferLean. -/
module

public import Transfer.Sew.HyperbolicParameters

@[expose] public section

open Filter Set UpperHalfPlane
open scoped MatrixGroups Pointwise Topology UpperHalfPlane

namespace SystolicGrowth.Sewn

/-! ## Separation parameters for chain gluing

An internal component of a chain needs two centers.  Their outer gluing
collars need not be disjoint: it suffices that the inner disk at either center
miss the other center's outer collar.  This file isolates the corresponding
radius and its asymptotic scale.
-/

/-- The center separation needed to keep an inner gluing disk out of the
other center's outer collar. -/
noncomputable def gluingSeparationRadius (C : ℝ) (g : ℕ) : ℝ :=
  2 * gluingRadius C g + gluingDepth C g

/-- The separation radius is one inner radius plus one outer collar radius. -/
theorem gluingSeparationRadius_eq_radius_add_embeddedRadius (C : ℝ) (g : ℕ) :
    gluingSeparationRadius C g =
      gluingRadius C g + gluingEmbeddedRadius C g := by
  simp only [gluingSeparationRadius, gluingEmbeddedRadius]
  ring

end SystolicGrowth.Sewn
