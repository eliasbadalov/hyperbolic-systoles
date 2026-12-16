/- The quotient model and marking are adapted from SystolicGrowth,
   Core/SystolicCore.lean (Apache-2.0). Connectedness is explicit here.
   No theorem from that project is assumed. -/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.GroupTheory.PresentedGroup

open scoped MatrixGroups UpperHalfPlane commutatorElement
namespace Density

abbrev Handle (g : ℕ) := Fin g × Bool

def relator (g : ℕ) : FreeGroup (Handle g) :=
  (List.ofFn fun i : Fin g =>
    ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

abbrev SurfaceGroup (g : ℕ) := PresentedGroup ({relator g} : Set _)

/-- The uniformization model. The standard Poincaré plane ℍ has curvature −1.
The SL₂(ℝ) action is orientation preserving. The quotient is closed, with
no elliptic stabilizers or ineffective central element. Its deck group is
marked by the genus-g fundamental group. -/
structure Surface (g : ℕ) where
  Γ : Subgroup SL(2, ℝ)
  discrete : IsDiscrete (Γ : Set SL(2, ℝ))
  free : ∀ γ : Γ, ∀ z : ℍ, γ • z = z → γ = 1
  compact : IsCompact (Set.univ : Set (MulAction.orbitRel.Quotient Γ ℍ))
  connected : ConnectedSpace (MulAction.orbitRel.Quotient Γ ℍ)
  marking : Γ ≃* SurfaceGroup g

/-- The infimum over all lifts and all nonidentity deck transformations. -/
def displacements {g : ℕ} (X : Surface g) : Set ℝ :=
  {t | ∃ γ : X.Γ, γ ≠ 1 ∧ ∃ z : ℍ, t = dist z (γ • z)}

noncomputable def sys {g : ℕ} (X : Surface g) : ℝ := sInf (displacements X)

/-- Split, opening theorem. The integer index must equal the actual
genus of the witnessing surface. Real.log is the natural logarithm. -/
def DensityTheorem : Prop :=
  Set.Infinite {m : ℤ | ∃ g : ℕ, m = (g : ℤ) ∧ 2 ≤ g ∧
    ∃ X : Surface g, sys X > ((4 : ℝ) / 3 + 1 / 400000) * Real.log (g : ℝ)}

end Density
