/- Adapted locally from SystolicGrowth, Geometry/HyperbolicParameters.lean.
   Imports, namespace, scope and Lean 4.35 compatibility edited for TransferLean. -/
module

public import Transfer.Sew.HyperbolicArea
public import Transfer.Sew.Reduction
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Filter Set UpperHalfPlane
open scoped MatrixGroups Pointwise Topology UpperHalfPlane

namespace SystolicGrowth.Sewn

/-! ## Parameters for geometric gluing

These estimates justify the radius choices in the chain-gluing construction.
-/

/-- For a nonnegative argument, `arsinh x` is at most `log (2x + 1)`.
This elementary estimate makes the `2 log log g` loss explicit. -/
theorem arsinh_le_log_two_mul_add_one {x : ℝ} (hx : 0 ≤ x) :
    Real.arsinh x ≤ Real.log (2 * x + 1) := by
  have hsqrt : Real.sqrt (1 + x ^ 2) ≤ x + 1 := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  rw [Real.arsinh]
  apply Real.log_le_log
  · have hsqrt_one : 1 ≤ Real.sqrt (1 + x ^ 2) := by
      exact (Real.le_sqrt (x := 1) (y := 1 + x ^ 2)
        (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg x])
    linarith
  · linarith

/-- Radius of the circles removed in the chain-gluing construction. -/
noncomputable def gluingRadius (C : ℝ) (g : ℕ) : ℝ :=
  Real.arsinh (2 * targetSystole C g / (2 * Real.pi))

/-- Distance an essential same-seam excursion must travel into a component. -/
noncomputable def gluingDepth (C : ℝ) (g : ℕ) : ℝ :=
  targetSystole C g / 2

/-- Radius on which the disk used for gluing must embed. -/
noncomputable def gluingEmbeddedRadius (C : ℝ) (g : ℕ) : ℝ :=
  gluingRadius C g + gluingDepth C g

/-- The chosen seam circle has twice the target length. -/
theorem two_pi_mul_sinh_gluingRadius (C : ℝ) (g : ℕ) :
    2 * Real.pi * Real.sinh (gluingRadius C g) = 2 * targetSystole C g := by
  rw [gluingRadius, Real.sinh_arsinh]
  field_simp [Real.pi_ne_zero]

end SystolicGrowth.Sewn
