import EveryGenus37.BanksPiece
import EveryGenus37.ConformalDisk

/-! Sector interfaces for the length and metric calculations. Half
disks and quadrants include their boundary axes inside the open disk. -/

open Set Metric Density
open scoped UpperHalfPlane

namespace EveryGenus37.Banks
open Slit Conformal

def semi (R : ℝ) (upper : Bool) : Set ℂ :=
  {z | z ∈ ball (0 : ℂ) R ∧ if upper then 0 ≤ z.im else z.im ≤ 0}

def quadrant (R : ℝ) (upper east : Bool) : Set ℂ :=
  {z | z ∈ semi R upper ∧ if east then 0 ≤ z.re else z.re ≤ 0}

def Develops {p : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p}
    {a : ι → Frames} {L : ℝ} (proj : C(Sheet X a L, Z))
    (e : OpenPartialHomeomorph Z ℂ) (T : Set ℂ) (w : Frames) (t : ℝ) (b : Bool)
    (m : ℕ) : Prop :=
  ∃ f : C(T, Sheet X a L), (∀ z, proj (f z) = e.symm z.val) ∧
    ∀ z, (f z).val.1 = diskPoint w t b (z.val ^ m)

end EveryGenus37.Banks
