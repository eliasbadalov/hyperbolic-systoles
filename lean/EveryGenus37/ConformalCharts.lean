import EveryGenus37.ConformalChange
import EveryGenus37.ConformalAtlas

/-! Data on the actual undistorted donor disks and the squared disk
developments. The smaller tip disks do not meet other charts. -/
open Metric Set
namespace EveryGenus37.Conformal

structure Charts (M : Type) [TopologicalSpace M] (ι : Type) where
  chart : ι → OpenPartialHomeomorph M ℂ
  order : ι → ℕ
  radius : ι → ℝ
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  orders : ∀ i, order i = 1 ∨ order i = 2
  small : ∀ i, 0 < radius i ∧ radius i < 1
  target : ∀ i, (chart i).target = ball 0 (radius i)
  away : ∀ i j, i ≠ j → ∀ z, z ∈ ((chart i).symm.trans (chart j)).source →
    order i = 2 → radius i / 2 < ‖z‖
  transition : ∀ i j, i ≠ j → ∀ z, z ∈ ((chart i).symm.trans (chart j)).source →
    let g := (chart i).symm.trans (chart j)
    DifferentiableAt ℂ g z ∧ ‖deriv g z‖ * density (order j) (g z) = density (order i) z

end EveryGenus37.Conformal
