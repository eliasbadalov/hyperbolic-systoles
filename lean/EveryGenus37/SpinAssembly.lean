import EveryGenus37.SpinDeck
import EveryGenus37.SpinAtlas

open Set Density MeasureTheory Manifold
open scoped MatrixGroups Manifold ContDiff UpperHalfPlane
namespace EveryGenus37
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] [MeasurableSpace M]

theorem lift_of_roots (P : Background M)
    (hr : Spin.HasRoots (fun b => (P.patch b).chart))
    (u : M → ℝ) (F : ℍ → M) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hc : IsCoveringMap F) (ht : P.PullsBack u F) : LiftedDeck F := by
  obtain ⟨D⟩ := Spin.differential hr hf ht
  exact D.lifted hc

variable [ConnectedSpace M] [T2Space M] [CompactSpace M] [BorelSpace M]

theorem sewing_of_roots {g : ℕ} {L : ℝ} (hL : 0 < L)
    (P : Background M) (hP : P.Canonical)
    (hK : -(∫ x, P.K x ∂P.area) = 4*Real.pi*((g:ℝ)-1))
    (hr : Spin.HasRoots (fun b => (P.patch b).chart))
    {D : Slit.Edges (@id M)}
    (comparison : ∀ (u : M → ℝ) (F : C(ℍ,M)), (∀ x, 0 ≤ u x) →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F → P.PullsBack u F → Slit.LocalBudget D F)
    (loops : ∀ n, Slit.Contracts D L n) : ∃ Z : Surface g, L ≤ sys Z :=
  metric_sewing hL P hP hK (fun u F hf hc _ => lift_of_roots P hr u F hf hc)
    comparison loops

end EveryGenus37
