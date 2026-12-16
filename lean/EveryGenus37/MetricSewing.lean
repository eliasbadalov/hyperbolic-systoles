import EveryGenus37.UniformCover
import EveryGenus37.LocalComparison
import EveryGenus37.MarkSewn

open Set Density MeasureTheory Manifold
open scoped MatrixGroups Manifold ContDiff UpperHalfPlane
namespace EveryGenus37
variable {M : Type} [TopologicalSpace M]

def LiftedDeck (F : ℍ → M) : Prop :=
  ∃ Γ : Subgroup SL(2,ℝ), (∀ γ : Γ, ∀ x : ℍ, F (γ • x) = F x) ∧
    (∀ x y, F x = F y → ∃ γ : Γ, γ • x = y) ∧
    (∀ γ : Γ, ∀ x : ℍ, γ • x = x → γ = 1)

variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] [ConnectedSpace M] [T2Space M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Math.** The metric part of sewing. Inputs are curvature, spin lifting and distance
comparison on the very same compact surface, with the short loop criterion. -/
theorem metric_sewing {g : ℕ} {L : ℝ} (hL : 0 < L)
    (P : Background M) (hP : P.Canonical)
    (hK : -(∫ x, P.K x ∂P.area) = 4*Real.pi*((g:ℝ)-1))
    (spin : ∀ (u : M → ℝ) (F : ℍ → M), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F →
      IsCoveringMap F → Function.Surjective F → P.PullsBack u F → LiftedDeck F)
    {D : Slit.Edges (@id M)}
    (comparison : ∀ (u : M → ℝ) (F : C(ℍ,M)), (∀ x, 0 ≤ u x) →
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F → P.PullsBack u F → Slit.LocalBudget D F)
    (loops : ∀ n, Slit.Contracts D L n) : ∃ Z : Surface g, L ≤ sys Z := by
  obtain ⟨u, hu, hp, hm, F, hf, hc, hs, ht⟩ := P.uniform_cover hP
  obtain ⟨Γ, hΓ, hfull, hfree⟩ := spin u F hf hc hs ht
  let f : C(ℍ,M) := ⟨F,hf.continuous⟩
  exact mark_sewn (F := f) hL (Background.local_area hf hu.continuous ht hc hs)
    ((P.scaled_total hu.continuous).trans (hm.trans hK)) hc hs Γ hΓ hfull hfree
    (comparison u f hp hf ht) loops

end EveryGenus37
