import EveryGenus37.UniformSmooth
import EveryGenus37.UniformMass

open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
namespace EveryGenus37.Background

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **Math.** A global conformal factor with the exponential equation on every
admissible chart, the length comparison and an exact integral identity. -/
theorem solve (P : Background M) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ u ∧ (∀ x, 0 ≤ u x) ∧
      (∫ x, Real.exp (2*u x) ∂P.area) = -(∫ x, P.K x ∂P.area) ∧
      ∀ Q : MetricPatch P.metric P.area, ∀ b ∈ Q.region,
        Laplacian.laplacian (u ∘ Q.chart.symm) (Q.chart b) =
          Q.coefficient (Q.chart b) ^ 2 * (P.K b + Real.exp (2 * u b)) := by
  obtain ⟨B,hB,hK,v,hw,u,hu,hae⟩ := P.exists_smooth_conformal_curvature_solution
  have ht : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hu₂ := hu.of_le ht
  have he := P.gradient_classical_patch_pde_of_representative B hB v hw u hu₂ hae
  have bounds : ∀ x, u x ∈ Icc (0:ℝ) (Real.log B / 2) := by
    refine conformalCurvatureMaximumPrinciple u P.K hu.continuous B hB hK ?_
    intro x
    let Q := P.patch x
    have hx := Q.region_subset (P.mem x)
    have hy := Q.chart.map_source hx
    refine ⟨Q.chart,hx,?_,_,Q.coefficient_pos _ hy,he Q x (P.mem x)⟩
    exact (hu₂.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas Q.chart_mem).of_le
      ht)).contDiffOn.contDiffAt (Q.chart.open_target.mem_nhds hy)
  refine ⟨u,hu,fun x => (bounds x).1,P.mass B hB v hw u hu.continuous hae bounds,?_⟩
  intro Q b hb
  simpa only [conformalCurvatureNonlinearity_eq_exp (bounds b)] using he Q b hb

end EveryGenus37.Background
