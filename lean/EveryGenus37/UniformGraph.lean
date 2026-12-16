import EveryGenus37.UniformBase

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
Adapted from SystolicGrowth via Transfer.Sew.GluingConformal
(GradientGraph, Dirichlet).
The metric, area and smooth negative curvature field now live on an
arbitrary compact manifold with conformal charts. The local charts need
no auxiliary coordinate change.
-/

open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped ContDiff Topology Manifold RealInnerProductSpace ENNReal
noncomputable section
namespace EveryGenus37.Background
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

structure Weights (P : Background M) where
  size : ℕ
  center : Fin size → M
  weight : Fin size → C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯
  weight_support : ∀ i, tsupport (weight i) ⊆ (P.patch (center i)).region
  weight_sum_sq : ∀ x, ∑ i, (weight i x) ^ 2 = 1

def weights (P : Background M) :
    Weights P := by
  classical
  apply Classical.choice
  have hU : ∀ b : M, (P.patch b).region ∈ 𝓝 b := fun b =>
    (P.patch b).region_open.mem_nhds (P.mem b)
  obtain ⟨N, c, τ, hs, _, hsum⟩ := exists_smoothSquareCover_subordinate
    (fun b : M => (P.patch b).region) hU
  exact ⟨⟨N, c, τ, hs, hsum⟩⟩

def Weights.toAtlas (P : Background M)
    (A : Weights P) : ConformalGradientAtlas M (Fin A.size) where
  chart i := (P.patch (A.center i)).chart
  chart_mem i := (P.patch (A.center i)).chart_mem
  coefficient i := (P.patch (A.center i)).coefficient
  coefficient_smooth i := (P.patch (A.center i)).coefficient_smooth
  coefficient_pos i := (P.patch (A.center i)).coefficient_pos
  weight := A.weight
  weight_support i := (A.weight_support i).trans
    (P.patch (A.center i)).region_subset
  weight_sum_sq := A.weight_sum_sq

def gradientAtlas (P : Background M) :
    ConformalGradientAtlas M (Fin P.weights.size) :=
  P.weights.toAtlas P

def curvatureL2 (P : Background M) :
    Lp ℝ 2 P.area :=
  smoothFunctionToL2 P.area
    ⟨P.K, P.smooth⟩

omit [T2Space M] in
theorem curvatureL2_coeFn (P : Background M) :
    P.curvatureL2 =ᵐ[P.area]
      P.K :=
  smoothFunctionToL2_coeFn _ _

theorem exists_gradient_solution
    (P : Background M) :
    ∃ (B : ℝ) (hB : 1 < B),
      (∀ b, P.K b ∈ Icc (-B) (-1 : ℝ)) ∧
      ∃ v : ConformalGradientH1 P.area P.gradientAtlas,
        ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
          inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
            -inner ℝ (P.curvatureL2 + conformalCurvatureNonlinearityLp
              P.area B hB (conformalH1Value _ _ v))
              (conformalH1Value _ _ w) := by
  obtain ⟨B, hB, hK⟩ := P.uniform_bound
  refine ⟨B, hB, fun b => ⟨?_, ?_⟩, ?_⟩
  · linarith [(hK b).2]
  · linarith [(hK b).1]
  · exact exists_conformalGradientH1_solution P.area
      P.gradientAtlas B hB P.curvatureL2

omit [BorelSpace M] in
theorem gradient_sum_pair_eq
    (P : Background M)
    (f h : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯) (b : M) :
    let A := P.gradientAtlas
    (∑ i, (weightedChartDerivative (A.chart i) (A.coefficient i) (A.weight i) 1 f b *
        weightedChartDerivative (A.chart i) (A.coefficient i) (A.weight i) 1 h b +
      weightedChartDerivative (A.chart i) (A.coefficient i) (A.weight i) Complex.I f b *
        weightedChartDerivative (A.chart i) (A.coefficient i) (A.weight i) Complex.I h b)) =
      smoothDirichletDensity P.metric f h b := by
  apply sum_weightedChartDerivative_pair_eq
  intro i hbs hi v w
  let A := P.weights
  let Q := P.patch (A.center i)
  have hb : b ∈ Q.region := A.weight_support i (subset_closure hi)
  exact Q.metric_eq b hb hbs v w

end EveryGenus37.Background
