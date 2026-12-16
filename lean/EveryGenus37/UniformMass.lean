import EveryGenus37.UniformGraph

/-! Test the weak equation against the constant function 1. This identifies
the area of the uniform metric without a global Gauss–Bonnet input. -/
open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
namespace EveryGenus37.Background

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [T2Space M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] in
theorem smooth_const_gradient (μ : Measure M) [IsFiniteMeasure μ]
    {ι : Type} [Fintype ι] (A : ConformalGradientAtlas M ι) :
    conformalSmoothGradient μ A (⟨fun _ => (1:ℝ),contMDiff_const⟩) = 0 := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  apply Lp.ext
  filter_upwards [conformalGradientComponent_coeFn μ A
    (⟨fun _ => (1:ℝ),contMDiff_const⟩) i j, Lp.coeFn_zero ℝ 2 μ] with x h hz
  refine h.trans (Eq.trans ?_ hz.symm)
  simp [weightedChartDerivative]

theorem mass (P : Background M) (B : ℝ) (hB : 1 < B)
    (v : ConformalGradientH1 P.area P.gradientAtlas)
    (hweak : ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
      inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
        -inner ℝ (P.curvatureL2 + conformalCurvatureNonlinearityLp
          P.area B hB (conformalH1Value _ _ v)) (conformalH1Value _ _ w))
    (u : M → ℝ) (hu : Continuous u)
    (hae : u =ᵐ[P.area] (conformalH1Value P.area P.gradientAtlas v))
    (hbound : ∀ b, u b ∈ Icc (0 : ℝ) (Real.log B / 2)) :
    (∫ x, Real.exp (2*u x) ∂P.area) = -(∫ x, P.K x ∂P.area) := by
  let c : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯ := ⟨fun _ => 1,contMDiff_const⟩
  let f := conformalH1Value P.area P.gradientAtlas v
  let D := conformalCurvatureNonlinearityLp P.area B hB f
  have ht := hweak (closedGradientGraphOfSmooth (smoothFunctionToL2 P.area)
    (conformalSmoothGradient P.area P.gradientAtlas) c)
  change inner ℝ _ (conformalSmoothGradient P.area P.gradientAtlas c) =
    -inner ℝ (P.curvatureL2 + D) (smoothFunctionToL2 P.area c) at ht
  rw [smooth_const_gradient, inner_zero_right, L2.inner_def] at ht
  have h : (∫ x, P.K x + Real.exp (2*u x) ∂P.area) = 0 := by
    refine Eq.trans ?_ (neg_eq_zero.mp ht.symm)
    apply integral_congr_ae
    filter_upwards [hae, Lp.coeFn_add P.curvatureL2 D, P.curvatureL2_coeFn,
      conformalCurvatureNonlinearityLp_coeFn P.area B hB f,
      smoothFunctionToL2_coeFn P.area c] with x hx hadd hk hd hc
    rw [hadd,Pi.add_apply,hk,hd,← hx,conformalCurvatureNonlinearity_eq_exp (hbound x),hc]
    simp [c]
  rw [integral_add (P.smooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    ((show Continuous (fun x => Real.exp (2*u x)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at h
  linarith

end EveryGenus37.Background
