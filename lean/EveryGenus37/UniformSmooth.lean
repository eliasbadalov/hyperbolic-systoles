import EveryGenus37.UniformWeak

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
Adapted from SystolicGrowth via Transfer.Sew.GluingConformal
(FirstRegularity, SmoothSolution, WeakToClassical).
The metric, area and smooth negative curvature field now live on an
arbitrary compact manifold with conformal charts. The local charts need
no auxiliary coordinate change.
-/

open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped ContDiff Topology Manifold RealInnerProductSpace
noncomputable section
namespace EveryGenus37.Background
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

theorem localPDE_local_contDiff_one
    (P : Background M)
    (v F : ConformalGradientH1 P.area P.gradientAtlas)
    (hweak : ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
      inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
        -inner ℝ (conformalH1Value _ _ F) (conformalH1Value _ _ w))
    (b : M) :
    ∃ (Q : MetricPatch P.metric P.area) (W : Set ℂ) (c : ℂ → ℝ),
      let e := Q.chart
      b ∈ Q.region ∧ IsOpen W ∧ e b ∈ W ∧ W ⊆ e '' Q.region ∧
      ContDiffOn ℝ 1 c W ∧
      (fun z => (conformalH1Value P.area
        P.gradientAtlas v) (e.symm z)) =ᵐ[volume.restrict W] c := by
  let A := P.gradientAtlas
  let μ := P.area
  obtain ⟨i, V, hV, hbQ, hbV, hVU, hall⟩ := P.gradient_common_coordinates b
  let Q := P.patch (P.weights.center i)
  let e := Q.chart
  let u : ℂ → ℝ := fun z => (conformalH1Value μ A v) (e.symm z)
  let f : ℂ → ℝ := fun z => (conformalH1Value μ A F) (e.symm z)
  let D (w : ConformalGradientH1 μ A) (j : Fin 2) (z : ℂ) : ℝ :=
    A.coefficient i z / A.weight i (e.symm z) * (conformalH1Gradient μ A w (i, j)) (e.symm z)
  have hVt : V ⊆ e.target := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hVU hz
    exact e.map_source (Q.region_subset hx)
  have hu (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp u 2 (volume.restrict K) := ((hall v).1 K hK hKV).1
  have hDu (j : Fin 2) (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp (D v j) 2 (volume.restrict K) := ((hall v).1 K hK hKV).2 j
  have hf (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp f 2 (volume.restrict K) := ((hall F).1 K hK hKV).1
  have hDf (j : Fin 2) (K : Set ℂ) (hK : IsCompact K) (hKV : K ⊆ V) :
      MemLp (D F j) 2 (volume.restrict K) := ((hall F).1 K hK hKV).2 j
  have heq (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηV : tsupport η ⊆ V) :
      (∫ z : ℂ, u z * Laplacian.laplacian η z) =
        ∫ z : ℂ, Q.coefficient z ^ 2 * (f z * η z) :=
    P.gradient_forcing_weak_laplacian v F hweak Q η hη hηc (hηV.trans hVU)
  obtain ⟨W, c, hW, hbw, hWV, hc, hae⟩ := complexLocalWeakElliptic_exists_contDiff_one
    hV u f Q.coefficient (D v) (D F) hu hDu (hall v).2 hf hDf (hall F).2
    (Q.coefficient_smooth.mono hVt) heq (e b) hbV
  exact ⟨Q, W, c, hbQ, hW, hbw, hWV.trans hVU, hc, hae⟩

theorem exists_localPDE_contDiff_one_solution
    (P : Background M) :
    ∃ (B : ℝ) (hB : 1 < B),
      (∀ b, P.K b ∈ Icc (-B) (-1 : ℝ)) ∧
      ∃ v : ConformalGradientH1 P.area P.gradientAtlas,
        (∀ w : ConformalGradientH1 P.area P.gradientAtlas,
          inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
            -inner ℝ (P.curvatureL2 + conformalCurvatureNonlinearityLp
              P.area B hB (conformalH1Value _ _ v))
              (conformalH1Value _ _ w)) ∧
        ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 u ∧
          u =ᵐ[P.area]
            (conformalH1Value P.area P.gradientAtlas v) := by
  obtain ⟨B, hB, hK, v, F, hF, hweak⟩ := P.exists_localPDE_solution_forcing_graph
  refine ⟨B, hB, hK, v, ?_, ?_⟩
  · intro w
    simpa only [hF] using hweak w
  · exact P.exists_localPDE_global_representative v 1
      (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top))
      (P.localPDE_local_contDiff_one v F hweak)

theorem conformal_solution_weak_laplacian_of_ae_eq
    (P : Background M) (B : ℝ) (hB : 1 < B)
    (v : ConformalGradientH1 P.area P.gradientAtlas)
    (hweak : ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
      inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
        -inner ℝ (P.curvatureL2 + conformalCurvatureNonlinearityLp
          P.area B hB (conformalH1Value _ _ v))
          (conformalH1Value _ _ w))
    (u : M → ℝ)
    (hAE : u =ᵐ[P.area]
      (conformalH1Value P.area P.gradientAtlas v))
    (Q : MetricPatch P.metric P.area) (η : ℂ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηsub : tsupport η ⊆ (Q.chart) '' Q.region) :
    let e := Q.chart
    (∫ z : ℂ, u (e.symm z) * Laplacian.laplacian η z) =
      ∫ z : ℂ, Q.coefficient z ^ 2 *
        ((P.K (e.symm z) +
          conformalCurvatureNonlinearity B (u (e.symm z))) * η z) := by
  let e := Q.chart
  let Ω := e '' Q.region
  let u₀ := conformalH1Value P.area P.gradientAtlas v
  have hRep : ∀ᵐ z ∂volume, z ∈ Ω → u (e.symm z) = u₀ (e.symm z) :=
    ae_imp_of_ae_restrict (conformalChart_ae_eq_pullback P.area
      e Q.region Q.region_open Q.region_subset Q.coefficient Q.coefficient_smooth.continuousOn
      Q.coefficient_pos Q.area_eq hAE)
  have htest := P.gradient_weak_laplacian B hB v hweak Q η hη hηc hηsub
  have hleft : (∫ z : ℂ, u (e.symm z) * Laplacian.laplacian η z) =
      ∫ z : ℂ, u₀ (e.symm z) * Laplacian.laplacian η z := by
    apply integral_congr_ae
    filter_upwards [hRep] with z hz
    by_cases hzΩ : z ∈ Ω
    · rw [hz hzΩ]
    · have hzero : Laplacian.laplacian η z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h =>
          hzΩ (hηsub (tsupport_complex_laplacian_subset hη h)))
      simp only [hzero, mul_zero]
  have hright : (∫ z : ℂ, Q.coefficient z ^ 2 *
      ((P.K (e.symm z) +
        conformalCurvatureNonlinearity B (u₀ (e.symm z))) * η z)) =
      ∫ z : ℂ, Q.coefficient z ^ 2 *
        ((P.K (e.symm z) +
          conformalCurvatureNonlinearity B (u (e.symm z))) * η z) := by
    apply integral_congr_ae
    filter_upwards [hRep] with z hz
    by_cases hzΩ : z ∈ Ω
    · rw [← hz hzΩ]
    · have hzero : η z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hzΩ (hηsub h))
      simp only [hzero, mul_zero]
  exact hleft.trans (htest.trans hright)

omit [BorelSpace M] [CompactSpace M] [T2Space M] in
theorem conformal_coordinate_regularity
    (P : Background M)
    (u : M → ℝ) (r : ℕ∞ω) (hr : r ≤ ∞)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) r u) (Q : MetricPatch P.metric P.area) :
    let e := Q.chart
    let Ω := e '' Q.region
    IsOpen Ω ∧ ContDiffOn ℝ r (u ∘ e.symm) Ω ∧
      ContDiffOn ℝ ∞ Q.coefficient Ω ∧
      ContDiffOn ℝ ∞ (P.K ∘ e.symm) Ω := by
  let e := Q.chart
  let Ω := e '' Q.region
  have hΩt : Ω ⊆ e.target := by
    rintro z ⟨b, hb, rfl⟩
    exact e.map_source (Q.region_subset hb)
  refine ⟨e.isOpen_image_of_subset_source Q.region_open Q.region_subset, ?_,
    Q.coefficient_smooth.mono hΩt, ?_⟩
  · exact ((hu.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas Q.chart_mem).of_le hr)).contDiffOn).mono hΩt
  · exact ((P.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas Q.chart_mem)).contDiffOn).mono hΩt


theorem exists_smooth_conformal_curvature_solution
    (P : Background M) :
    ∃ (B : ℝ) (hB : 1 < B),
      (∀ b, P.K b ∈ Icc (-B) (-1 : ℝ)) ∧
      ∃ v : ConformalGradientH1 P.area P.gradientAtlas,
        (∀ w : ConformalGradientH1 P.area P.gradientAtlas,
          inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
            -inner ℝ (P.curvatureL2 + conformalCurvatureNonlinearityLp
              P.area B hB (conformalH1Value _ _ v))
              (conformalH1Value _ _ w)) ∧
        ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ u ∧
          u =ᵐ[P.area]
            (conformalH1Value P.area P.gradientAtlas v) := by
  obtain ⟨B, hB, hK, v, hweak, u, hu, hAE⟩ := P.exists_localPDE_contDiff_one_solution
  refine ⟨B, hB, hK, v, hweak, ?_⟩
  -- Glue local smooth representatives that agree with the same weak solution.
  apply P.exists_localPDE_global_representative v ∞ le_rfl
  intro b
  let Q := P.patch b
  let e := Q.chart
  let Ω := e '' Q.region
  have hbQ : b ∈ Q.region := P.mem b
  obtain ⟨hΩ, huΩ, haΩ, hKΩ⟩ := P.conformal_coordinate_regularity u 1
    (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) ≤ ⊤ from le_top)) hu Q
  -- Elliptic regularity upgrades the chart's C¹ representative to smoothness.
  have hsmooth : ContDiffOn ℝ ∞ (u ∘ e.symm) Ω :=
    complexLocalSemilinear_contDiffOn hΩ (u ∘ e.symm)
      (P.K ∘ e.symm) Q.coefficient
      (conformalCurvatureNonlinearity B) huΩ hKΩ haΩ
      (conformalCurvatureNonlinearity_contDiff B)
      (P.conformal_solution_weak_laplacian_of_ae_eq B hB v hweak u hAE Q)
  refine ⟨Q, Ω, u ∘ e.symm, hbQ, hΩ, ⟨b, hbQ, rfl⟩, Subset.rfl, hsmooth, ?_⟩
  exact (conformalChart_ae_eq_pullback P.area e Q.region
    Q.region_open Q.region_subset Q.coefficient Q.coefficient_smooth.continuousOn
    Q.coefficient_pos Q.area_eq hAE).symm

theorem gradient_classical_patch_pde_of_representative
    (P : Background M) (B : ℝ) (hB : 1 < B)
    (v : ConformalGradientH1 P.area P.gradientAtlas)
    (hweak : ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
      inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
        -inner ℝ (P.curvatureL2 + conformalCurvatureNonlinearityLp
          P.area B hB (conformalH1Value _ _ v))
          (conformalH1Value _ _ w))
    (u : M → ℝ)
    (hu : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) 2 u)
    (hAE : u =ᵐ[P.area]
      (conformalH1Value P.area P.gradientAtlas v : M → ℝ))
    (Q : MetricPatch P.metric P.area) (b : M) (hb : b ∈ Q.region) :
    let e := Q.chart
    Laplacian.laplacian (u ∘ e.symm) (e b) =
      Q.coefficient (e b) ^ 2 * (P.K b + conformalCurvatureNonlinearity B (u b)) := by
  let e := Q.chart
  let Ω := e '' Q.region
  let F : ℂ → ℝ := u ∘ e.symm
  let u₀ := conformalH1Value P.area P.gradientAtlas v
  let G : ℂ → ℝ := fun z => Q.coefficient z ^ 2 *
    (P.K (e.symm z) + conformalCurvatureNonlinearity B (F z))
  have hΩ : IsOpen Ω := e.isOpen_image_of_subset_source Q.region_open Q.region_subset
  have hΩt : Ω ⊆ e.target := by
    rintro z ⟨c, hc, rfl⟩
    exact e.map_source (Q.region_subset hc)
  have htwo : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hF : ContDiffOn ℝ 2 F e.target :=
    (hu.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas Q.chart_mem).of_le htwo)).contDiffOn
  have hK : ContinuousOn (fun z => P.K (e.symm z)) e.target :=
    P.smooth.continuous.comp_continuousOn e.symm.continuousOn
  have hG : ContinuousOn G e.target :=
    (Q.coefficient_smooth.continuousOn.pow 2).mul
      (hK.add ((conformalCurvatureNonlinearity_contDiff B).continuous.comp_continuousOn hF.continuousOn))
  have hRep : ∀ᵐ z ∂volume, z ∈ Ω → F z = u₀ (e.symm z) :=
    ae_imp_of_ae_restrict (conformalChart_ae_eq_pullback P.area e Q.region
      Q.region_open Q.region_subset Q.coefficient Q.coefficient_smooth.continuousOn Q.coefficient_pos Q.area_eq hAE)
  have htests : ∀ η : ℂ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ω →
      (∫ z : ℂ, F z * Laplacian.laplacian η z) = ∫ z : ℂ, G z * η z := by
    intro η hη hηc hηsub
    have htest := P.gradient_weak_laplacian B hB v hweak Q η hη hηc hηsub
    have hleft : (∫ z : ℂ, F z * Laplacian.laplacian η z) =
        ∫ z : ℂ, u₀ (e.symm z) * Laplacian.laplacian η z := by
      apply integral_congr_ae
      filter_upwards [hRep] with z hz
      by_cases hzΩ : z ∈ Ω
      · rw [hz hzΩ]
      · have hzero : Laplacian.laplacian η z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hzΩ (hηsub (tsupport_complex_laplacian_subset hη h)))
        simp only [hzero, mul_zero]
    have hright : (∫ z : ℂ, Q.coefficient z ^ 2 *
          ((P.K (e.symm z) + conformalCurvatureNonlinearity B (u₀ (e.symm z))) * η z)) =
        ∫ z : ℂ, G z * η z := by
      apply integral_congr_ae
      filter_upwards [hRep] with z hz
      by_cases hzΩ : z ∈ Ω
      · dsimp [G]
        rw [← hz hzΩ]
        ring
      · have hzero : η z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzΩ (hηsub h))
        simp only [hzero, mul_zero]
    exact hleft.trans (htest.trans hright)
  have hpoint := classical_laplacian_eq_of_test_integrals_C2 hΩ (hF.mono hΩt) (hG.mono hΩt)
    htests (e b) ⟨b, hb, rfl⟩
  change Laplacian.laplacian (u ∘ e.symm) (e b) = Q.coefficient (e b) ^ 2 *
    (P.K (e.symm (e b)) + conformalCurvatureNonlinearity B (u (e.symm (e b)))) at hpoint
  rw [e.left_inv (Q.region_subset hb)] at hpoint
  exact hpoint

end EveryGenus37.Background
