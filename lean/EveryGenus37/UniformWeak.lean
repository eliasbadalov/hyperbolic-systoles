import EveryGenus37.UniformGraph

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
Adapted from SystolicGrowth via Transfer.Sew.GluingConformal
(WeakPDE, LocalEquation, Representative).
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

theorem exists_localPDE_forcing_graph
    (P : Background M) (B : ℝ) (hB : 1 < B)
    (v : ConformalGradientH1 P.area P.gradientAtlas) :
    ∃ F : ConformalGradientH1 P.area P.gradientAtlas,
      conformalH1Value _ _ F = P.curvatureL2 +
        conformalCurvatureNonlinearityLp P.area B hB
          (conformalH1Value _ _ v) := by
  let μ := P.area
  let A := P.gradientAtlas
  obtain ⟨w, hw, _⟩ := conformalGradientH1_curvatureNonlinearity μ A v B hB
  let K : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯ :=
    ⟨P.K, P.smooth⟩
  let k : ConformalGradientH1 μ A :=
    closedGradientGraphOfSmooth (smoothFunctionToL2 μ) (conformalSmoothGradient μ A) K
  refine ⟨k + w, ?_⟩
  change conformalH1Value μ A (k + w) = _
  rw [map_add, hw]
  rfl

theorem gradient_weak_laplacian
    (P : Background M) (B : ℝ) (hB : 1 < B)
    (v : ConformalGradientH1 P.area P.gradientAtlas)
    (hweak : ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
      inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
        -inner ℝ (P.curvatureL2 + conformalCurvatureNonlinearityLp
          P.area B hB (conformalH1Value _ _ v))
          (conformalH1Value _ _ w))
    (Q : MetricPatch P.metric P.area)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηsub : tsupport η ⊆ (Q.chart) '' Q.region) :
    let e := Q.chart
    let u := conformalH1Value P.area P.gradientAtlas v
    (∫ z : ℂ, u (e.symm z) * Laplacian.laplacian η z) =
      ∫ z : ℂ, Q.coefficient z ^ 2 *
        ((P.K (e.symm z) +
          conformalCurvatureNonlinearity B (u (e.symm z))) * η z) := by
  let μ := P.area
  let A := P.gradientAtlas
  let u := conformalH1Value μ A v
  have henergy (f h : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯) :
      inner ℝ (conformalSmoothGradient μ A f) (conformalSmoothGradient μ A h) =
        ∫ x, smoothDirichletDensity P.metric f h x ∂μ := by
    rw [conformalSmoothGradient_inner_eq_integral_components]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (P.gradient_sum_pair_eq f h)
  have hforcing :
      (P.curvatureL2 + conformalCurvatureNonlinearityLp μ B hB u : Lp ℝ 2 μ) =ᵐ[μ]
        fun b => P.K b + conformalCurvatureNonlinearity B (u b) := by
    filter_upwards [Lp.coeFn_add P.curvatureL2
      (conformalCurvatureNonlinearityLp μ B hB u), P.curvatureL2_coeFn,
      conformalCurvatureNonlinearityLp_coeFn μ B hB u] with b hb hK hN
    simp only [Pi.add_apply] at hb
    rw [hb, hK, hN]
  exact conformalH1Gradient_weak_laplacian μ A P.metric
    henergy (Q.chart) Q.chart_mem Q.region Q.region_open Q.region_subset
    Q.coefficient Q.coefficient_smooth Q.coefficient_pos
    (fun b hb => Q.metric_eq b hb (Q.region_subset hb)) Q.area_eq v
    (P.curvatureL2 + conformalCurvatureNonlinearityLp μ B hB u)
    (fun b => P.K b + conformalCurvatureNonlinearity B (u b))
    hforcing hweak η hη hηc hηsub

theorem gradient_common_coordinates
    (P : Background M) (b : M) :
    let A := P.gradientAtlas
    let μ := P.area
    ∃ (i : Fin P.weights.size) (V : Set ℂ),
      let Q := P.patch (P.weights.center i)
      IsOpen V ∧ b ∈ Q.region ∧ A.chart i b ∈ V ∧ V ⊆ A.chart i '' Q.region ∧
      ∀ w : ConformalGradientH1 μ A,
        (∀ K : Set ℂ, IsCompact K → K ⊆ V →
          MemLp (fun z => (conformalH1Value μ A w) ((A.chart i).symm z)) 2
            (volume.restrict K) ∧
          ∀ j : Fin 2, MemLp (fun z =>
            A.coefficient i z / A.weight i ((A.chart i).symm z) *
              (conformalH1Gradient μ A w (i, j)) ((A.chart i).symm z)) 2
            (volume.restrict K)) ∧
        (∀ (j : Fin 2) (η : ℂ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ V →
          (∫ z : ℂ, (A.coefficient i z / A.weight i ((A.chart i).symm z) *
            (conformalH1Gradient μ A w (i, j)) ((A.chart i).symm z)) * η z) =
            -(∫ z : ℂ, (conformalH1Value μ A w) ((A.chart i).symm z) *
              fderiv ℝ η z (if j = 0 then 1 else Complex.I))) := by
  let D := P.weights
  let A := P.gradientAtlas
  let U : Fin D.size → Set M :=
    fun i => (P.patch (D.center i)).region
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (P.patch (D.center i)).region_open
  have hUs : ∀ i, U i ⊆ (A.chart i).source := fun i =>
    (P.patch (D.center i)).region_subset
  have hτ : ∀ i, tsupport (A.weight i) ⊆ U i := D.weight_support
  have harea : ∀ i (s : Set ℂ), MeasurableSet s → s ⊆ A.chart i '' U i →
      P.area ((A.chart i).symm '' s) =
        ∫⁻ z : ℂ in s, ENNReal.ofReal (A.coefficient i z ^ 2) :=
    fun i => (P.patch (D.center i)).area_eq
  obtain ⟨i, V, hV, hbU, hbV, hVU, hτnz⟩ :=
    A.exists_nonvanishing_chart_neighborhood U hU hUs hτ b
  refine ⟨i, V, hV, hbU, hbV, hVU, fun w => ⟨?_, ?_⟩⟩
  · intro K hK hKV
    exact conformalH1Coordinate_memLp_on_isCompact P.area
      A i (U i) (hUs i) (harea i) K hK (hKV.trans hVU)
      (fun z hz => hτnz z (hKV hz)) w
  · intro j η hη hηc hηV
    exact conformalH1Gradient_coordinate_weakDerivative P.area
      A i j (U i) (hU i) (hUs i) (hτ i) (harea i) V hV hVU hτnz
      η hη hηc hηV w

theorem exists_localPDE_solution_forcing_graph
    (P : Background M) :
    ∃ (B : ℝ) (hB : 1 < B),
      (∀ b, P.K b ∈ Icc (-B) (-1 : ℝ)) ∧
      ∃ v F : ConformalGradientH1 P.area P.gradientAtlas,
        conformalH1Value _ _ F = P.curvatureL2 +
          conformalCurvatureNonlinearityLp P.area B hB
            (conformalH1Value _ _ v) ∧
        ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
          inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
            -inner ℝ (conformalH1Value _ _ F) (conformalH1Value _ _ w) := by
  obtain ⟨B, hB, hK, v, hv⟩ := P.exists_gradient_solution
  obtain ⟨F, hF⟩ := P.exists_localPDE_forcing_graph B hB v
  refine ⟨B, hB, hK, v, F, hF, ?_⟩
  intro w
  rw [hF]
  exact hv w

theorem gradient_forcing_weak_laplacian
    (P : Background M)
    (v F : ConformalGradientH1 P.area P.gradientAtlas)
    (hweak : ∀ w : ConformalGradientH1 P.area P.gradientAtlas,
      inner ℝ (conformalH1Gradient _ _ v) (conformalH1Gradient _ _ w) =
        -inner ℝ (conformalH1Value _ _ F) (conformalH1Value _ _ w))
    (Q : MetricPatch P.metric P.area)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηsub : tsupport η ⊆ (Q.chart) '' Q.region) :
    let e := Q.chart
    let A := P.gradientAtlas
    let μ := P.area
    (∫ z : ℂ, (conformalH1Value μ A v) (e.symm z) * Laplacian.laplacian η z) =
      ∫ z : ℂ, Q.coefficient z ^ 2 * ((conformalH1Value μ A F) (e.symm z) * η z) := by
  let μ := P.area
  let A := P.gradientAtlas
  have henergy (f h : C^∞⟮𝓘(ℝ, ℂ), M; ℝ⟯) :
      inner ℝ (conformalSmoothGradient μ A f) (conformalSmoothGradient μ A h) =
        ∫ x, smoothDirichletDensity P.metric f h x ∂μ := by
    rw [conformalSmoothGradient_inner_eq_integral_components]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (P.gradient_sum_pair_eq f h)
  exact conformalH1Gradient_weak_laplacian μ A P.metric
    henergy (Q.chart) Q.chart_mem Q.region Q.region_open Q.region_subset
    Q.coefficient Q.coefficient_smooth Q.coefficient_pos
    (fun b hb => Q.metric_eq b hb (Q.region_subset hb)) Q.area_eq v
    (conformalH1Value μ A F) (conformalH1Value μ A F) Filter.EventuallyEq.rfl
    hweak η hη hηc hηsub

theorem exists_localPDE_global_representative
    (P : Background M)
    (v : ConformalGradientH1 P.area P.gradientAtlas)
    (r : ℕ∞ω) (hr : r ≤ ∞)
    (hlocal : ∀ b : M,
      ∃ (Q : MetricPatch P.metric P.area) (V : Set ℂ) (c : ℂ → ℝ),
        let e := Q.chart
        b ∈ Q.region ∧ IsOpen V ∧ e b ∈ V ∧ V ⊆ e '' Q.region ∧
        ContDiffOn ℝ r c V ∧
        (fun z => (conformalH1Value P.area
          P.gradientAtlas v) (e.symm z)) =ᵐ[volume.restrict V] c) :
    ∃ u : M → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) r u ∧
      u =ᵐ[P.area]
        (conformalH1Value P.area P.gradientAtlas v) := by
  classical
  let μ := P.area
  let value := conformalH1Value μ P.gradientAtlas v
  have hloc : ∀ b : M,
      ∃ U : Set M, IsOpen U ∧ b ∈ U ∧
        ∃ f : M → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) r f U ∧
          f =ᵐ[μ.restrict U] value := by
    intro b
    obtain ⟨Q, V, c, hbQ, hV, hbV, hVU, hc, hae⟩ := hlocal b
    let e := Q.chart
    have hVt : V ⊆ e.target := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hVU hz
      exact e.map_source (Q.region_subset hx)
    let U := e.symm '' V
    have hU : IsOpen U := e.symm.isOpen_image_of_subset_source hV hVt
    have hUQ : U ⊆ Q.region := by
      rintro x ⟨z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hVU hz
      change e.symm (e y) ∈ Q.region
      rw [e.left_inv (Q.region_subset hy)]
      exact hy
    have hUs : U ⊆ e.source := hUQ.trans Q.region_subset
    have himage : e '' U = V := by
      ext z
      constructor
      · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
        simpa only [e.right_inv (hVt hw)] using hw
      · intro hz
        exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.right_inv (hVt hz)⟩
    have hbU : b ∈ U := ⟨e b, hbV, e.left_inv (Q.region_subset hbQ)⟩
    let f : M → ℝ := fun x => c (e x)
    have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) r f U := by
      apply hc.contMDiffOn.comp
        (((contMDiffOn_of_mem_maximalAtlas Q.chart_mem).of_le hr).mono hUs)
      intro x hx
      rw [← himage]
      exact ⟨x, hx, rfl⟩
    have harea : ∀ s : Set ℂ, MeasurableSet s → s ⊆ e '' U →
        μ (e.symm '' s) = ∫⁻ z : ℂ in s, ENNReal.ofReal (Q.coefficient z ^ 2) := by
      intro s hs hsU
      exact Q.area_eq s hs (hsU.trans (image_mono hUQ))
    have hfae : f =ᵐ[μ.restrict U] value := by
      apply (conformalChart_ae_eq_pullback_iff μ e U hU hUs Q.coefficient
        Q.coefficient_smooth.continuousOn Q.coefficient_pos harea).mpr
      rw [himage]
      filter_upwards [hae, ae_restrict_mem hV.measurableSet] with z hz hzV
      change c (e (e.symm z)) = value (e.symm z)
      rw [e.right_inv (hVt hzV)]
      exact hz.symm
    exact ⟨U, hU, hbU, f, hf, hfae⟩
  choose U hU hb f hf hfae using hloc
  exact exists_contMDiff_ae_eq_of_local_representatives μ value r hr U hU hb f hf hfae

end EveryGenus37.Background
