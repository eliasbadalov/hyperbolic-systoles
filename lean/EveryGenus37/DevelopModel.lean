import EveryGenus37.DevelopSheets
import EveryGenus37.Exhaustion

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
Generalized from SystolicGrowth via Transfer.Sew.GluingConstantCurvatureCoverModel.
Here the base is an arbitrary smooth surface and no combinatorial
presentation of the underlying manifold enters the development.
-/
open SystolicGrowth.Sewn Bundle Manifold Riemannian Set Filter UpperHalfPlane
open scoped Manifold Topology ContDiff UpperHalfPlane

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace EveryGenus37.Develop

local instance : NeZero (Module.finrank ℝ ℂ) :=
  ⟨by rw [Complex.finrank_real_complex]; norm_num⟩
variable {M : Type} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  [TauCeti.SemilocallySimplyConnectedSpace M]
variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M] [ConnectedSpace M] [T2Space M]
  (x : M) (g0 : RiemannianMetric (modelWithCornersSelf ℝ ℂ) M)


abbrev coverRiemannianMetric :
    RiemannianMetric (modelWithCornersSelf ℝ ℂ) (TauCeti.UniversalCover x) :=
  (smoothProjection_isSmoothCoveringMap x).coveringMetric g0

omit [T2Space M] in
private theorem smoothCoveringMetric_eq_pullback :
    let : RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ ℂ) :
        TauCeti.UniversalCover x → Type) :=
      ⟨(coverRiemannianMetric x g0).toRiemannianMetric⟩
    coverRiemannianMetric x g0 =
      RiemannianMetric.pullbackOfSmoothImmersion g0 (projection x)
        (dcSmoothImmersion_of_isLocalDiffeomorph
          (projection_isLocalDiffeomorph x)) := by
  let : RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ ℂ) :
      TauCeti.UniversalCover x → Type) :=
    ⟨(coverRiemannianMetric x g0).toRiemannianMetric⟩
  apply LeeLib.Ch02.RiemannianMetric.ext_inner
  intro q
  ext u v
  rfl

omit [T2Space M] in
theorem cover_metricInner_eq
    (q : TauCeti.UniversalCover x) (u v : ℂ) :
    (coverRiemannianMetric x g0).metricInner q u v =
      g0.metricInner (projection x q) u v := by
  change g0.inner (projection x q)
      (mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
        (projection x) q u)
      (mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
        (projection x) q v) = _
  rw [projection_mfderiv_eq_id]
  rfl

omit g0 in
omit [IsManifold 𝓘(ℝ, ℂ) ∞ M] [ConnectedSpace M] [T2Space M] in
private theorem modelCover_mapReading_eventuallyEq_id
    (α : TauCeti.UniversalCover x) {y : ℂ}
    (hy : y ∈ (chartAt ℂ α).target) :
    mapReading (I := modelWithCornersSelf ℝ ℂ) (I' := modelWithCornersSelf ℝ ℂ)
      (projection x) α
      (projection x α) =ᶠ[𝓝 y] id :=
  Filter.eventuallyEq_of_mem ((chartAt ℂ α).open_target.mem_nhds hy)
    (sheet_projection_writtenInExtChartAt_eqOn x α)

omit g0 in
omit [IsManifold 𝓘(ℝ, ℂ) ∞ M] [ConnectedSpace M] [T2Space M] in
private theorem modelCover_mapReading_fderiv_eq_id
    (α : TauCeti.UniversalCover x) {y : ℂ}
    (hy : y ∈ (chartAt ℂ α).target) :
    fderiv ℝ (mapReading (I := modelWithCornersSelf ℝ ℂ)
      (I' := modelWithCornersSelf ℝ ℂ) (projection x) α
      (projection x α)) y = ContinuousLinearMap.id ℝ ℂ := by
  rw [(modelCover_mapReading_eventuallyEq_id x α hy).fderiv_eq]
  exact fderiv_id

omit g0 in
omit [IsManifold 𝓘(ℝ, ℂ) ∞ M] [ConnectedSpace M] [T2Space M] in
private theorem modelCover_mapReading_hessian_eq_zero
    (α : TauCeti.UniversalCover x) {y : ℂ}
    (hy : y ∈ (chartAt ℂ α).target) :
    fderiv ℝ (fderiv ℝ (mapReading (I := modelWithCornersSelf ℝ ℂ)
      (I' := modelWithCornersSelf ℝ ℂ) (projection x) α
      (projection x α))) y = 0 := by
  have hnear : fderiv ℝ (mapReading (I := modelWithCornersSelf ℝ ℂ)
      (I' := modelWithCornersSelf ℝ ℂ) (projection x) α
      (projection x α)) =ᶠ[𝓝 y]
        fun _ : ℂ => ContinuousLinearMap.id ℝ ℂ := by
    filter_upwards [(chartAt ℂ α).open_target.mem_nhds hy] with z hz
    exact modelCover_mapReading_fderiv_eq_id x α hz
  rw [hnear.fderiv_eq]
  exact fderiv_const_apply _

omit [T2Space M] in
private theorem smoothCoveringMetric_chartChristoffelBilin_eq
    (α : TauCeti.UniversalCover x) {y : ℂ}
    (hy : y ∈ (chartAt ℂ α).target) :
    Jacobi.chartChristoffelBilin (coverRiemannianMetric x g0) α y =
      Jacobi.chartChristoffelBilin g0 (projection x α) y := by
  let : RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ ℂ) :
      TauCeti.UniversalCover x → Type) :=
    ⟨(coverRiemannianMetric x g0).toRiemannianMetric⟩
  let I : ModelWithCorners ℝ ℂ ℂ := modelWithCornersSelf ℝ ℂ
  let q := (chartAt ℂ α).symm y
  have hq : q ∈ (chartAt ℂ α).source := (chartAt ℂ α).map_target hy
  have hbase : projection x q ∈
      (chartAt ℂ (projection x α)).source := by
    rw [sheet_chartAt_symm_projection x α hy]
    exact (chartAt ℂ (projection x α)).map_target hy.1
  have hcoord : extChartAt I α q = y := (chartAt ℂ α).right_inv hy
  have hbasecoord : extChartAt I (projection x α)
      (projection x q) = y := by
    change (chartAt ℂ (projection x α))
      (projection x q) = y
    rw [← sheet_chartAt_apply x α q]
    exact (chartAt ℂ α).right_inv hy
  ext u v
  rw [Jacobi.chartChristoffelBilin_apply, Jacobi.chartChristoffelBilin_apply]
  have h := chartChristoffelContraction_mapReading
    (projection_isLocalDiffeomorph x) g0 hq hbase u v
  rw [← smoothCoveringMetric_eq_pullback x g0, hcoord, hbasecoord,
    modelCover_mapReading_fderiv_eq_id x α hy,
    modelCover_mapReading_hessian_eq_zero x α hy] at h
  simpa only [ContinuousLinearMap.id_apply, zero_apply, add_zero] using h

omit [T2Space M] in
private theorem smoothCoveringMetric_chartCurvature_eq
    (α : TauCeti.UniversalCover x) {y : ℂ}
    (hy : y ∈ (chartAt ℂ α).target) (u v w : ℂ) :
    Jacobi.chartCurvature (coverRiemannianMetric x g0) α y u v w =
      Jacobi.chartCurvature g0 (projection x α) y u v w := by
  have hnear : Jacobi.chartChristoffelBilin
      (coverRiemannianMetric x g0) α =ᶠ[𝓝 y]
        Jacobi.chartChristoffelBilin g0 (projection x α) := by
    filter_upwards [(chartAt ℂ α).open_target.mem_nhds hy] with z hz
    exact smoothCoveringMetric_chartChristoffelBilin_eq x g0 α hz
  simp only [Jacobi.chartCurvature_def, Jacobi.christoffelCurvature]
  rw [hnear.fderiv_eq, smoothCoveringMetric_chartChristoffelBilin_eq x g0 α hy]

private theorem model_chartFrame_self
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold (modelWithCornersSelf ℝ ℂ) ∞ M] (q : M) (u : ℂ) :
    (∑ a : Fin (Module.finrank ℝ ℂ), Geodesic.chartCoord (E := ℂ) a u •
      Tensor.chartBasisVecFiber (I := modelWithCornersSelf ℝ ℂ) q a q) = u := by
  have h := tangent_eq_sum_chartCoord_mfderiv
    (I' := modelWithCornersSelf ℝ ℂ) (mem_chart_source ℂ q) u
  rw [mfderiv_extChartAt_self] at h
  change u = ∑ a : Fin (Module.finrank ℝ ℂ), Geodesic.chartCoord (E := ℂ) a u •
    Tensor.chartBasisVecFiber (I := modelWithCornersSelf ℝ ℂ) q a q at h
  exact h.symm

scoped instance coverLocallyCompact (x : M) :
    LocallyCompactSpace (TauCeti.UniversalCover x) :=
  ChartedSpace.locallyCompactSpace ℂ _

@[instance_reducible]
def coverMetricSpace : MetricSpace (TauCeti.UniversalCover x) :=
  LeeLib.Ch02.RiemannianMetric.toMetricSpace (coverRiemannianMetric x g0)

theorem coverMetricSpace_isRiemannianDist :
    letI := coverMetricSpace x g0
    (coverRiemannianMetric x g0).IsRiemannianDist := by
  let := coverMetricSpace x g0
  let : RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ ℂ) :
      TauCeti.UniversalCover x → Type) :=
    ⟨(coverRiemannianMetric x g0).toRiemannianMetric⟩
  change IsRiemannianManifold (modelWithCornersSelf ℝ ℂ) (TauCeti.UniversalCover x)
  exact ⟨fun _ _ => rfl⟩

variable [CompactSpace M]

theorem coverMetricSpace_complete :
    letI := coverMetricSpace x g0
    CompleteSpace (TauCeti.UniversalCover x) := by
  let : MetricSpace M := LeeLib.Ch02.RiemannianMetric.toMetricSpace g0
  let : CompleteSpace M := inferInstance
  
  have hg0 : g0.IsRiemannianDist := by
    let : RiemannianBundle (TangentSpace (modelWithCornersSelf ℝ ℂ) :
        M → Type) := ⟨g0.toRiemannianMetric⟩
    change IsRiemannianManifold (modelWithCornersSelf ℝ ℂ) M
    exact ⟨fun _ _ => rfl⟩
  exact smoothCoveringMetric_complete_of_complete_base
    (smoothProjection_isSmoothCoveringMap x) g0 hg0

omit [CompactSpace M] in
theorem cover_sigma (x : M) (g : RiemannianMetric 𝓘(ℝ, ℂ) M) :
    SigmaCompactSpace (TauCeti.UniversalCover x) := by
  let := coverMetricSpace x g
  exact connected_sigma (TauCeti.UniversalCover.basepointLift x)

variable [SigmaCompactSpace (TauCeti.UniversalCover x)]

theorem cover_curvatureFormAt_eq
    (q : TauCeti.UniversalCover x) (u v w z : ℂ) :
    (coverRiemannianMetric x g0).leviCivitaConnection.curvatureFormAt
        (coverRiemannianMetric x g0) q u v w z =
      g0.leviCivitaConnection.curvatureFormAt g0
        (projection x q) u v w z := by
  let I : ModelWithCorners ℝ ℂ ℂ := modelWithCornersSelf ℝ ℂ
  let gc := coverRiemannianMetric x g0
  let b := projection x q
  let y := extChartAt I q q
  have hy : y ∈ (chartAt ℂ q).target := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
  have hcoord : y = extChartAt I b b := sheet_chartAt_apply x q q
  have hcover := Jacobi.curvatureFormAt_chartFrame gc (mem_chart_source ℂ q) u v w z
  have hbase := Jacobi.curvatureFormAt_chartFrame g0 (mem_chart_source ℂ b) u v w z
  simp only [model_chartFrame_self] at hcover hbase
  have hcurv := smoothCoveringMetric_chartCurvature_eq x g0 q hy u v w
  change Jacobi.chartCurvature gc q y u v w = Jacobi.chartCurvature g0 b y u v w at hcurv
  have hpairCover := chartMetricInner_extChartAt_eq_metricInner gc q
    (mem_chart_source ℂ q) (Jacobi.chartCurvature g0 b y u v w) z
  rw [trivializationAt_symm_self, trivializationAt_symm_self,
    cover_metricInner_eq x g0 q] at hpairCover
  have hpairBase := chartMetricInner_extChartAt_eq_metricInner g0 b
    (mem_chart_source ℂ b) (Jacobi.chartCurvature g0 b y u v w) z
  rw [trivializationAt_symm_self, trivializationAt_symm_self] at hpairBase
  change gc.leviCivitaConnection.curvatureFormAt gc q u v w z = _
  rw [hcover, hcurv, hpairCover, ← hpairBase, hcoord]
  exact hbase.symm

variable (hK : ∀ (a : M)
    (u v : TangentSpace (modelWithCornersSelf ℝ ℂ) a),
  g0.metricInner a u u * g0.metricInner a v v - (g0.metricInner a u v) ^ 2 =
    g0.metricInner a (g0.leviCivitaConnection.curvatureOperatorAt a u v v) u)

include hK in
theorem cover_curvatureOperatorAt_eq
    (q : TauCeti.UniversalCover x)
    (u v : TangentSpace (modelWithCornersSelf ℝ ℂ) q) :
    let gc := coverRiemannianMetric x g0
    gc.metricInner q u u * gc.metricInner q v v - gc.metricInner q u v * gc.metricInner q u v =
      gc.metricInner q (gc.leviCivitaConnection.curvatureOperatorAt q u v v) u := by
  dsimp only
  change _ = (coverRiemannianMetric x g0).leviCivitaConnection.curvatureFormAt
    (coverRiemannianMetric x g0) q u v v u
  rw [cover_curvatureFormAt_eq x g0 q,
    cover_metricInner_eq x g0 q u u,
    cover_metricInner_eq x g0 q v v,
    cover_metricInner_eq x g0 q u v]
  rw [Jacobi.curvatureFormAt_eq_metricInner]
  simpa only [pow_two] using hK (projection x q) u v

def developing :
    TauCeti.UniversalCover x ≃ₘ⟮modelWithCornersSelf ℝ ℂ,
      modelWithCornersSelf ℝ ℂ⟯ ℍ := by
  let := coverMetricSpace x g0
  let : CompleteSpace (TauCeti.UniversalCover x) :=
    coverMetricSpace_complete x g0
  exact constantCurvatureHalfPlaneDiffeomorph
    (coverRiemannianMetric x g0)
    (coverMetricSpace_isRiemannianDist x g0)
    (TauCeti.UniversalCover.basepointLift x)
    (cover_curvatureOperatorAt_eq x g0 hK)

theorem developing_isIsometry :
    LeeLib.Ch02.IsIsometry
      ((smoothProjection_isSmoothCoveringMap x).coveringMetric g0)
      upperHalfPlanePoincareMetric (developing x g0 hK) := by
  let := coverMetricSpace x g0
  let : CompleteSpace (TauCeti.UniversalCover x) :=
    coverMetricSpace_complete x g0
  exact constantCurvatureHalfPlaneDiffeomorph_isIsometry
    (coverRiemannianMetric x g0)
    (coverMetricSpace_isRiemannianDist x g0)
    (TauCeti.UniversalCover.basepointLift x)
    (cover_curvatureOperatorAt_eq x g0 hK)

end EveryGenus37.Develop
