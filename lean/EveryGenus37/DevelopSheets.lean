import Transfer.Sew.GluingConstantCurvatureCoverModel

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
Generalized from SystolicGrowth via Transfer.Sew.GluingUniversalCover and GluingCurvatureBoundedUniversalCover.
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

def projection
    (x : M) :
    TauCeti.UniversalCover x → M :=
  TauCeti.UniversalCover.proj

theorem projection_isCoveringMap
    (x : M) :
    IsCoveringMap (projection x) :=
  TauCeti.UniversalCover.isCoveringMap x

scoped instance lpc (x : M) : LocallyPathConnectedSpace (TauCeti.UniversalCover x) :=
  IsLocalHomeomorph.locallyPathConnectedSpace
    (projection_isCoveringMap x).isLocalHomeomorph

scoped instance coverT2 [T2Space M] (x : M) : T2Space (TauCeti.UniversalCover x) := by
  have hc := projection_isCoveringMap x
  refine ⟨fun a b hab => ?_⟩
  by_cases h : projection x a = projection x b
  · exact hc.isSeparatedMap a b h hab
  · obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := t2_separation h
    exact ⟨_,_,hU.preimage hc.continuous,hV.preimage hc.continuous,ha,hb,
      hd.preimage (projection x)⟩


omit [TauCeti.SemilocallySimplyConnectedSpace M] in
theorem projection_surjective [ConnectedSpace M]
    (x : M) :
    Function.Surjective (projection x) := by
  
  let : PathConnectedSpace M :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  intro y
  have hy : y ∈ pathComponent x := PathConnectedSpace.joined x y
  rw [← TauCeti.UniversalCover.range_proj x] at hy
  exact hy

variable [ChartedSpace ℂ M]


def smoothChart
    (x : M)
    (q : TauCeti.UniversalCover x) :
    OpenPartialHomeomorph (TauCeti.UniversalCover x) ℂ :=
  ((projection_isCoveringMap x).isLocalHomeomorph.localInverseAt q).symm.trans
    (chartAt ℂ (projection x q))

scoped instance smoothChartedSpace
    (x : M) :
    ChartedSpace ℂ (TauCeti.UniversalCover x) where
  atlas := Set.range (smoothChart x)
  chartAt := smoothChart x
  mem_chart_source q := by
    simp only [smoothChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · exact (projection_isCoveringMap x).isLocalHomeomorph.self_mem_localInverseAt_target
    · rw [(projection_isCoveringMap x).isLocalHomeomorph.localInverseAt_symm]
      exact mem_chart_source ℂ _
  chart_mem_atlas q := Set.mem_range_self q

theorem sheet_chartAt
    (x : M)
    (q : TauCeti.UniversalCover x) :
    chartAt ℂ q =
      ((projection_isCoveringMap x).isLocalHomeomorph.localInverseAt q).symm.trans
        (chartAt ℂ (projection x q)) := rfl

theorem sheet_chartAt_apply
    (x : M)
    (q z : TauCeti.UniversalCover x) :
    (chartAt ℂ q) z = (chartAt ℂ (projection x q))
      (projection x z) := by
  rw [sheet_chartAt]
  simp only [OpenPartialHomeomorph.trans_apply,
    (projection_isCoveringMap x).isLocalHomeomorph.localInverseAt_symm]

theorem sheet_chartAt_symm_projection
    (x : M)
    (q : TauCeti.UniversalCover x) {z : ℂ}
    (hz : z ∈ (chartAt ℂ q).target) :
    projection x ((chartAt ℂ q).symm z) =
      (chartAt ℂ (projection x q)).symm z := by
  let h := (projection_isCoveringMap x).isLocalHomeomorph
  have hs : (chartAt ℂ (projection x q)).symm z ∈
      (h.localInverseAt q).source := hz.2
  change projection x
    (h.localInverseAt q ((chartAt ℂ (projection x q)).symm z)) = _
  exact h.apply_localInverseAt_of_mem hs

theorem sheet_projection_writtenInExtChartAt_eqOn
    (x : M)
    (q : TauCeti.UniversalCover x) :
    EqOn (writtenInExtChartAt (modelWithCornersSelf ℝ ℂ)
      (modelWithCornersSelf ℝ ℂ) q (projection x)) id
      (chartAt ℂ q).target := by
  intro z hz
  change (chartAt ℂ (projection x q))
    (projection x ((chartAt ℂ q).symm z)) = z
  rw [sheet_chartAt_symm_projection x q hz]
  exact (chartAt ℂ (projection x q)).right_inv hz.1

theorem sheet_projection_writtenInExtChartAt_eventuallyEq_id
    (x : M)
    (q : TauCeti.UniversalCover x) :
    writtenInExtChartAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      q (projection x) =ᶠ[𝓝 ((chartAt ℂ q) q)] id :=
  Filter.eventuallyEq_of_mem
    ((chartAt ℂ q).open_target.mem_nhds
      ((chartAt ℂ q).map_source (mem_chart_source ℂ q)))
    (sheet_projection_writtenInExtChartAt_eqOn x q)

theorem smoothChart_transition
    (x : M)
    (a b : TauCeti.UniversalCover x) :
    let ea := smoothChart x a
    let eb := smoothChart x b
    let fa := chartAt ℂ (projection x a)
    let fb := chartAt ℂ (projection x b)
    (ea.symm.trans eb).source ⊆ (fa.symm.trans fb).source ∧
      EqOn (ea.symm.trans eb) (fa.symm.trans fb) (ea.symm.trans eb).source := by
  let h := (projection_isCoveringMap x).isLocalHomeomorph
  let sa := h.localInverseAt a
  let sb := h.localInverseAt b
  dsimp only
  have hright {y : M} (hy : y ∈ sa.source) :
      projection x (sa y) = y := h.apply_localInverseAt_of_mem hy
  constructor
  · intro y hy
    change y ∈ ((sa.symm.trans (chartAt ℂ (projection x a))).symm.trans
      (sb.symm.trans (chartAt ℂ (projection x b)))).source at hy
    rcases hy with ⟨hya, hyb⟩
    rcases hya with ⟨hyfa, hysa⟩
    rcases hyb with ⟨hysb, hyfb⟩
    change y ∈ (chartAt ℂ (projection x a)).target ∧
      (chartAt ℂ (projection x a)).symm y ∈
        (chartAt ℂ (projection x b)).source
    refine ⟨hyfa, ?_⟩
    change sb.symm (sa ((chartAt ℂ (projection x a)).symm y)) ∈
      (chartAt ℂ (projection x b)).source at hyfb
    rw [h.localInverseAt_symm] at hyfb
    rw [hright hysa] at hyfb
    exact hyfb
  · intro y hy
    change y ∈ ((sa.symm.trans (chartAt ℂ (projection x a))).symm.trans
      (sb.symm.trans (chartAt ℂ (projection x b)))).source at hy
    have hysa := hy.1.2
    change (chartAt ℂ (projection x b))
      (sb.symm (sa ((chartAt ℂ (projection x a)).symm y))) =
        (chartAt ℂ (projection x b))
          ((chartAt ℂ (projection x a)).symm y)
    rw [h.localInverseAt_symm, hright hysa]

variable [IsManifold 𝓘(ℝ, ℂ) ∞ M]


scoped instance smoothIsManifold
    (x : M) :
    IsManifold (modelWithCornersSelf ℝ ℂ) ∞ (TauCeti.UniversalCover x) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  let fa := chartAt ℂ (projection x a)
  let fb := chartAt ℂ (projection x b)
  have hbase := (contDiffGroupoid ∞ (modelWithCornersSelf ℝ ℂ)).compatible
    (chart_mem_atlas ℂ (projection x a))
    (chart_mem_atlas ℂ (projection x b))
  have hbaseDiff : ContDiffOn ℝ ∞ (fa.symm.trans fb) (fa.symm.trans fb).source := by
    have hh := (mem_groupoid_of_pregroupoid.mp hbase).1
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, preimage_id_eq, inter_univ,
      Function.id_comp, Function.comp_id, id_eq] using hh
  obtain ⟨hsource, heq⟩ := smoothChart_transition x a b
  have hdiff := (hbaseDiff.mono hsource).congr heq
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id_eq, inter_univ, Function.id_comp, Function.comp_id, id_eq] using hdiff

theorem projection_isLocalDiffeomorph
    (x : M) :
    IsLocalDiffeomorph (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞
      (projection x) := by
  let I : ModelWithCorners ℝ ℂ ℂ := modelWithCornersSelf ℝ ℂ
  intro q
  let ea : PartialDiffeomorph I I (TauCeti.UniversalCover x) ℂ ∞ :=
    { toPartialEquiv := (chartAt ℂ q).toPartialEquiv
      open_source := (chartAt ℂ q).open_source
      open_target := (chartAt ℂ q).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  let fb : PartialDiffeomorph I I M ℂ ∞ :=
    { toPartialEquiv := (chartAt ℂ (projection x q)).toPartialEquiv
      open_source := (chartAt ℂ (projection x q)).open_source
      open_target := (chartAt ℂ (projection x q)).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  let φ := ea.trans fb.symm
  have hchart (z : TauCeti.UniversalCover x) :
      (chartAt ℂ q) z = (chartAt ℂ (projection x q))
        (projection x z) := by
    change smoothChart x q z = _
    simp only [smoothChart, OpenPartialHomeomorph.trans_apply,
      (projection_isCoveringMap x).isLocalHomeomorph.localInverseAt_symm]
  refine ⟨φ, ?_, ?_⟩
  · change q ∈ (chartAt ℂ q).source ∧
      (chartAt ℂ q) q ∈ (chartAt ℂ (projection x q)).target
    refine ⟨mem_chart_source ℂ q, ?_⟩
    rw [hchart]
    exact (chartAt ℂ (projection x q)).map_source (mem_chart_source ℂ _)
  · intro z hz
    change projection x z =
      (chartAt ℂ (projection x q)).symm ((chartAt ℂ q) z)
    rw [hchart]
    have hzs : projection x z ∈
        (chartAt ℂ (projection x q)).source := by
      have hs : z ∈ (smoothChart x q).source := hz.1
      change z ∈
        (((projection_isCoveringMap x).isLocalHomeomorph.localInverseAt q).symm.trans
          (chartAt ℂ (projection x q))).source at hs
      have hh := hs.2
      change
        ((projection_isCoveringMap x).isLocalHomeomorph.localInverseAt q).symm z ∈
          (chartAt ℂ (projection x q)).source at hh
      rwa [(projection_isCoveringMap x).isLocalHomeomorph.localInverseAt_symm] at hh
    exact ((chartAt ℂ (projection x q)).left_inv hzs).symm

theorem projection_mfderiv_eq_id
    (x : M)
    (q : TauCeti.UniversalCover x) :
    mfderiv (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      (projection x) q = ContinuousLinearMap.id ℝ ℂ := by
  have hd : HasFDerivAt
      (writtenInExtChartAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
        q (projection x)) (ContinuousLinearMap.id ℝ ℂ)
      ((chartAt ℂ q) q) :=
    (hasFDerivAt_id ((chartAt ℂ q) q)).congr_of_eventuallyEq
      (sheet_projection_writtenInExtChartAt_eventuallyEq_id x q)
  have hm : HasMFDerivAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ)
      (projection x) q (ContinuousLinearMap.id ℝ ℂ) :=
    ⟨(projection_isLocalDiffeomorph x).contMDiff.continuous.continuousAt,
      hd.hasFDerivWithinAt⟩
  exact hm.mfderiv

def smoothProjection
    (x : M) :
    C^∞⟮modelWithCornersSelf ℝ ℂ, TauCeti.UniversalCover x;
      modelWithCornersSelf ℝ ℂ, M⟯ :=
  ⟨projection x,
    (projection_isLocalDiffeomorph x).contMDiff⟩

theorem smoothProjection_isSmoothCoveringMap [ConnectedSpace M]
    (x : M) :
    LeeLib.Ch02.IsSmoothCoveringMap (smoothProjection x) :=
  ⟨projection_surjective x,
    projection_isCoveringMap x,
    projection_isLocalDiffeomorph x⟩

end EveryGenus37.Develop
