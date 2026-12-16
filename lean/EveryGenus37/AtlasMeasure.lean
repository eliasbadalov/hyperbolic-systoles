import EveryGenus37.AtlasJacobian

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace EveryGenus37.Conformal.Atlas
variable {M ι : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (A : Atlas M ι)

/-- Glue compatible measures by successively replacing the measure
on each chart source. On any overlap the order is irrelevant. -/
theorem glue_finite (t : Finset ι) :
    ∃ μ : Measure M, ∀ i (S : Set M), MeasurableSet S →
      S ⊆ (A.chart i).source → S ⊆ ⋃ j ∈ t, (A.chart j).source →
      μ S = A.localMeasure i S := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0,fun i S _ _ h => ?_⟩
    have : S = ∅ := by simpa using h
    rw [this,measure_empty,measure_empty]
  | @insert j t _ ih =>
    obtain ⟨μ,hμ⟩ := ih
    let U := (A.chart j).source
    have hU : MeasurableSet U := (A.chart j).open_source.measurableSet
    refine ⟨(A.localMeasure j).restrict U + μ.restrict Uᶜ,?_⟩
    intro i S hs hi hc
    rw [Finset.set_biUnion_insert] at hc
    have h : S ∩ Uᶜ ⊆ ⋃ k ∈ t, (A.chart k).source :=
      fun _ hx => (hc hx.1).resolve_left hx.2
    rw [Measure.add_apply,Measure.restrict_apply hs,Measure.restrict_apply hs,
      A.local_agree j i (hs.inter hU) inter_subset_right (inter_subset_left.trans hi),
      hμ i _ (hs.inter hU.compl) (inter_subset_left.trans hi) h]
    exact measure_inter_add_sdiff S hU

omit [BorelSpace M] in
theorem finite_area [CompactSpace M] {μ : Measure M} (hμ : A.Area μ) : IsFiniteMeasure μ := by
  have hl : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨i,hi⟩ := A.cover x
    let e := A.chart i
    have hy := e.map_source hi
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (e.open_target.mem_nhds hy)
    let s := Metric.closedBall (e x) r
    have hn : e.symm '' s ∈ 𝓝 x := by
      rw [e.symm_image_eq_source_inter_preimage hsub]
      exact inter_mem (e.open_source.mem_nhds hi)
        (e.continuousAt hi (Metric.closedBall_mem_nhds _ hr))
    refine ⟨_,hn,?_⟩
    rw [hμ i s Metric.isClosed_closedBall.measurableSet hsub]
    exact (((A.smooth i).continuousOn.mono hsub).pow 2 |>.integrableOn_compact
      (isCompact_closedBall _ _)).setLIntegral_lt_top
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem exists_area [CompactSpace M] :
    ∃ μ : Measure M, IsFiniteMeasure μ ∧ A.Area μ := by
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (A.chart i).source)
    (fun i => (A.chart i).open_source) (fun x _ => mem_iUnion.mpr (A.cover x))
  obtain ⟨μ,hμ⟩ := A.glue_finite t
  have hm : A.Area μ := by
    intro i s hs hsub
    have h := measurable_chart_image (A.chart i).symm hs hsub
    have hS : (A.chart i).symm '' s ⊆ (A.chart i).source :=
      image_subset_iff.mpr fun _ hx => (A.chart i).map_target (hsub hx)
    rw [hμ i _ h hS ((subset_univ _).trans ht),A.localMeasure_apply i h hS,
      show A.chart i '' ((A.chart i).symm '' s) = s from
        (A.chart i).image_symm_image_of_subset_target hsub]
  exact ⟨μ,A.finite_area hm,hm⟩

end EveryGenus37.Conformal.Atlas
