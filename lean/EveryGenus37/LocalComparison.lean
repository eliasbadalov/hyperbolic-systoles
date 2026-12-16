import EveryGenus37.UniformSpeed
import EveryGenus37.UniformArea
import EveryGenus37.MeasuredSections

open SystolicGrowth.Sewn Set Filter Bundle Manifold IsManifold MeasureTheory Riemannian
open scoped Manifold Topology ContDiff UpperHalfPlane NNReal
noncomputable section
namespace EveryGenus37.Background
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {P : Background M} {u : M → ℝ} {F : ℍ → M}

theorem area_sheet (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hu : Continuous u) (hiso : P.PullsBack u F)
    (Q : MetricPatch P.metric P.area) {S : Set M} (hs : MeasurableSet S) (ht : S ⊆ Q.region)
    {D : Set ℍ} (hd : MeasurableSet D) (hb : BijOn F D S) :
    volume D = P.scaled u S := by
  let f (w : ℂ) := Q.chart (F (UpperHalfPlane.ofComplex w))
  let X : Set ℂ := UpperHalfPlane.coe '' D
  have hx := UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hd
  have H : ∀ z ∈ X, HasFDerivWithinAt f (fderiv ℝ f z) X z ∧
      |(fderiv ℝ f z).det| *
        (Real.exp (u (Q.chart.symm (f z))) * Q.coefficient (f z)) ^ 2 = z.im⁻¹ ^ 2 := by
    rintro _ ⟨z,hz,rfl⟩
    have hq := ht (hb.mapsTo hz)
    obtain ⟨T,hT,hv⟩ := speed hF hiso Q z hq
    have he : f z = Q.chart (F z) := by simp [f]
    have hpos := Q.coefficient_pos _ (Q.chart.map_source (Q.region_subset hq))
    have he' : fderiv ℝ f (z:ℂ) = T := hT.hasFDerivAt.fderiv
    rw [he',he,Q.chart.left_inv (Q.region_subset hq)]
    exact ⟨hT.hasFDerivAt.hasFDerivWithinAt,speed_jacobian T _ _ (by positivity)
      (inv_pos.mpr z.im_pos) hv⟩
  have hinj : InjOn f X := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    simp only [f,UpperHalfPlane.ofComplex_apply] at he
    exact congrArg UpperHalfPlane.coe (hb.injOn hx hy
      (Q.chart.injOn (Q.region_subset (ht (hb.mapsTo hx))) (Q.region_subset (ht (hb.mapsTo hy))) he))
  have hi : f '' X = Q.chart '' S := by
    rw [← hb.image_eq]
    simp only [X,image_image,f,UpperHalfPlane.ofComplex_apply]
  have hsub := ht.trans Q.region_subset
  have hchart : Q.chart.symm '' (Q.chart '' S) = S :=
    Q.chart.symm_image_image_of_subset_source hsub
  have hr := P.scaled_chart hu Q (Q.chart '' S) (measurable_chart_image _ hs hsub)
    (image_mono ht)
  rw [hchart,← hi,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hx
    (fun z hz => (H z hz).1) hinj] at hr
  rw [hr,UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_congr_fun hx
  rintro _ ⟨z,hz,rfl⟩
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _),(H _ ⟨z,hz,rfl⟩).2,← ENNReal.ofReal_coe_nnreal]
  simp only [NNReal.coe_pow,NNReal.coe_inv,coe_nnnorm,Real.norm_eq_abs,
    UpperHalfPlane.coe_im,abs_of_pos z.im_pos,one_div]

theorem local_area (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hu : Continuous u) (hiso : P.PullsBack u F)
    (cov : IsCoveringMap F) (hs : Function.Surjective F) :
    LocalArea F (P.scaled u) := by
  intro b
  obtain ⟨x,rfl⟩ := hs b
  let e := cov.isLocalHomeomorph.localInverseAt x
  let Q := P.patch (F x)
  refine ⟨e.source ∩ Q.region,e.open_source.inter Q.region_open,
    ⟨cov.isLocalHomeomorph.apply_self_mem_localInverseAt_source,P.mem _⟩,?_⟩
  intro S hS hsub
  have hD := measurable_chart_image e hS (hsub.trans inter_subset_left)
  have hb : BijOn F (e '' S) S := by
    have he (y) (hy : y ∈ S) : F (e y) = y :=
      cov.isLocalHomeomorph.apply_localInverseAt_of_mem (hsub hy).1
    refine ⟨?_,?_,fun y hy => ⟨e y,mem_image_of_mem e hy,he y hy⟩⟩
    · rintro _ ⟨y,hy,rfl⟩
      rwa [he y hy]
    · rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ h
      rw [he y hy,he z hz] at h
      rw [h]
  exact ⟨_,hD,hb,area_sheet hF hu hiso Q hS (hsub.trans inter_subset_right) hD hb⟩

end EveryGenus37.Background
