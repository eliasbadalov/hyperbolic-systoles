import EveryGenus37.ConformalOutput
import EveryGenus37.ConformalRaw
import EveryGenus37.ConformalLocalIntegral
import EveryGenus37.ConformalDefect

/-! Curvature integral of the smooth metric on the same marked surface.
Each branch chart contributes precisely two pi beyond the original
hyperbolic area, independently of the smoothing radius. -/
open Real Metric Set MeasureTheory
open scoped ContDiff Manifold
namespace EveryGenus37.Conformal.Charts

variable {M ι : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (C : Charts M ι) {μ μ₀ : Measure M}

omit [MeasurableSpace M] [BorelSpace M] in
theorem continuous_curvature : Continuous C.curvature := by
  let _ := C.atlas.charted
  let _ := C.atlas.manifold
  exact (C.atlas.smooth_curvature (fun _ => rfl) C.curvature_laplace).continuous

theorem tip_integral (h : C.atlas.Area μ) (h₀ : C.RawArea μ₀)
    {i : ι} (hi : C.order i = 2) :
    (∫ x in (C.chart i).source, C.curvature x ∂μ) =
      -(μ₀.real (C.chart i).source + 2 * π) := by
  have ht := (C.chart i).open_target.measurableSet
  have hp := C.small i
  have hraw := chart_integral (C.chart i) (h₀ i) (C.density_continuous i)
    (continuous_const (y := (1:ℝ)))
  simp only [setIntegral_const, smul_eq_mul, mul_one, hi, density, C.target,
    show ¬(2:ℕ) = 1 by decide, ↓reduceIte] at hraw
  rw [chart_integral (C.chart i) (d := C.weight i) (h i)
    (C.atlas.smooth i).continuousOn C.continuous_curvature]
  calc
    _ = ∫ z in (C.chart i).target, -Laplacian.laplacian
        (fun w => log (C.weight i w)) z := by
      apply setIntegral_congr_fun ht
      intro z hz
      dsimp only
      rw [C.curvature_laplace i z hz, neg_neg]
    _ = _ := by
      have he : (fun w => log (C.weight i w)) = tipLog (C.radius i) := by
        funext w
        simp [weight, coefficient, hi]
      rw [he, C.target, integral_neg, tip_defect hp.1 hp.2, hraw, add_comm]

theorem ordinary_area (h : C.atlas.Area μ) (h₀ : C.RawArea μ₀) {i : ι}
    (hi : C.order i = 1) {S : Set M} (hs : MeasurableSet S)
    (hS : S ⊆ (C.chart i).source) : μ S = μ₀ S := by
  have hm := measurable_chart_image (C.chart i) hs hS
  have ht : (C.chart i) '' S ⊆ (C.chart i).target :=
    image_subset_iff.mpr fun _ hx => (C.chart i).map_source (hS hx)
  have h₁ := h i _ hm ht
  have h₂ := h₀ i _ hm ht
  change μ ((C.chart i).symm '' ((C.chart i) '' S)) =
    ∫⁻ z : ℂ in (C.chart i) '' S, ENNReal.ofReal (C.weight i z ^ 2) at h₁
  have he : (C.chart i).symm '' ((C.chart i) '' S) = S :=
    (C.chart i).symm_image_image_of_subset_source hS
  rw [he] at h₁ h₂
  rw [h₁,h₂]
  simp [weight, coefficient, density, hi]

theorem ordinary_finite (h : C.atlas.Area μ) (h₀ : C.RawArea μ₀)
    (t : Finset ι) {S : Set M} (hs : MeasurableSet S)
    (hcover : S ⊆ ⋃ i ∈ t, (C.chart i).source)
    (hreg : ∀ i, (S ∩ (C.chart i).source).Nonempty → C.order i = 1) : μ S = μ₀ S := by
  classical
  induction t using Finset.induction_on generalizing S with
  | empty =>
    have he : S = ∅ := by simpa using hcover
    simp [he]
  | @insert i t _ ih =>
    let U := (C.chart i).source
    have hu : MeasurableSet U := (C.chart i).open_source.measurableSet
    rw [Finset.set_biUnion_insert] at hcover
    have h₁ : μ (S ∩ U) = μ₀ (S ∩ U) := by
      rcases (S ∩ U).eq_empty_or_nonempty with he | he
      · simp [he]
      exact C.ordinary_area h h₀ (hreg i he) (hs.inter hu) inter_subset_right
    have h₂ : μ (S \ U) = μ₀ (S \ U) := ih (hs.diff hu)
      (fun _ hx => (hcover hx.1).resolve_left hx.2)
      (fun j hj => hreg j (hj.mono (fun _ hx => ⟨hx.1.1, hx.2⟩)))
    calc
      μ S = μ (S ∩ U) + μ (S \ U) := (measure_inter_add_sdiff S hu).symm
      _ = μ₀ (S ∩ U) + μ₀ (S \ U) := by rw [h₁, h₂]
      _ = μ₀ S := measure_inter_add_sdiff S hu

variable [T2Space M] [CompactSpace M] [IsFiniteMeasure μ] [IsFiniteMeasure μ₀]

theorem curvature_integral (h : C.atlas.Area μ) (h₀ : C.RawArea μ₀)
    (tips : Finset ι) (ht : ∀ i, i ∈ tips ↔ C.order i = 2)
    (hdis : Set.PairwiseDisjoint (↑tips : Set ι) (fun i => (C.chart i).source)) :
    (∫ x, C.curvature x ∂μ) = -(μ₀.real univ + 2 * π * tips.card) := by
  let S := ⋃ i ∈ tips, (C.chart i).source
  have hm (i : ι) (_ : i ∈ tips) : MeasurableSet (C.chart i).source :=
    (C.chart i).open_source.measurableSet
  have hs : MeasurableSet S := MeasurableSet.biUnion (tips.countable_toSet) hm
  have hk : Integrable C.curvature μ := by
    rw [← integrableOn_univ]
    exact C.continuous_curvature.continuousOn.integrableOn_compact isCompact_univ
  have hreg (i : ι) (hi : (Sᶜ ∩ (C.chart i).source).Nonempty) : C.order i = 1 := by
    obtain ⟨x,hx,hxi⟩ := hi
    exact (C.orders i).resolve_right fun he => hx (mem_iUnion₂.mpr ⟨i,(ht i).mpr he,hxi⟩)
  obtain ⟨t,hcov⟩ := isCompact_univ.elim_finite_subcover (fun i => (C.chart i).source)
    (fun i => (C.chart i).open_source) (fun x _ => mem_iUnion.mpr (C.cover x))
  have he := C.ordinary_finite h h₀ t hs.compl ((subset_univ _).trans hcov) hreg
  have hcomp : (∫ x in Sᶜ, C.curvature x ∂μ) = -μ₀.real Sᶜ := by
    have eq : EqOn C.curvature (fun _ => -1) Sᶜ := by
      intro x hx
      obtain ⟨i,hi⟩ := C.cover x
      have h1 := hreg i ⟨x,hx,hi⟩
      have hz := (C.chart i).map_source hi
      have hp := disk_pos (C.unit_lt i hz)
      rw [C.curvature_chart i hi, localK]
      simp only [weight, coefficient, h1, ite_true, disk_laplace (C.unit_lt i hz),
        div_self (pow_ne_zero _ hp.ne')]
    rw [setIntegral_congr_fun hs.compl eq, setIntegral_const, smul_eq_mul, measureReal_def,
      he, measureReal_def]
    ring
  rw [← integral_add_compl hs hk, hcomp]
  change (∫ x in ⋃ i ∈ tips, (C.chart i).source, C.curvature x ∂μ) + _ = _
  rw [integral_biUnion_finset tips hm hdis (fun _ _ => hk.integrableOn)]
  have hsum := Finset.sum_congr (show tips = tips from rfl)
    (fun i hi => C.tip_integral h h₀ ((ht i).mp hi))
  rw [hsum, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← measureReal_biUnion_finset hdis hm, measureReal_compl hs]
  unfold S
  ring

theorem curvature_genus (h : C.atlas.Area μ) (h₀ : C.RawArea μ₀)
    (tips : Finset ι) (ht : ∀ i, i ∈ tips ↔ C.order i = 2)
    (hdis : Set.PairwiseDisjoint (↑tips : Set ι) (fun i => (C.chart i).source))
    {p q r : ℕ} (hc : tips.card = 2 * (r + 1))
    (ha : μ₀.real univ = 4 * π * ((p:ℝ) - 1) + 4 * π * ((q:ℝ) - 1)) :
    letI := C.atlas.charted
    letI := C.atlas.manifold;
    -(∫ x, (C.background h).K x ∂(C.background h).area) =
      4 * π * (((p + q + r : ℕ) : ℝ) - 1) := by
  change -(∫ x, C.curvature x ∂μ) = _
  rw [C.curvature_integral h h₀ tips ht hdis, ha, hc]
  push_cast
  ring

end EveryGenus37.Conformal.Charts
