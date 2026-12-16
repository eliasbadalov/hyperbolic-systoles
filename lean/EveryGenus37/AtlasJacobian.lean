import EveryGenus37.ConformalAtlas
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.RingTheory.Complex

open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace EveryGenus37

theorem measurable_chart_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : MeasurableSet s) (h : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have hm : MeasurableEmbedding (Subtype.val : e.target → Y) :=
    MeasurableEmbedding.subtype_coe e.open_target.measurableSet
  have he : e '' s = Subtype.val '' ((e.target.domRestrict e.symm) ⁻¹' s) := by
    rw [e.image_eq_target_inter_inv_preimage h]
    ext y
    constructor
    · intro hy
      exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
    · rintro ⟨⟨y,hy⟩,hys,rfl⟩
      exact ⟨hy,hys⟩
  rw [he]
  exact hm.measurableSet_image.mpr (e.symm.continuousOn.domRestrict.measurable hs)

theorem area_change (f : ℂ → ℂ) (a b : ℂ → ℝ) (s : Set ℂ) (hs : MeasurableSet s)
    (hi : InjOn f s) (h : ∀ z ∈ s, DifferentiableAt ℂ f z ∧ ‖deriv f z‖ * b (f z) = a z) :
    (∫⁻ z : ℂ in f '' s, ENNReal.ofReal (b z ^ 2)) =
      ∫⁻ z : ℂ in s, ENNReal.ofReal (a z ^ 2) := by
  let D := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ
  have hd : ∀ z ∈ s, HasFDerivWithinAt f (D z) s z :=
    fun z hz => ((h z hz).1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd hi]
  apply setLIntegral_congr_fun hs
  intro z hz
  have hdet : (D z).det = ‖deriv f z‖ ^ 2 := by
    simp [D,ContinuousLinearMap.det,LinearMap.det_restrictScalars,Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  dsimp only
  rw [hdet,abs_of_nonneg (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),← mul_pow,
    (h z hz).2]

namespace Conformal.Atlas
variable {M ι : Type} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] (A : Atlas M ι)

def localMeasure (i : ι) : Measure M :=
  let ν := volume.withDensity (fun z => ENNReal.ofReal (A.coefficient i z ^ 2))
  (ν.restrict (A.chart i).target).map (A.chart i).symm

theorem localMeasure_apply (i : ι) {S : Set M} (hs : MeasurableSet S)
    (h : S ⊆ (A.chart i).source) :
    A.localMeasure i S = ∫⁻ z : ℂ in (A.chart i) '' S, ENNReal.ofReal (A.coefficient i z ^ 2) := by
  have hm := measurable_chart_image (A.chart i) hs h
  dsimp only [localMeasure]
  have hme (ν : Measure ℂ) : AEMeasurable (A.chart i).symm (ν.restrict (A.chart i).target) :=
    (A.chart i).symm.continuousOn.aemeasurable (A.chart i).open_target.measurableSet
  rw [Measure.map_apply_of_aemeasurable (hme _) hs,
    Measure.restrict_apply' (A.chart i).open_target.measurableSet,inter_comm,
    ← (A.chart i).image_eq_target_inter_inv_preimage h,withDensity_apply _ hm]

theorem local_agree (i j : ι) {S : Set M} (hs : MeasurableSet S)
    (hi : S ⊆ (A.chart i).source) (hj : S ⊆ (A.chart j).source) :
    A.localMeasure i S = A.localMeasure j S := by
  rw [A.localMeasure_apply i hs hi,A.localMeasure_apply j hs hj]
  let f := (A.chart i).symm.trans (A.chart j)
  have ht : (A.chart i) '' S ⊆ f.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(A.chart i).map_source (hi hx),by
      change (A.chart i).symm (A.chart i x) ∈ (A.chart j).source
      rw [(A.chart i).left_inv (hi hx)]
      exact hj hx⟩
  have he : f '' ((A.chart i) '' S) = (A.chart j) '' S := by
    rw [image_image]
    apply image_congr
    intro x hx
    change A.chart j ((A.chart i).symm (A.chart i x)) = _
    rw [(A.chart i).left_inv (hi hx)]
  rw [← he]
  exact (area_change f _ _ _ (measurable_chart_image _ hs hi) (f.injOn.mono ht)
    (fun z hz => A.change i j z (ht hz))).symm

end Conformal.Atlas
end EveryGenus37
