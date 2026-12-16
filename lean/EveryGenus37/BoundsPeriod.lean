import EveryGenus37.BoundsKernel
import Mathlib.MeasureTheory.Group.Integral

/-! A continuous nonnegative sum on the four-cube which descends to
the torus gives equal main terms on every translate. -/
noncomputable section
namespace EveryGenus37.Bounds
open Density.Box MeasureTheory UnitAddTorus Finset
open scoped Classical
attribute [local instance] Measure.Subtype.measureSpace segment_probability
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {I : Type} [Fintype I] {M : I → I → ℝ} {w : I → ℝ} {K : ℝ}

theorem real_test (off : OffZero (Measure.map (quadPush M w) volume) K)
    (f : UnitAddTorus I → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    |(∫ t, f (quadPush M w t)) - ∫ z, f z ∂haar I| ≤ K * ∫ z, f z ∂haar I := by
  have hm := (quad_cont M w).aemeasurable (μ := volume)
  have : IsProbabilityMeasure (Measure.map (quadPush M w) volume) :=
    (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  let g : C(UnitAddTorus I, ℂ) := ⟨fun z => f z, Complex.continuous_ofReal.comp hf⟩
  have h := continuous_bound off g
  have norm (z) : ‖g z‖ = f z := by
    change ‖(f z : ℂ)‖ = f z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn z)]
  rw [integral_map hm g.continuous.aestronglyMeasurable] at h
  simp only [norm] at h
  change ‖(∫ t, (f (quadPush M w t) : ℂ)) - ∫ z, (f z : ℂ) ∂haar I‖ ≤ _ at h
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  exact h

theorem same_mean {A : Type*} [Zero A]
    (off : OffZero (Measure.map (quadPush M w) volume) K) (hk : K < 1)
    (y : A → UnitAddTorus I) (hy : y 0 = 0)
    (F : A → Quad I → ℝ) (hc : Continuous (F 0)) (hn : ∀ t, 0 ≤ F 0 t)
    (hp : ∃ t, 0 < F 0 t)
    (period : ∀ a t u, quadPush M w u = quadPush M w t - y a → F 0 u = F a t) :
    ∃ B : ℝ, 0 < B ∧ ∀ a, |(∫ t, F a t) - B| ≤ K * B := by
  have q := push_quotient off hk
  choose r hr using q.surjective
  let f (z : UnitAddTorus I) := F 0 (r z)
  have e (a : A) (t : Quad I) : f (quadPush M w t - y a) = F a t :=
    period _ _ _ (hr _)
  have eq : f ∘ quadPush M w = F 0 := by
    funext t
    simpa [hy] using e 0 t
  have hfc : Continuous f := q.continuous_iff.mpr (eq.symm ▸ hc)
  have hfn : 0 ≤ f := fun z => hn (r z)
  obtain ⟨t,ht⟩ := hp
  have hf : f (quadPush M w t) ≠ 0 := by
    change (f ∘ quadPush M w) t ≠ 0
    rw [eq]
    exact ht.ne'
  refine ⟨∫ z, f z ∂haar I,
    hfc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hfn hf, ?_⟩
  intro a
  have h := real_test off (fun z => f (z - y a)) (hfc.comp (continuous_id.sub continuous_const))
    (fun z => hfn _)
  simp only [e, integral_sub_right_eq_self] at h
  exact h

end EveryGenus37.Bounds
