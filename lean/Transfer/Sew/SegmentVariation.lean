/- Adapted locally from SystolicGrowth, Geometry/GluingExcursionLength.lean.
   Imports, namespace, scope and Lean 4.35 compatibility edited for TransferLean. -/
module

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
-/
-- Generic metric lemmas split out for the cover argument.
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UnitInterval


public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Metric variation of actual seam-avoiding excursions

Local equality of the two native metrics preserves metric variation. Compact
interval subdivision is used only for the parameter cover, not for the seam
contact set; continuous seam endpoints do not contribute jumps.
-/

open Set Filter UpperHalfPlane
open scoped ENNReal Topology

namespace SystolicGrowth.Sewn

private theorem eVariationOn_eq_of_edist_eq
    {α E F : Type*} [LinearOrder α] [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : α → E) (g : α → F) (s : Set α)
    (h : ∀ u ∈ s, ∀ v ∈ s, edist (f u) (f v) = edist (g u) (g v)) :
    eVariationOn f s = eVariationOn g s := by
  unfold eVariationOn
  congr 1
  funext p
  rcases p with ⟨m, u, hu, hus⟩
  exact Finset.sum_congr rfl (fun j _ => h _ (hus _) _ (hus _))

/-- Compact parameter subdivision upgrades local metric equality to equality
of variation on a closed real interval. No bounded-variation premise is used. -/
theorem eVariationOn_Icc_eq_of_locally_edist_eq
    {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : ℝ → E) (g : ℝ → F) {a b : ℝ} (hab : a ≤ b)
    (hlocal : ∀ t ∈ Icc a b, ∃ η > 0,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist u t < η → dist v t < η →
        edist (f u) (f v) = edist (g u) (g v)) :
    eVariationOn f (Icc a b) = eVariationOn g (Icc a b) := by
  classical
  choose η hη hmetric using (fun t : Icc a b => hlocal t t.2)
  let c : Icc a b → Set (Icc a b) := fun t => Metric.ball t (η t)
  obtain ⟨u, hu0, humono, ⟨m, hm⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab
      (c := c) (fun _ => Metric.isOpen_ball) (by
        intro t _
        exact mem_iUnion.mpr ⟨t, Metric.mem_ball.mpr (by simpa using hη t)⟩)
  let f' : Icc a b → E := fun t => f t
  let g' : Icc a b → F := fun t => g t
  have hsegment (j : ℕ) :
      eVariationOn f' (Icc (u j) (u (j + 1))) =
        eVariationOn g' (Icc (u j) (u (j + 1))) := by
    obtain ⟨t, ht⟩ := hcover j
    apply eVariationOn_eq_of_edist_eq
    intro x hx y hy
    exact hmetric t x x.2 y y.2 (Metric.mem_ball.mp (ht hx))
      (Metric.mem_ball.mp (ht hy))
  have hwhole : Icc (u 0) (u m) = (univ : Set (Icc a b)) := by
    ext t
    simp only [mem_Icc, mem_univ, iff_true]
    constructor
    · change (u 0 : ℝ) ≤ (t : ℝ)
      rw [hu0]
      exact t.2.1
    · change (t : ℝ) ≤ (u m : ℝ)
      rw [hm m le_rfl]
      exact t.2.2
  have heq : eVariationOn f' univ = eVariationOn g' univ := by
    rw [← hwhole, ← eVariationOn.sum' f' humono, ← eVariationOn.sum' g' humono]
    exact Finset.sum_congr rfl (fun j _ => hsegment j)
  have hcomp (k : ℝ → E) :
      eVariationOn (fun t : Icc a b => k t) univ = eVariationOn k (Icc a b) := by
    simpa only [Function.comp_def, image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using
      eVariationOn.comp_eq_of_monotoneOn k
        (t := univ) (fun t : Icc a b => (t : ℝ)) (fun _ _ _ _ h => h)
  have hcomp' : eVariationOn g' univ = eVariationOn g (Icc a b) := by
    simpa only [g', Function.comp_def, image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using
      eVariationOn.comp_eq_of_monotoneOn g
        (t := univ) (fun t : Icc a b => (t : ℝ)) (fun _ _ _ _ h => h)
  exact (hcomp f).symm.trans (heq.trans hcomp')


private theorem eVariationOn_Ioo_eq_Icc_of_continuousOn
    {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E) {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    eVariationOn f (Ioo a b) = eVariationOn f (Icc a b) := by
  have hleft : (𝓝[Iic b ∩ Ioi a] a).NeBot := by
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hab))]
    infer_instance
  have hright : (𝓝[Ioi a ∩ Iio b] b).NeBot := by
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab))]
    infer_instance
  have h₁ := eVariationOn.eVariationOn_inter_Ioi_eq_inter_Ici_of_continuousWithinAt
    (f := f) hleft (by
      rw [Iic_inter_Ici]
      exact hf a ⟨le_rfl, hab.le⟩)
  have h₂ := eVariationOn.eVariationOn_inter_Iio_eq_inter_Iic_of_continuousWithinAt
    (f := f) hright ((hf b ⟨hab.le, le_rfl⟩).mono (by
      intro x hx
      exact ⟨hx.1.le, hx.2⟩))
  simp only [Ioi_inter_Iio, Ioi_inter_Iic, Iic_inter_Ioi, Iic_inter_Ici] at h₁ h₂
  exact h₂.trans h₁

/-- Continuous endpoints can be retained when local comparison is known only
on the open excursion. The variation may be infinite on either side. -/
theorem eVariationOn_Icc_eq_of_interior_locally_edist_eq
    {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (f : ℝ → E) (g : ℝ → F) {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hlocal : ∀ t ∈ Ioo a b, ∃ η > 0,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist u t < η → dist v t < η →
        edist (f u) (f v) = edist (g u) (g v)) :
    eVariationOn f (Icc a b) = eVariationOn g (Icc a b) := by
  rw [← eVariationOn_Ioo_eq_Icc_of_continuousOn f hab hf,
    ← eVariationOn_Ioo_eq_Icc_of_continuousOn g hab hg]
  rw [eVariationOn.eq_biSup_inter_Icc, eVariationOn.eq_biSup_inter_Icc]
  congr 1
  funext p
  congr 1
  funext hp
  have hsub : Icc p.1 p.2 ⊆ Ioo a b :=
    fun _ ht => ⟨hp.1.1.trans_le ht.1, ht.2.trans_lt hp.2.1.2⟩
  rw [inter_eq_right.mpr hsub]
  exact eVariationOn_Icc_eq_of_locally_edist_eq f g hp.2.2 (by
    intro t ht
    obtain ⟨η, hη, hm⟩ := hlocal t (hsub ht)
    refine ⟨η, hη, fun u hu v hv => hm u ⟨(hsub hu).1.le, (hsub hu).2.le⟩
      v ⟨(hsub hv).1.le, (hsub hv).2.le⟩⟩)


/-- Continuous curves on a closed interval subtype have equal variation
when their native distances agree locally at every interior parameter.
Clamped continuous extensions retain the original endpoint values. -/
theorem eVariationOn_Icc_subtype_eq_of_interior_locally_edist_eq
    {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {a b : ℝ} (hab : a < b) (f : Icc a b → E) (g : Icc a b → F)
    (hf : Continuous f) (hg : Continuous g)
    (hlocal : ∀ t : Icc a b, a < t.1 → t.1 < b → ∃ η > 0,
      ∀ u v : Icc a b, dist u t < η → dist v t < η →
        edist (f u) (f v) = edist (g u) (g v)) :
    eVariationOn f univ = eVariationOn g univ := by
  let f' : ℝ → E := f ∘ projIcc a b hab.le
  let g' : ℝ → F := g ∘ projIcc a b hab.le
  have hf' : Continuous f' := hf.comp continuous_projIcc
  have hg' : Continuous g' := hg.comp continuous_projIcc
  have hlocal' : ∀ t ∈ Ioo a b, ∃ η > 0,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist u t < η → dist v t < η →
        edist (f' u) (f' v) = edist (g' u) (g' v) := by
    intro t ht
    obtain ⟨η, hη, hmetric⟩ := hlocal ⟨t, ht.1.le, ht.2.le⟩ ht.1 ht.2
    refine ⟨η, hη, ?_⟩
    intro u hu v hv hut hvt
    simpa only [f', g', Function.comp_def, projIcc_of_mem hab.le hu,
      projIcc_of_mem hab.le hv] using hmetric ⟨u, hu⟩ ⟨v, hv⟩ hut hvt
  have heq := eVariationOn_Icc_eq_of_interior_locally_edist_eq
    f' g' hab hf'.continuousOn hg'.continuousOn hlocal'
  have hcompf : eVariationOn f univ = eVariationOn f' (Icc a b) := by
    simpa only [f', Function.comp_def, projIcc_val, image_univ,
      Subtype.range_coe_subtype, ofPred_mem_eq] using
      eVariationOn.comp_eq_of_monotoneOn f'
        (t := univ) (fun t : Icc a b => (t : ℝ)) (fun _ _ _ _ h => h)
  have hcompg : eVariationOn g univ = eVariationOn g' (Icc a b) := by
    simpa only [g', Function.comp_def, projIcc_val, image_univ,
      Subtype.range_coe_subtype, ofPred_mem_eq] using
      eVariationOn.comp_eq_of_monotoneOn g'
        (t := univ) (fun t : Icc a b => (t : ℝ)) (fun _ _ _ _ h => h)
  exact hcompf.trans (heq.trans hcompg.symm)


end SystolicGrowth.Sewn
