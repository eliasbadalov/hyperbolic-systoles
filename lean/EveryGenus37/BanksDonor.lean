import EveryGenus37.BanksSew
import EveryGenus37.ConformalHaar

/-! Each donor contributes the pushforward of an actual measured
fundamental domain. The omitted slits are null upstairs. -/

open Set MeasureTheory Density Metric Filter
open scoped UpperHalfPlane ENNReal Classical Pointwise
noncomputable section
namespace EveryGenus37.Banks
open Slit Conformal
attribute [local instance] Density.slInvariant

variable {p : ℕ} {ι Z : Type} [TopologicalSpace Z] {X : Surface p}
    {a : ι → Frames} {L : ℝ} {D : Set ℍ}

theorem vertical_null : volume (range vertical) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hm : volume (UpperHalfPlane.coe '' range vertical) = 0 := by
    refine measure_mono_null ?_ volume_re_zero
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    rfl
  rw [Measure.restrict_eq_zero.mpr hm,lintegral_zero_measure]

theorem cuts_null [Countable ι] (W : ι → Frames) (L : ℝ) : volume (cuts W L) = 0 := by
  apply measure_iUnion_null
  intro i
  refine measure_mono_null ?_ (measure_smul_null vertical_null (W i))
  rintro _ ⟨t,_,rfl⟩
  exact ⟨vertical t,mem_range_self t,rfl⟩

theorem off_cuts [Finite ι] (X : Surface p) (a : ι → Frames) (L : ℝ) :
    ∀ᵐ z : ℍ, z ∉ cuts (translates X a) L := by
  let : Countable X.Γ := (base X).countable
  rw [ae_iff]
  simpa only [not_not,ofPred_mem_eq] using cuts_null (translates X a) L

def fromPlane (proj : C(Sheet X a L,Z)) (z : ℍ) := proj (canonicalLift (translates X a) L z)

variable [MeasurableSpace Z] [BorelSpace Z]

theorem fromPlane_measurable [Finite ι] (hL : 0 < L) (sa : Spaced (translates X a) L)
    (proj : C(Sheet X a L,Z)) : AEMeasurable (fromPlane proj) volume := by
  let U := (cuts (translates X a) L)ᶜ
  have hc : ContinuousOn (fromPlane proj) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact proj.continuous.comp
      (canonical_lift_continuous hL continuous_subtype_val (fun z : U => z.property))
  have h := hc.aemeasurable (μ := volume) (cuts_closed _ _ hL sa).isOpen_compl.measurableSet
  have he : volume.restrict U = volume :=
    Measure.restrict_eq_self_of_ae_mem (off_cuts X a L)
  rwa [he] at h

def donor (proj : C(Sheet X a L,Z)) (D : Set ℍ) : Measure Z :=
  (volume.restrict D).map (fromPlane proj)

theorem donor_total [Finite ι] (hL : 0 < L) (sa : Spaced (translates X a) L)
    (proj : C(Sheet X a L,Z)) (D : Set ℍ) : donor proj D univ = volume D := by
  rw [donor,Measure.map_apply_of_aemeasurable (fromPlane_measurable hL sa proj).restrict
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]

theorem donor_domain (X : Surface p) (hp : 2 ≤ p) :
    ∃ D : Set ℍ, IsFundamentalDomain X.Γ D volume ∧ volume D ≠ ∞ ∧
      (volume D).toReal = 4 * Real.pi * ((p:ℝ)-1) := by
  obtain ⟨D,hD,hv⟩ := Transfer.area_of_marked Transfer.sewn_area hp X
  refine ⟨D,hD,fun h => ?_,hv⟩
  have h' : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [h,ENNReal.toReal_top] at hv
  have hp' : 0 < (p:ℝ)-1 := by linarith
  exact (show 0 < 4 * Real.pi * ((p:ℝ)-1) by positivity).ne hv

theorem disjoint_translates (hX : L ≤ sys X) {T : Set ℍ}
    (hT : ∀ x ∈ T, ∀ y ∈ T, dist x y < L) :
    Pairwise (Function.onFun Disjoint (fun γ : X.Γ => γ • T)) := by
  intro γ δ hne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have ht := Transfer.lower hX (γ⁻¹ * δ) (fun he => hne (inv_mul_eq_one.mp he)) y
  change δ • y = γ • x at he
  rw [mul_smul,he,inv_smul_smul] at ht
  exact (hT _ hy _ hx).not_ge ht

theorem donor_apply [Finite ι] (hL : 0 < L) (hX : L ≤ sys X) (sa : Spaced (translates X a) L)
    (proj : C(Sheet X a L,Z)) (hD : IsFundamentalDomain X.Γ D volume)
    {S : Set Z} (hs : MeasurableSet S) {T : Set ℍ} (ht : MeasurableSet T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, dist x y < L)
    (he : ∀ z : ℍ, z ∉ cuts (translates X a) L →
      (fromPlane proj z ∈ S ↔ ∃ γ : X.Γ, z ∈ γ • T)) :
    donor proj D S = volume T := by
  let : Countable X.Γ := (base X).countable
  have heq : fromPlane proj ⁻¹' S ∩ D =ᵐ[volume] ⋃ γ : X.Γ, (γ • T) ∩ D := by
    filter_upwards [off_cuts X a L] with z hz
    apply propext
    simp only [mem_inter_iff,mem_preimage,mem_iUnion,he z hz,exists_and_right]
  have hd : Pairwise (Function.onFun (AEDisjoint volume) (fun γ : X.Γ => γ • T ∩ D)) := by
    intro γ δ hne
    exact Disjoint.aedisjoint ((disjoint_translates hX hT hne).mono inter_subset_left inter_subset_left)
  rw [donor,Measure.map_apply_of_aemeasurable (fromPlane_measurable hL sa proj).restrict hs,
    Measure.restrict_apply₀' hD.nullMeasurableSet,measure_congr heq,
    measure_iUnion₀ hd (fun γ => (ht.nullMeasurableSet.smul γ).inter hD.nullMeasurableSet),
    ← hD.measure_eq_tsum]

theorem donor_zero [Finite ι] (hL : 0 < L) (hX : L ≤ sys X) (sa : Spaced (translates X a) L)
    (proj : C(Sheet X a L,Z)) (hD : IsFundamentalDomain X.Γ D volume)
    {S : Set Z} (hs : MeasurableSet S)
    (he : ∀ z : ℍ, z ∉ cuts (translates X a) L → fromPlane proj z ∉ S) :
    donor proj D S = 0 := by
  refine (donor_apply hL hX sa proj hD hs MeasurableSet.empty (by simp) ?_).trans measure_empty
  intro z hz
  simp [he z hz]

end EveryGenus37.Banks
