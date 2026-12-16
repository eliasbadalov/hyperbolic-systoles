/- Adapted locally from SystolicGrowth, Geometry/GluingExcursionLength.lean.
   Imports, namespace, scope and Lean 4.35 compatibility edited for TransferLean. -/
module

/-
Copyright (c) 2026.
Released under Apache 2.0 license.
-/
public import Transfer.Sew.GluingInteriorDistance
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.UnitInterval


public import Transfer.Sew.SegmentVariation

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

namespace ExerciseGluingPreparation

variable {C : ℝ} {g n : ℕ} {genera : Fin n → ℕ}
  {X : ∀ i, ClosedHyperbolicSurface (genera i)}

/-- Full deck-orbit center separation bounds the actual native component
distance between the two puncture circles, not only selected lift distances. -/
theorem gluingDepth_le_dist_of_mem_punctureCircles
    (P : ExerciseGluingPreparation C g n genera X) (i : Fin n)
    {x y : (X i).Carrier}
    (hx : x ∈ (X i).punctureCircle (P.centers i).1 (gluingRadius C g))
    (hy : y ∈ (X i).punctureCircle (P.centers i).2 (gluingRadius C g)) :
    gluingDepth C g ≤ dist x y := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  rw [(X i).carrier_dist_eq_orbitDist, (X i).orbitDist_mk]
  obtain ⟨κ, hκ⟩ := (X i).exists_liftOrbitDist_eq_dist z w
  have hsep := P.separated i κ
  have htri := dist_triangle4 (P.centers i).1 z (κ • w) (κ • (P.centers i).2)
  have hzrad : dist (P.centers i).1 z = gluingRadius C g := by
    simpa only [Metric.mem_sphere, dist_comm] using hz
  have hwrad : dist (κ • w) (κ • (P.centers i).2) = gluingRadius C g := by
    rw [dist_smul]
    exact Metric.mem_sphere.mp hw
  rw [hzrad, hwrad, ← hκ] at htri
  dsimp only [gluingSeparationRadius] at hsep
  linarith


/-- The whole closed seam-avoiding excursion lifts into one actual original
component with exactly the same metric variation. Every original-component
endpoint distance is therefore paid by the glued excursion, even when its
endpoints lie on seams or its metric variation is infinite. In particular,
an excursion between the two actual puncture circles pays `gluingDepth`. -/
theorem exists_variation_preserving_component_lift_of_excursion
    (P : ExerciseGluingPreparation C g n genera X) {a b : ℝ} (hab : a < b)
    (γ : ℝ → P.GluedCarrier) (hγ : ContinuousOn γ (Icc a b))
    (havoid : MapsTo γ (Ioo a b) P.gluedSeamSetᶜ) :
    letI := P.gluedCarrierIntrinsicMetricSpace
    ∃ (i : Fin n) (δ : Icc a b → P.ChainComponent i),
      Continuous δ ∧ (∀ t : Icc a b, γ t = P.gluedMk ⟨i, δ t⟩) ∧
      eVariationOn (fun t : Icc a b => (δ t).1) univ = eVariationOn γ (Icc a b) ∧
      (∀ s t : Icc a b, edist (δ s).1 (δ t).1 ≤ eVariationOn γ (Icc a b)) ∧
      ∀ s t : Icc a b,
        (δ s).1 ∈ (X i).punctureCircle (P.centers i).1 (gluingRadius C g) →
        (δ t).1 ∈ (X i).punctureCircle (P.centers i).2 (gluingRadius C g) →
        ENNReal.ofReal (gluingDepth C g) ≤ eVariationOn γ (Icc a b) := by
  letI : MetricSpace P.GluedCarrier := P.gluedCarrierIntrinsicMetricSpace
  obtain ⟨i, δ, hδ, hlift, hlocal⟩ :=
    P.exists_locally_isometric_component_lift_of_excursion hab γ hγ havoid
  let f : ℝ → (X i).Carrier := fun t => (δ (projIcc a b hab.le t)).1
  have hf : Continuous f :=
    (continuous_subtype_val.comp hδ).comp continuous_projIcc
  have hmetric : ∀ t ∈ Ioo a b, ∃ η > 0,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist u t < η → dist v t < η →
        edist (f u) (f v) = edist (γ u) (γ v) := by
    intro t ht
    let t' : Icc a b := ⟨t, ht.1.le, ht.2.le⟩
    obtain ⟨η, hη, hm⟩ := hlocal t' ht.1 ht.2
    refine ⟨η, hη, ?_⟩
    intro u hu v hv hut hvt
    have heq := hm ⟨u, hu⟩ ⟨v, hv⟩ hut hvt
    simpa only [f, projIcc_of_mem hab.le hu, projIcc_of_mem hab.le hv, edist_dist] using
      congrArg ENNReal.ofReal heq
  have heq := eVariationOn_Icc_eq_of_interior_locally_edist_eq
    f γ hab hf.continuousOn hγ hmetric
  have hcomp : eVariationOn (fun t : Icc a b => (δ t).1) univ =
      eVariationOn f (Icc a b) := by
    simpa only [f, Function.comp_def, projIcc_val, image_univ,
      Subtype.range_coe_subtype, ofPred_mem_eq] using
      eVariationOn.comp_eq_of_monotoneOn f (t := univ)
        (fun t : Icc a b => (t : ℝ)) (fun _ _ _ _ h => h)
  have hvar := hcomp.trans heq
  have hbound (s t : Icc a b) : edist (δ s).1 (δ t).1 ≤ eVariationOn γ (Icc a b) := by
    rw [← hvar]
    exact eVariationOn.edist_le (fun t : Icc a b => (δ t).1) (mem_univ s) (mem_univ t)
  refine ⟨i, δ, hδ, hlift, hvar, hbound, ?_⟩
  intro s t hs ht
  calc
    ENNReal.ofReal (gluingDepth C g) ≤ edist (δ s).1 (δ t).1 := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (P.gluingDepth_le_dist_of_mem_punctureCircles i hs ht)
    _ ≤ eVariationOn γ (Icc a b) := hbound s t


end ExerciseGluingPreparation

end SystolicGrowth.Sewn
