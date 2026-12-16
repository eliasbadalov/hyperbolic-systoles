import Transfer.Realize
import Transfer.Projection
import Transfer.Sew.GluingUniversalCoverProper
import Transfer.Sew.GluingClosedLocalGeodesicCost

open Set SystolicGrowth.Sewn
open scoped UpperHalfPlane ENNReal
namespace Transfer

theorem midpoint : Midpoint := by
  intro a b hab α hα hlocal o
  simpa only [one_mul] using hyperbolic_locally_metric_segment_midpoint_cosh_le
    hab (show (0:ℝ) < 1 by norm_num) α hα (by simpa only [UnitLocal,one_mul] using hlocal) o

variable {h g : ℕ} {X : ClosedHyperbolicSurface h} {C : ℝ}

theorem seam_iff (P : Twins X C g) (z : P.GluedCarrier) :
    z ∈ seam P ↔ z ∈ P.gluedSeamCircle 0 := by
  constructor
  · intro hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    have h : k = (0 : Fin (2-1)) := by omega
    subst k
    exact hk
  · intro hz
    exact mem_iUnion.mpr ⟨0,hz⟩

theorem native_geometry (P : Twins X C g) (x : P.GluedCarrier) :
    let _ := P.gluedUniversalCoverPathMetricSpace x
    NativeGeometry P (P.gluedUniversalCoverProjection x) := by
  let := P.gluedCarrierIntrinsicMetricSpace
  let := P.gluedUniversalCoverPathMetricSpace x
  let p := P.gluedUniversalCoverProjection x
  have hp : Continuous p := (P.gluedUniversalCoverProjection_isCoveringMap x).continuous
  have hl : ∀ u v, p u = p v → u ≠ v → targetSystole C g ≤ dist u v := by
    intro u v h hn
    obtain ⟨τ,he⟩ := P.exists_gluedUniversalCoverDeck_of_projection_eq x u v h
    have hne : τ ≠ 1 := by rintro rfl; exact hn he
    exact he ▸ P.targetSystole_le_gluedUniversalCoverDeck_displacement x τ hne u
  have hn : ∀ u v, ∃ w, p w = p v ∧ dist u w = dist (p u) (p v) := by
    intro u v
    obtain ⟨τ,hτ⟩ := P.exists_gluedUniversalCoverDeck_dist_eq_projection_dist x u v
    exact ⟨_,τ.property v,hτ⟩
  have hli : ∀ u v, dist (p u) (p v) ≤ dist u v := by
    intro u v
    simpa using (P.gluedUniversalCoverProjection_pathMetric_lipschitz x).dist_le_mul u v
  have speed {c : ℝ → P.basedTopologicalUniversalCover x} {a b : ℝ} (hc : Arc c a b) :
      ∀ t : Icc a b, a < t.val → t.val < b → ∃ η > 0,
        ∀ u v : Icc a b, dist u t < η → dist v t < η →
          dist (p (c u)) (p (c v)) = 1 * |(u : ℝ) - (v : ℝ)| := by
    simp only [one_mul]
    exact hc.projection P.target_pos hl hn hli
  have hv {c : ℝ → P.basedTopologicalUniversalCover x} {a b : ℝ} (hc : Arc c a b) :
      eVariationOn (p ∘ c) (Icc a b) = ENNReal.ofReal (b-a) := by
    have he := local_variation hc.pos
      (hp.comp (continuousOn_iff_continuous_domRestrict.mp hc.cont))
      (hc.projection P.target_pos hl hn hli)
    have hcomp := eVariationOn.comp_eq_of_monotoneOn (p ∘ c)
      (t := univ) (fun t : Icc a b => (t : ℝ)) (fun _ _ _ _ h => h)
    simp only [Function.comp_def,image_univ,Subtype.range_coe_subtype,ofPred_mem_eq] at hcomp
    exact hcomp.symm.trans he
  refine ⟨?_,P.gluedSeamSet_isClosed,P.gluedMk_injective_component,?_,?_,?_⟩
  · intro u v h
    obtain ⟨σ,hi,hu,hv⟩ := P.gluedUniversalCoverPathMetric_exists_isometric_segment x u v
    exact arc_of_isometry u v h σ hi hu hv
  · intro c a b ha h₁ h₂ hm
    rcases P.mapsTo_seam_or_targetSystole_le_variation_of_same_seam_endpoints ha.pos
      zero_lt_one (p ∘ c) (hp.comp_continuousOn ha.cont) (speed ha)
      ((seam_iff P _).mp h₁) ((seam_iff P _).mp h₂) with h|h
    · exact (hm (fun _ ht => (seam_iff P _).mpr (h ht))).elim
    · rw [hv ha] at h
      exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ha.pos.le)).mp h
  · intro c a b ha hc hm
    let β := fun t : Icc a b => p (c t)
    have hβ : Continuous β := hp.comp (continuousOn_iff_continuous_domRestrict.mp ha.cont)
    have h := P.twice_targetSystole_le_variation_of_closed_local_metric_segment_in_seam
      ha.pos zero_lt_one 0 β hβ hc (fun t => (seam_iff P _).mp (hm t.property)) (speed ha)
    rw [local_variation ha.pos hβ (ha.projection P.target_pos hl hn hli)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ha.pos.le)).mp h
  · intro c a b ha hm
    obtain ⟨i,δ,hd,he,_,hloc⟩ := P.exists_locally_metric_segment_component_lift_of_excursion
      ha.pos (p ∘ c) (hp.comp_continuousOn ha.cont) hm (speed ha)
    refine ⟨i,δ,hd,he,?_⟩
    simpa only [UnitLocal,one_mul] using hloc

end Transfer
