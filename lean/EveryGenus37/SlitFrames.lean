import EveryGenus37.SlitFlow
import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
Liouville sampling for vertical geodesics translated by frames in SL₂(ℝ).
The frame measure is the pushforward of hyperbolic area times Haar
probability on the compact stabilizer. Left invariance follows from the
change of basepoint with a fiberwise rotation. For the right diagonal
action, its modular character is trivial by conjugacy with the inverse.
-/

open MeasureTheory Set Real UpperHalfPlane TopologicalSpace
open scoped UpperHalfPlane ENNReal MatrixGroups NNReal

noncomputable section
namespace EveryGenus37.Slit

attribute [local instance] Density.slInvariant

abbrev Rotation := ↥(MulAction.stabilizer Frames (I : ℍ))

scoped instance compactRotation : CompactSpace Rotation := by
  apply isCompact_iff_compactSpace.mp
  exact isProperMap_smul_I.isCompact_preimage (isCompact_singleton (x := (I : ℍ)))

scoped instance rotationBorel : BorelSpace Rotation := by infer_instance

def angle : Measure Rotation :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts Rotation)

scoped instance angle_prob : IsProbabilityMeasure angle where
  measure_univ := Measure.haarMeasure_self

scoped instance angle_left : angle.IsMulLeftInvariant := by unfold angle; infer_instance

def assemble (v : ℍ × Rotation) : Frames := v.1.toSL2R * v.2.val

theorem measurable_assemble : Measurable assemble :=
  ((continuous_toSL2R.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).measurable

def frames : Measure Frames := ((volume : Measure ℍ).prod angle).map assemble

def foot (w : Frames) : ℍ := w • I

theorem continuous_foot : Continuous foot := continuous_id.smul continuous_const

theorem foot_preserving : MeasurePreserving foot frames volume := by
  refine ⟨continuous_foot.measurable, ?_⟩
  have eq : foot ∘ assemble = Prod.fst := by
    funext p
    change (p.1.toSL2R * p.2.val) • I = p.1
    rw [mul_smul, show p.2.val • I = I from p.2.property, toSL2R_smul_I]
  unfold frames
  rw [Measure.map_map continuous_foot.measurable measurable_assemble, eq,
      Measure.map_fst_prod, measure_univ, one_smul]

scoped instance frame_finite : IsFiniteMeasureOnCompacts frames where
  lt_top_of_isCompact K hK := by
    have hc := hK.image continuous_foot
    exact (measure_mono (subset_preimage_image foot K)).trans_lt
      ((foot_preserving.measure_preimage hc.measurableSet.nullMeasurableSet).trans_lt
        hc.measure_lt_top)

private theorem split (S : Set Frames) (hS : MeasurableSet S) :
    frames S = ∫⁻ z : ℍ, angle (Prod.mk z ⁻¹' (assemble ⁻¹' S)) := by
  rw [frames, Measure.map_apply measurable_assemble hS,
    Measure.prod_apply (measurable_assemble hS)]

private theorem rotate (g : Frames) (S : Set Frames) (z : ℍ) :
    angle (Prod.mk z ⁻¹' (assemble ⁻¹' ((g * ·) ⁻¹' S))) =
    angle (Prod.mk (g • z) ⁻¹' (assemble ⁻¹' S)) := by
  let h : Rotation := ⟨(g • z).toSL2R⁻¹ * (g * z.toSL2R), by
    change ((g • z).toSL2R⁻¹ * (g * z.toSL2R)) • I = I
    rw [mul_smul, mul_smul, toSL2R_smul_I, inv_smul_eq_iff, toSL2R_smul_I]⟩
  rw [← measure_preimage_smul angle h (Prod.mk (g • z) ⁻¹' (assemble ⁻¹' S))]
  congr 1
  ext k
  change g * (z.toSL2R * k.val) ∈ S ↔ (g • z).toSL2R * (h.val * k.val) ∈ S
  rw [← mul_assoc, ← mul_assoc, show (g • z).toSL2R * h.val = g * z.toSL2R from
    mul_inv_cancel_left _ _]

scoped instance frame_left : frames.IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    ext S hS
    rw [Measure.map_apply (measurable_const_mul g) hS, split _ ((measurable_const_mul g) hS),
      split S hS]
    exact (lintegral_congr (rotate g S)).trans
      ((measurePreserving_smul g (volume : Measure ℍ)).lintegral_comp
        (measurable_measure_prodMk_left (measurable_assemble hS)))

private def turn : Frames := ⟨!![0,-1;1,0], by simp⟩

private theorem reverse_diagonal (t : ℝ) :
    (vertical t).toSL2R * turn * (vertical t).toSL2R = turn := by
  have h : Real.sqrt (vertical t).im ≠ 0 := (Real.sqrt_pos.2 (vertical t).im_pos).ne'
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    UpperHalfPlane.coe_toSL2R, show (vertical t).re = 0 by rfl]
  simp [turn, h]

scoped instance frames_locallyCompact : LocallyCompactSpace Frames := by
  let : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

scoped instance frames_secondCountable : SecondCountableTopology Frames := by
  let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

private theorem unit_modulus (t : ℝ) :
    Measure.modularCharacterFun (vertical t).toSL2R = 1 := by
  have hm := congrArg Measure.modularCharacterFun (reverse_diagonal t)
  rw [Measure.modularCharacterFun_map_mul, Measure.modularCharacterFun_map_mul,
    mul_right_comm] at hm
  have heq := mul_right_cancel₀ (Measure.modularCharacterFun_pos turn).ne' (hm.trans (one_mul _).symm)
  apply NNReal.coe_injective
  have hc := congrArg (fun x : ℝ≥0 => (x : ℝ)) heq
  simp only [NNReal.coe_mul, NNReal.coe_one] at hc ⊢
  nlinarith [NNReal.coe_nonneg (Measure.modularCharacterFun (vertical t).toSL2R)]

theorem right_diagonal (t : ℝ) : frames.map (· * (vertical t).toSL2R) = frames := by
  let m : Measure Frames := Measure.haar
  rw [Measure.isMulLeftInvariant_eq_smul frames m,
    Measure.map_smul, Measure.map_right_mul_eq_modularCharacterFun_smul,
    unit_modulus, one_smul]
  exact (measurable_mul_const _).aemeasurable

theorem frame_law : FrameLaw := by
  refine ⟨frames, frame_left, ?_⟩
  intro t
  have eq : (fun w => path w t) = foot ∘ (· * (vertical t).toSL2R) := by
    funext w
    simp only [Function.comp_apply, path, foot, mul_smul, toSL2R_smul_I]
  rw [eq]
  exact foot_preserving.comp ⟨measurable_mul_const _, right_diagonal t⟩

end EveryGenus37.Slit

