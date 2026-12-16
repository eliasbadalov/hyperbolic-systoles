import EveryGenus37.SlitDisk
import EveryGenus37.SlitPairing

/-! Transfer of fixed-time uniformity from frames upstairs to independent
initial directions on a compact quotient. The time-t inverse image of a
fundamental domain is again a fundamental domain for the left action. -/

open MeasureTheory Set Real Metric UpperHalfPlane SystolicGrowth
open scoped UpperHalfPlane ENNReal MatrixGroups Pointwise

noncomputable section
namespace EveryGenus37.Slit

abbrev Frames := SL(2, ℝ)

scoped instance frameMeasurable : MeasurableSpace Frames := borel _
scoped instance frameBorel : BorelSpace Frames := ⟨rfl⟩

def vertical (t : ℝ) : ℍ := ⟨⟨0, exp t⟩, exp_pos t⟩

def path (w : Frames) (t : ℝ) : ℍ := w • vertical t

theorem path_isometry (w : Frames) (s t : ℝ) : dist (path w s) (path w t) = dist s t := by
  rw [path, path, dist_smul]
  exact (UpperHalfPlane.isometry_vertical_line 0).dist_eq s t

/-- A frame measure with hyperbolic area as its fixed-time marginal. -/
def FrameLaw : Prop := ∃ m : Measure Frames, m.IsMulLeftInvariant ∧
  ∀ t : ℝ, MeasurePreserving (fun w => path w t) m volume

variable {p : ℕ}

def projected (X : UnmarkedQuotient p) (w : Frames) (t : ℝ) : X.Carrier :=
  Quotient.mk (MulAction.orbitRel X.deckGroup ℍ) (path w t)

theorem projected_short (X : UnmarkedQuotient p) (ℓ : ℝ) :
    Short ℓ (projected X) := by
  intro w s _ t _
  have h := X.liftOrbitDist_le (path w s) (path w t) 1
  rw [one_smul, path_isometry, Real.dist_eq] at h
  exact h

private theorem eval_equivariant (X : UnmarkedQuotient p) (t : ℝ) (γ : X.deckGroup) (w : Frames) :
    path (γ • w) t = γ • path w t :=
  mul_smul (γ : Frames) w (vertical t)

theorem directions (flow : FrameLaw) (X : UnmarkedQuotient p)
    {F : Set ℍ} (hf : IsFundamentalDomain X.deckGroup F volume)
    (hF : 0 < volume.real F) :
    ∃ μ : Measure Frames, IsProbabilityMeasure μ ∧ ∀ t : ℝ, ∀ E : Set ℍ,
      MeasurableSet E → (∀ (γ : X.deckGroup) y, γ • y ∈ E ↔ y ∈ E) →
      μ.real {w | path w t ∈ E} = volume.real (E ∩ F) / volume.real F := by
  obtain ⟨m, hm, he⟩ := flow
  let : Countable X.deckGroup := X.countable
  let : SMulInvariantMeasure X.deckGroup Frames m :=
    ⟨fun γ _ h => SMulInvariantMeasure.measure_preimage_smul (γ : Frames) h⟩
  let A (t : ℝ) := (fun w => path w t) ⁻¹' F
  have hA (t : ℝ) : IsFundamentalDomain X.deckGroup (A t) m :=
    hf.preimage_of_equiv (he t).quasiMeasurePreserving Function.bijective_id
      (eval_equivariant X t)
  let μ := (volume F)⁻¹ • m.restrict (A 0)
  refine ⟨μ, ?_, ?_⟩
  · apply isProbabilityMeasure_iff_real.mpr
    have eq : m (A 0) = volume F := (he 0).measure_preimage hf.nullMeasurableSet
    unfold μ
    rw [measureReal_def, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, eq, ENNReal.toReal_mul, ENNReal.toReal_inv]
    exact inv_mul_cancel₀ hF.ne'
  intro t E hE hinv
  let B := (fun w => path w t) ⁻¹' E
  have hB : MeasurableSet B := hE.preimage (he t).measurable
  have hbinv (γ : X.deckGroup) : (fun w => γ • w) ⁻¹' B = B := by
    ext w
    change path (γ • w) t ∈ E ↔ path w t ∈ E
    rw [eval_equivariant, hinv]
  have eq : m (B ∩ A 0) = volume (E ∩ F) :=
    ((hA 0).measure_set_eq (hA t) hB hbinv).trans
      ((he t).measure_preimage (hE.nullMeasurableSet.inter hf.nullMeasurableSet))
  change μ.real B = _
  unfold μ
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB, eq,
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv]
  rfl

theorem quotient_law (flow : FrameLaw) (X : UnmarkedQuotient p)
    {F : Set ℍ} (hf : IsFundamentalDomain X.deckGroup F volume)
    {g : ℝ} (hg : 0 < g) (hF : g ≤ volume.real F) (L : ℝ) :
    ∃ μ : Measure Frames, IsProbabilityMeasure μ ∧ BallLaw μ L (projected X) (128 / g) := by
  obtain ⟨μ, hμ, hu⟩ := directions flow X hf (hg.trans_le hF)
  refine ⟨μ, hμ, ?_⟩
  intro u t _
  obtain ⟨z, rfl⟩ := Quotient.exists_rep u
  let Q : ℍ → X.Carrier := Quotient.mk (MulAction.orbitRel X.deckGroup ℍ)
  have hc : Continuous Q := continuous_quotient_mk'
  have hd : Continuous (fun y : ℍ => X.liftOrbitDist z y) := by
    change Continuous (fun y => dist (Q z) (Q y))
    exact continuous_const.dist hc
  refine ⟨(hd.comp (show Continuous (fun w => path w t)
    from continuous_id.smul continuous_const)).measurable, ?_⟩
  intro r hr
  let E := {y | X.liftOrbitDist z y ≤ r}
  have hE : MeasurableSet E := measurableSet_le hd.measurable measurable_const
  change μ.real {w | path w t ∈ E} ≤ _
  rw [hu t E hE (fun γ y => by simp only [E, mem_ofPred_eq, X.liftOrbitDist_smul_right])]
  have hv : volume.real (E ∩ F) ≤ 128 * (exp r - 1) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (projected_ball X hf z hr)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_exp_iff.mpr hr))))
  exact (div_le_div₀ (measureReal_nonneg.trans hv) hv hg hF).trans_eq (by ring)

end EveryGenus37.Slit

